#![forbid(unsafe_code)]

use r574_hunt::hunt::{hunt, shown, Options};
use r574_hunt::model::{Group, Model};
use r574_hunt::{verify::verify, witness};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

const USAGE: &str = "usage:
  r574-hunt verify <witness.json>
  r574-hunt hunt --q <q1,q2,..> [--group pgl|psl] [--threads N] [--time SECONDS]
                 [--seed N] [--p0 0.35] [--min-p0 0.30] [--out DIR]";

const DEFAULT_OUT: &str = "results";

fn verify_file(path: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let (model, ones) = witness::parse(&text)?;
    let t = Instant::now();
    verify(&model, &ones).map_err(|f| format!("REJECTED: {f:?}"))?;
    println!(
        "VERIFIED {}(2,{}): R(5,7;4) >= {} | classes={} colour0={} colour1={} | {:.2}s",
        model.group.name().to_uppercase(),
        model.q,
        model.q + 2,
        model.m,
        model.m as u32 - ones.count(),
        ones.count(),
        t.elapsed().as_secs_f64()
    );
    Ok(())
}

fn number<T: std::str::FromStr>(s: &str) -> Result<T, String> {
    s.parse().map_err(|_| format!("bad number '{s}'"))
}

fn run_hunt(args: &[String]) -> Result<(), String> {
    let mut qs: Vec<usize> = Vec::new();
    let mut group = Group::Pgl;
    let mut opts = Options {
        threads: std::thread::available_parallelism().map_or(4, |n| n.get()),
        seconds: 60.0,
        seed: 20261230,
        p0: 0.35,
        min_p0: 0.30,
    };
    let mut out = PathBuf::from(DEFAULT_OUT);
    let mut it = args.iter();
    while let Some(flag) = it.next() {
        let v = it.next().ok_or_else(|| format!("{flag} needs a value"))?;
        match flag.as_str() {
            "--q" => qs = v.split(',').map(number).collect::<Result<_, _>>()?,
            "--group" => group = Group::parse(v)?,
            "--threads" => opts.threads = number(v)?,
            "--time" => opts.seconds = number(v)?,
            "--seed" => opts.seed = number(v)?,
            "--p0" => opts.p0 = number(v)?,
            "--min-p0" => opts.min_p0 = number(v)?,
            "--out" => out = PathBuf::from(v),
            _ => return Err(format!("unknown flag {flag}\n{USAGE}")),
        }
    }
    if qs.is_empty() {
        return Err(USAGE.into());
    }
    for q in qs {
        let model = Model::new(q, group)?;
        println!(
            "HUNT {}(2,{q}) target R(5,7;4) >= {} threads={} time={}s seed={}",
            group.name().to_uppercase(),
            q + 2,
            opts.threads,
            opts.seconds,
            opts.seed
        );
        let r = hunt(&model, &opts)?;
        let sum = |f: fn(&r574_hunt::hunt::Stats) -> u64| r.stats.iter().map(f).sum::<u64>();
        let calls = sum(|s| s.oracle_calls);
        let oracle_s: f64 = r.stats.iter().map(|s| s.oracle_seconds).sum();
        println!(
            "  m={} colour0_clauses={} colour1_clauses={} (seed {}) setup={:.2}s total={:.2}s",
            model.m, r.up_clauses, r.down_clauses, r.seed_clauses, r.setup_seconds, r.seconds
        );
        println!(
            "  flips={} ({:.0}/s all threads) oracle_calls={calls} oracle_mean={:.1}ms restarts={} best_violated={}",
            sum(|s| s.flips),
            sum(|s| s.flips) as f64 / (r.seconds - r.setup_seconds).max(1e-9),
            1000.0 * oracle_s / calls.max(1) as f64,
            sum(|s| s.restarts),
            shown(r.stats.iter().map(|s| s.best_violated).min().unwrap_or(usize::MAX)),
        );
        match r.solution {
            Some(ones) => {
                std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
                let file = out.join(format!("R574_{}_{q}_n{}.json", group.name(), q + 1));
                std::fs::write(&file, witness::render(&model, &ones))
                    .map_err(|e| format!("{}: {e}", file.display()))?;
                println!(
                    "  SOLUTION verified: R(5,7;4) >= {} colour1={}/{} saved {}",
                    q + 2,
                    ones.count(),
                    model.m,
                    file.display()
                );
            }
            None => println!("  no solution within the time limit"),
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("verify") if args.len() == 2 => verify_file(&args[1]),
        Some("hunt") => run_hunt(&args[1..]),
        _ => Err(USAGE.into()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
