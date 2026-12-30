/-!
# Soundness for block-cyclic 3-colourings of triples (pure `Init`, no Mathlib)

Points `0 .. n-1`: the first `q = p*m` form `m` blocks `[p*i, p*i+p)` on which `Z_p` acts by
rotation (`sh`), the remaining points are fixed.  `p = 1` is the symmetry-free case.
A representative (`rep`) is a block start or a fixed point; `idx` numbers them.

* `D i y z` is the raw table: the colour of `{i-th representative, y, z}`.
* `col a b c` reads `D` at the lex-min translate of `{a,b,c}`.  A lex-min translate has one of its
  points at residue `0`, so it is the least of only three codes (`key`).  Hence `col` is symmetric
  and shift invariant for EVERY table; no invariance of the table is ever checked.
* If `y, z` lie outside the block of `a`, lex-min returns `{a,y,z}` itself, so `D = col` there by
  proof.  `chkC` compares `D` and `col` only on the few rows where two points share a block.
* `chkB b` refutes monochromatic `{a,b,c,d}`, `a < b < c < d`, `a` a representative, with one
  AND of three `n`-bit masks per `(a,b,c)`; the mask of `(b,c)` is a rotated table row (`rot`).

Definitions use `Nat.add`, `Nat.mod`, ... instead of notation: these are the kernel's
accelerated primitives, so no instance has to be unfolded during `decide +kernel`.
-/

namespace Ramsey

/-- `T0`, `T1`: for each representative `i`, bit `y*n+z` says that `{i,y,z}` has colour 0, 1. -/
structure Cert where
  p : Nat
  m : Nat
  n : Nat
  T0 : List Nat
  T1 : List Nat

def Cert.q (C : Cert) : Nat := Nat.mul C.p C.m

/-- Rotate `v` by `t` inside its block; points `≥ q` are fixed. -/
def sh (p q t v : Nat) : Nat :=
  cond (Nat.ble (Nat.succ v) q)
    (Nat.add (Nat.mul (Nat.div v p) p) (Nat.mod (Nat.add (Nat.mod v p) t) p)) v

/-- Truncated-subtraction minimum. -/
def mn (a b : Nat) : Nat := Nat.sub a (Nat.sub a b)

/-- Code of slab `u` and the unordered pair `{v, w}`: `(u*n + min v w)*n + max v w`. -/
def enc (n u v w : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.add (Nat.mul u n) (mn v w)) n) (Nat.add v (Nat.sub w v))

/-- Code of `{x,y,z}` after the translation that moves `x` to the start of its block. A fixed
`x` serves as base point only if all three points are fixed. -/
def code (p q m n x y z : Nat) : Nat :=
  cond (Nat.ble (Nat.succ x) q)
    (enc n (Nat.div x p) (sh p q (Nat.sub p (Nat.mod x p)) y) (sh p q (Nat.sub p (Nat.mod x p)) z))
    (cond (Nat.ble (Nat.succ y) q) (Nat.mul n (Nat.mul n n))
      (cond (Nat.ble (Nat.succ z) q) (Nat.mul n (Nat.mul n n))
        (enc n (Nat.add m (Nat.sub x q)) y z)))

/-- Lex-min canonical code of the triple. -/
def key (p q m n a b c : Nat) : Nat :=
  mn (code p q m n a b c) (mn (code p q m n b a c) (code p q m n c a b))

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth l i

/-- Bit `z` of `x`. -/
def bt (x z : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight x z)) 1

namespace Cert
variable (C : Cert)

/-- `n` one bits. -/
def full : Nat := Nat.sub (Nat.pow 2 C.n) 1

def row (T : List Nat) (i y : Nat) : Nat :=
  Nat.land (Nat.shiftRight (nth T i) (Nat.mul y C.n)) C.full

/-- Raw table entry. -/
def D (i y z : Nat) : Nat := cond (bt (C.row C.T0 i y) z) 0 (cond (bt (C.row C.T1 i y) z) 1 2)

/-- Bit mask of `{z | D i y z = k}`. -/
def msk (i y : Nat) : Nat → Nat
  | 0 => C.row C.T0 i y
  | 1 => C.row C.T1 i y
  | _ + 2 => Nat.xor C.full (Nat.lor (C.row C.T0 i y) (C.row C.T1 i y))

/-- Table entry with a given code. -/
def look (k : Nat) : Nat := C.D (Nat.div (Nat.div k C.n) C.n) (Nat.mod (Nat.div k C.n) C.n) (Nat.mod k C.n)

/-- The colour of the triple `{a,b,c}`. -/
def col (a b c : Nat) : Nat := C.look (key C.p C.q C.m C.n a b c)

/-- `a` is a block start or a fixed point. -/
def rep (a : Nat) : Bool := cond (Nat.ble (Nat.succ a) C.q) (Nat.beq (Nat.mod a C.p) 0) true

def idx (a : Nat) : Nat := cond (Nat.ble (Nat.succ a) C.q) (Nat.div a C.p) (Nat.add C.m (Nat.sub a C.q))

/-- One bit at the start of every block. -/
def comb : Nat := Nat.div (Nat.sub (Nat.pow 2 C.q) 1) (Nat.sub (Nat.pow 2 C.p) 1)

/-- Positions `d < q` whose rotation by `t` does not wrap around / does wrap around. -/
def maskA (t : Nat) : Nat := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub C.p t)) 1) C.comb
def maskB (t : Nat) : Nat := Nat.mul (Nat.sub (Nat.pow 2 C.p) (Nat.pow 2 (Nat.sub C.p t))) C.comb
def maskF : Nat := Nat.sub (Nat.pow 2 C.n) (Nat.pow 2 C.q)

/-- Mask of `{d | sh t d ∈ M}`. -/
def rot (t M : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight M t) (C.maskA t))
    (Nat.land (Nat.shiftLeft M (Nat.sub C.p t)) (C.maskB t))) (Nat.land M C.maskF)

/-! ### The finite check -/

/-- The three masks used by `rot` contain the positions they should. -/
def chkRot : Bool :=
  (List.range (Nat.succ C.p)).all fun t => (List.range C.n).all fun d =>
    cond (Nat.ble (Nat.succ d) C.q)
      (cond (Nat.ble (Nat.succ (Nat.add (Nat.mod d C.p) t)) C.p) (bt (C.maskA t) d) (bt (C.maskB t) d))
      (bt C.maskF d)

/-- Mask of `{d | {b,c,d} has colour k}` for `b < c < d`: rebase at `b`, rotate the row back. -/
def far (b c k : Nat) : Nat :=
  C.rot (Nat.sub C.p (Nat.mod b C.p))
    (C.msk (C.idx b) (sh C.p C.q (Nat.sub C.p (Nat.mod b C.p)) c) k)

/-- No monochromatic `K_4` on `a < b < c < d` with `a` a representative. -/
def chkB (b : Nat) : Bool :=
  (List.range C.n).all fun a => cond (Nat.ble (Nat.succ a) b) (cond (C.rep a)
    ((List.range C.n).all fun c => cond (Nat.ble (Nat.succ b) c)
      ([0, 1, 2].all fun k => cond (Nat.beq (C.D (C.idx a) b c) k)
        (Nat.beq (Nat.shiftRight (Nat.land (Nat.land (C.msk (C.idx a) b k) (C.msk (C.idx a) c k))
          (C.far b c k)) (Nat.succ c)) 0) true) true) true) true

/-- Row `y` of slab `a` agrees with `col` if `y` is in the block of `a`; the other rows are
symmetric inside each block. -/
def chkY (a y : Nat) : Bool :=
  cond (Nat.ble (Nat.succ a) y)
    (cond (Nat.ble (Nat.succ y) (Nat.add a C.p))
      ((List.range C.n).all fun z => cond (Nat.ble (Nat.succ a) z)
        (cond (Nat.beq y z) true (Nat.beq (C.D (C.idx a) y z) (C.col a y z))) true)
      ((List.range C.p).all fun r => cond (Nat.ble (Nat.succ r) (Nat.mod y C.p))
        (Nat.beq (C.D (C.idx a) y (Nat.add (Nat.mul (Nat.div y C.p) C.p) r))
          (C.D (C.idx a) (Nat.add (Nat.mul (Nat.div y C.p) C.p) r) y)) true))
    true

def chkC (i : Nat) : Bool := (List.range C.n).all (C.chkY (Nat.mul i C.p))

/-- Job `j`: `chkB j` for `j < n`, then `chkC` for the `m` blocks. -/
def chk (j : Nat) : Bool := cond (Nat.ble (Nat.succ j) C.n) (C.chkB j) (C.chkC (Nat.sub j C.n))

end Cert

/-! ### Symmetry and shift invariance, for every table -/

theorem cond_ble {α} (v q : Nat) (x y : α) :
    cond (Nat.ble (Nat.succ v) q) x y = if v < q then x else y := by
  by_cases h : v < q
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]; rfl
  · rw [ite_eq_right h]
    cases hb : Nat.ble (Nat.succ v) q
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem sh_eq (p q t v : Nat) :
    sh p q t v = if v < q then v / p * p + (v % p + t) % p else v := cond_ble ..

theorem mn_eq (a b : Nat) : mn a b = a - (a - b) := rfl

theorem enc_swap (n u v w : Nat) : enc n u v w = enc n u w v := by
  have h1 : mn v w = mn w v := by simp only [mn_eq]; omega
  have h2 : Nat.add v (Nat.sub w v) = Nat.add w (Nat.sub v w) := by
    show v + (w - v) = w + (v - w); omega
  unfold enc; rw [h1, h2]

theorem code_swap (p q m n x y z : Nat) : code p q m n x y z = code p q m n x z y := by
  simp only [code, cond_ble]
  rw [enc_swap, enc_swap n (Nat.add m (Nat.sub x q))]
  by_cases hy : y < q <;> by_cases hz : z < q <;> simp only [hy, hz, ite_true, ite_false]

theorem key_swap12 (p q m n a b c : Nat) : key p q m n b a c = key p q m n a b c := by
  unfold key; rw [code_swap p q m n c b a]; simp only [mn_eq]; omega

theorem key_swap23 (p q m n a b c : Nat) : key p q m n a c b = key p q m n a b c := by
  unfold key; rw [code_swap p q m n a c b]; simp only [mn_eq]; omega

theorem Cert.col_swap12 (C : Cert) (a b c : Nat) : C.col b a c = C.col a b c := by
  unfold Cert.col; rw [key_swap12]

theorem Cert.col_swap23 (C : Cert) (a b c : Nat) : C.col a c b = C.col a b c := by
  unfold Cert.col; rw [key_swap23]

theorem mod_two {p x : Nat} (h : x < 2 * p) : x % p = if x < p then x else x - p := by
  by_cases hx : x < p
  · rw [ite_eq_left hx, Nat.mod_eq_of_lt hx]
  · rw [ite_eq_right hx, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hx), Nat.mod_eq_of_lt (by omega)]

/-- Rotation by `t` is injective on residues. -/
theorem rot_inj {p r s t : Nat} (hr : r < p) (hs : s < p) (ht : t ≤ p)
    (h : (r + t) % p = (s + t) % p) : r = s := by
  rw [mod_two (x := r + t) (by omega), mod_two (x := s + t) (by omega)] at h
  split at h <;> split at h <;> omega

section Shift
variable {p q m : Nat} (hp : 0 < p) (hq : q = p * m)
include hp

theorem sh_div {t v : Nat} (hv : v < q) : sh p q t v / p = v / p := by
  rw [sh_eq, ite_eq_left hv, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp)]; rfl

omit hp in
theorem sh_mod {t v : Nat} (hv : v < q) : sh p q t v % p = (v % p + t) % p := by
  rw [sh_eq, ite_eq_left hv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]

include hq

theorem sh_lt_iff (t v : Nat) : sh p q t v < q ↔ v < q := by
  by_cases hv : v < q
  · refine iff_of_true ?_ hv
    have h1 : v / p < m := Nat.div_lt_of_lt_mul (hq ▸ hv)
    have h2 := Nat.mod_lt (v % p + t) hp
    have h3 : (v / p + 1) * p ≤ m * p := Nat.mul_le_mul_right p h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [sh_eq, ite_eq_left hv, hq, Nat.mul_comm p m]; omega
  · rw [sh_eq, ite_eq_right hv]

/-- Rebasing at `x` undoes any simultaneous shift. -/
theorem sh_rebase {t x : Nat} (ht : t ≤ p) (hx : x < q) (y : Nat) :
    sh p q (p - sh p q t x % p) (sh p q t y) = sh p q (p - x % p) y := by
  by_cases hy : y < q
  · rw [sh_eq p q _ (sh p q t y), ite_eq_left ((sh_lt_iff hp hq t y).2 hy), sh_div hp hy,
      sh_mod hy, sh_mod hx, sh_eq p q _ y, ite_eq_left hy]
    have hr := Nat.mod_lt x hp
    have hs := Nat.mod_lt y hp
    generalize x % p = r at *
    generalize y % p = s at *
    congr 1
    rw [mod_two (x := s + t) (by omega), mod_two (x := r + t) (by omega)]
    rw [mod_two (x := s + (p - r)) (by omega), mod_two (by split <;> split <;> omega)]
    repeat' split
    all_goals omega
  · have h : ∀ t, sh p q t y = y := fun t => by rw [sh_eq, ite_eq_right hy]
    rw [h, h, h]

theorem code_shift (n : Nat) {t : Nat} (ht : t ≤ p) (x y z : Nat) :
    code p q m n (sh p q t x) (sh p q t y) (sh p q t z) = code p q m n x y z := by
  simp only [code, cond_ble, sh_lt_iff hp hq]
  by_cases hx : x < q
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hd : Nat.div (sh p q t x) p = Nat.div x p := sh_div hp hx
    have hr := sh_rebase hp hq ht hx
    rw [hd]
    exact congr (congrArg _ (hr y)) (hr z)
  · rw [ite_eq_right hx, ite_eq_right hx]
    by_cases hy : y < q
    · rw [ite_eq_left hy, ite_eq_left hy]
    · by_cases hz : z < q
      · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_left hz, ite_eq_left hz]
      · simp only [sh_eq, hx, hy, hz, ite_false]

theorem key_shift (n : Nat) {t : Nat} (ht : t ≤ p) (a b c : Nat) :
    key p q m n (sh p q t a) (sh p q t b) (sh p q t c) = key p q m n a b c := by
  unfold key; simp only [code_shift hp hq n ht]

/-- Rotating `a` to the start of its block keeps it below every larger point. -/
theorem sh_gt {n a y : Nat} (hqn : q ≤ n) (hay : a < y) (hyn : y < n) :
    a / p * p < sh p q (p - a % p) y ∧ sh p q (p - a % p) y < n := by
  have hr := Nat.mod_lt a hp
  have ea := Nat.div_add_mod a p
  rw [Nat.mul_comm] at ea
  by_cases hy : y < q
  · refine ⟨?_, Nat.lt_of_lt_of_le ((sh_lt_iff hp hq _ y).2 hy) hqn⟩
    have hs := Nat.mod_lt y hp
    have ey := Nat.div_add_mod y p
    rw [Nat.mul_comm] at ey
    have hle : a / p ≤ y / p := Nat.div_le_div_right (Nat.le_of_lt hay)
    rw [sh_eq, ite_eq_left hy]
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have := Nat.mul_le_mul_right p (show a / p + 1 ≤ y / p from hlt)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · rw [← heq] at ey ⊢
      rw [mod_two (x := y % p + (p - a % p)) (by omega)]; split <;> omega
  · rw [sh_eq, ite_eq_right hy]; omega

theorem sh_inj {t y z : Nat} (ht : t ≤ p) (hyz : y ≠ z) : sh p q t y ≠ sh p q t z := by
  intro he
  have hlt : y < q ↔ z < q := by rw [← sh_lt_iff hp hq t y, he, sh_lt_iff hp hq]
  by_cases hy : y < q
  · have hz := hlt.1 hy
    have hdv : y / p = z / p := by rw [← sh_div hp hy, he, sh_div hp hz]
    have hmd : (y % p + t) % p = (z % p + t) % p := by rw [← sh_mod hy, he, sh_mod hz]
    have hrs := rot_inj (Nat.mod_lt y hp) (Nat.mod_lt z hp) ht hmd
    exact hyz (by rw [← Nat.div_add_mod y p, ← Nat.div_add_mod z p, hdv, hrs])
  · rw [sh_eq, ite_eq_right hy, sh_eq, ite_eq_right (fun hz => hy (hlt.2 hz))] at he
    exact hyz he

omit hq in
theorem sh_base {a : Nat} (haq : a < q) : sh p q (p - a % p) a = a / p * p := by
  have hr := Nat.mod_lt a hp
  rw [sh_eq, ite_eq_left haq, mod_two (x := a % p + (p - a % p)) (by omega)]; split <;> omega

end Shift
/-! ### From representatives to all 4-subsets -/

/-- All four triples of `{a,b,c,d}` have the same colour. -/
def Mono (f : Nat → Nat → Nat → Nat) (a b c d : Nat) : Prop :=
  f a b c = f a b d ∧ f a b c = f a c d ∧ f a b c = f b c d

section Mono
variable {f : Nat → Nat → Nat → Nat}
  (s12 : ∀ a b c, f b a c = f a b c) (s23 : ∀ a b c, f a c b = f a b c)
include s12 s23

omit s23 in
theorem Mono.swap12 {a b c d : Nat} (h : Mono f a b c d) : Mono f b a c d := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [s12 a b c]
  · rw [s12 a b d]; exact h1
  · exact h3
  · exact h2

theorem Mono.swap23 {a b c d : Nat} (h : Mono f a b c d) : Mono f a c b d := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [s23 a b c]
  · exact h2
  · exact h1
  · rw [s12 b c d]; exact h3

omit s12 in
theorem Mono.swap34 {a b c d : Nat} (h : Mono f a b c d) : Mono f a b d c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [← h1]
  · rw [s23 a c d]; exact h2
  · rw [s23 b c d]; exact h3

/-- It suffices to refute `Mono` when the first point is the least one. -/
theorem no_mono_of_min {n : Nat}
    (H : ∀ a b c d, a < b → a < c → a < d → b ≠ c → b ≠ d → c ≠ d →
      a < n → b < n → c < n → d < n → ¬ Mono f a b c d)
    {a b c d : Nat} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) : ¬ Mono f a b c d := by
  intro h
  by_cases h1 : a < b ∧ a < c ∧ a < d
  · exact H a b c d h1.1 h1.2.1 h1.2.2 hbc hbd hcd ha hb hc hd h
  by_cases h2 : b < a ∧ b < c ∧ b < d
  · exact H b a c d h2.1 h2.2.1 h2.2.2 hac had hcd hb ha hc hd (h.swap12 s12)
  by_cases h3 : c < a ∧ c < b ∧ c < d
  · exact H c a b d h3.1 h3.2.1 h3.2.2 hab had hbd hc ha hb hd
      ((h.swap23 s12 s23).swap12 s12)
  · exact H d a b c (by omega) (by omega) (by omega) hab hac hbc hd ha hb hc
      (((h.swap34 s23).swap23 s12 s23).swap12 s12)

/-- With the first point least, it suffices to refute `Mono` on increasing quadruples. -/
theorem no_mono_of_sorted {n a : Nat}
    (H : ∀ b c d, a < b → b < c → c < d → d < n → ¬ Mono f a b c d)
    {b c d : Nat} (hab : a < b) (hac : a < c) (had : a < d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hb : b < n) (hc : c < n) (hd : d < n) : ¬ Mono f a b c d := by
  intro h
  rcases Nat.lt_or_gt_of_ne hbc with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hbd with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hcd with h3 | h3
  · exact H b c d hab h1 h3 hd h
  · exact H b d c hab h2 h3 hc (h.swap34 s23)
  · omega
  · exact H d b c had h2 h1 hc ((h.swap34 s23).swap23 s12 s23)
  · exact H c b d hac h1 h2 hd (h.swap23 s12 s23)
  · omega
  · exact H c d b hac h3 h2 hb ((h.swap23 s12 s23).swap34 s23)
  · exact H d c b had h3 h1 hb (((h.swap34 s23).swap23 s12 s23).swap34 s23)

end Mono

/-! ### The table against the colouring -/

theorem enc_of_lt {n u v w : Nat} (h : v < w) : enc n u v w = (u * n + v) * n + w := by
  have h1 : mn v w = v := by rw [mn_eq]; omega
  have h2 : Nat.add v (Nat.sub w v) = w := by show v + (w - v) = w; omega
  unfold enc; rw [h1, h2]; rfl

theorem enc_lt {n u v w x : Nat} (hvw : v < w) (hw : w < n) (hx : (u + 1) * n * n ≤ x) :
    enc n u v w < x := by
  rw [enc_of_lt hvw]
  have h1 : (u * n + v + 1) * n ≤ (u + 1) * n * n := by
    apply Nat.mul_le_mul_right; rw [Nat.add_mul, Nat.one_mul]; omega
  rw [Nat.add_mul (u * n + v), Nat.one_mul] at h1
  omega

theorem le_enc {n u u' v w : Nat} (h : u < u') : (u + 1) * n * n ≤ enc n u' v w := by
  have h1 : (u + 1) * n * n ≤ (u' * n + mn v w) * n :=
    Nat.mul_le_mul_right n (Nat.le_trans (Nat.mul_le_mul_right n h) (Nat.le_add_right ..))
  exact Nat.le_trans h1 (Nat.le_add_right ..)

theorem bt_eq (x z : Nat) : bt x z = x.testBit z := by
  show Nat.beq (1 &&& x >>> z) 1 = (1 &&& x >>> z != 0)
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> z) with h | h <;> rw [h] <;> rfl

namespace Cert
variable (C : Cert)

theorem D_lt (i y z : Nat) : C.D i y z < 3 := by
  unfold D; cases bt (C.row C.T0 i y) z <;> cases bt (C.row C.T1 i y) z <;> decide

theorem msk_D (i y : Nat) {z : Nat} (hz : z < C.n) :
    (C.msk i y (C.D i y z)).testBit z = true := by
  have hf : C.full.testBit z = true := by
    show (2 ^ C.n - 1).testBit z = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
  unfold D
  cases h0 : bt (C.row C.T0 i y) z
  · cases h1 : bt (C.row C.T1 i y) z
    · show (C.full ^^^ (C.row C.T0 i y ||| C.row C.T1 i y)).testBit z = true
      rw [bt_eq] at h0 h1
      rw [Nat.testBit_xor, Nat.testBit_or, h0, h1, hf]; rfl
    · rw [bt_eq] at h1; exact h1
  · rw [bt_eq] at h0; exact h0

theorem look_enc {u y z : Nat} (hyz : y < z) (hz : z < C.n) : C.look (enc C.n u y z) = C.D u y z := by
  have hn : 0 < C.n := Nat.lt_of_le_of_lt (Nat.zero_le _) hz
  have h1 : Nat.div (enc C.n u y z) C.n = u * C.n + y := by
    show enc C.n u y z / C.n = _
    rw [enc_of_lt hyz, Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hz]; rfl
  have h2 : Nat.mod (enc C.n u y z) C.n = z := by
    show enc C.n u y z % C.n = _
    rw [enc_of_lt hyz, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  have h3 : Nat.div (u * C.n + y) C.n = u := by
    show (u * C.n + y) / C.n = u
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.lt_trans hyz hz)]; rfl
  have h4 : Nat.mod (u * C.n + y) C.n = y := by
    show (u * C.n + y) % C.n = y
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_trans hyz hz)]
  unfold look; rw [h1, h2, h3, h4]

theorem idx_eq (a : Nat) : C.idx a = if a < C.q then a / C.p else C.m + (a - C.q) := cond_ble ..

theorem rep_mod {a : Nat} (hr : C.rep a = true) (ha : a < C.q) : a % C.p = 0 := by
  rw [rep, cond_ble, ite_eq_left ha] at hr; exact Nat.eq_of_beq_eq_true hr

section Valid
variable (hp : 0 < C.p) (hqn : C.q ≤ C.n)
include hp hqn

omit hqn in
/-- Lex-min leaves `{a,y,z}` alone if `a` is a representative and `y`, `z` are in later blocks. -/
theorem key_rep {a y z : Nat} (hr : C.rep a = true) (hay : a < y) (hyz : y < z) (hz : z < C.n)
    (hb : a < C.q → a + C.p ≤ y) :
    key C.p C.q C.m C.n a y z = enc C.n (C.idx a) y z := by
  have hq : C.q = C.p * C.m := rfl
  have low {x : Nat} (hx : (C.idx a + 1) * C.n * C.n ≤ x) := enc_lt hyz hz hx
  have main (h1 : code C.p C.q C.m C.n a y z = enc C.n (C.idx a) y z)
      (h2 : (C.idx a + 1) * C.n * C.n ≤ code C.p C.q C.m C.n y a z)
      (h3 : (C.idx a + 1) * C.n * C.n ≤ code C.p C.q C.m C.n z a y) :
      key C.p C.q C.m C.n a y z = enc C.n (C.idx a) y z := by
    have := low h2; have := low h3
    unfold key; rw [h1]; simp only [mn_eq]; omega
  by_cases ha : a < C.q
  · have hm := C.rep_mod hr ha
    have hi : C.idx a = a / C.p := by rw [idx_eq, ite_eq_left ha]
    have hs : ∀ v, sh C.p C.q (C.p - a % C.p) v = v := by
      intro v
      rw [sh_eq, hm, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
      split
      · rw [Nat.mul_comm]; exact Nat.div_add_mod v C.p
      · rfl
    have hlt : ∀ v, y ≤ v → a / C.p < v / C.p := by
      intro v hv
      have h : (a + C.p) / C.p ≤ v / C.p := Nat.div_le_div_right (Nat.le_trans (hb ha) hv)
      rw [Nat.add_div_right a hp] at h; exact h
    have big : (a / C.p + 1) * C.n * C.n ≤ Nat.mul C.n (Nat.mul C.n C.n) := by
      show _ ≤ C.n * (C.n * C.n)
      rw [← Nat.mul_assoc]
      have : a / C.p ≤ a := Nat.div_le_self ..
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have other : ∀ v w, y ≤ v →
        (a / C.p + 1) * C.n * C.n ≤ code C.p C.q C.m C.n v a w := by
      intro v w hv
      simp only [code, cond_ble]
      by_cases hvq : v < C.q
      · rw [ite_eq_left hvq]; exact le_enc (hlt v hv)
      · rw [ite_eq_right hvq, ite_eq_left ha]; exact big
    refine main ?_ (hi ▸ other y z (Nat.le_refl _)) (hi ▸ other z y (Nat.le_of_lt hyz))
    simp only [code, cond_ble]
    rw [ite_eq_left ha, hi]
    exact congr (congrArg _ (hs y)) (hs z)
  · have hi : C.idx a = C.m + (a - C.q) := by rw [idx_eq, ite_eq_right ha]
    have fixed : ∀ u v w, ¬ u < C.q → ¬ v < C.q → ¬ w < C.q →
        code C.p C.q C.m C.n u v w = enc C.n (C.m + (u - C.q)) v w := by
      intro u v w hu hv hw
      simp only [code, cond_ble, hu, hv, hw, ite_false]; rfl
    have hy : ¬ y < C.q := by omega
    have hz' : ¬ z < C.q := by omega
    refine main (by rw [fixed a y z ha hy hz', hi]) ?_ ?_
    · rw [fixed y a z hy ha hz']; exact le_enc (by omega)
    · rw [fixed z a y hz' ha hy]; exact le_enc (by omega)

omit hqn in
/-- The table is the colouring wherever the main check reads it. -/
theorem D_eq_col (hC : (List.range C.m).all C.chkC = true) {a y z : Nat} (hr : C.rep a = true)
    (hay : a < y) (haz : a < z) (hy : y < C.n) (hz : z < C.n) (hne : y ≠ z)
    (h : y < z ∨ (a < C.q ∧ y / C.p = z / C.p)) : C.D (C.idx a) y z = C.col a y z := by
  have far {v w : Nat} (hav : a < v) (hvw : v < w) (hw : w < C.n) (hb : a < C.q → a + C.p ≤ v) :
      C.D (C.idx a) v w = C.col a v w := by
    unfold col; rw [C.key_rep hp hr hav hvw hw hb, C.look_enc hvw hw]
  by_cases ha : a < C.q
  · have ea : Nat.mul (a / C.p) C.p = a := by
      show a / C.p * C.p = a
      have := Nat.div_add_mod a C.p
      rw [C.rep_mod hr ha, Nat.mul_comm] at this; exact this
    have hi : a / C.p < C.m := Nat.div_lt_of_lt_mul ha
    have hY := List.all_eq_true.1 (List.all_eq_true.1 hC _ (List.mem_range.2 hi)) y
      (List.mem_range.2 hy)
    rw [ea, chkY, cond_ble, ite_eq_left hay, cond_ble] at hY
    by_cases hb : y < Nat.add a C.p
    · rw [ite_eq_left hb] at hY
      have h1 := List.all_eq_true.1 hY z (List.mem_range.2 hz)
      rw [cond_ble, ite_eq_left haz] at h1
      cases he : Nat.beq y z
      · rw [he] at h1; exact Nat.eq_of_beq_eq_true h1
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    · rw [ite_eq_right hb] at hY
      have hb' : a + C.p ≤ y := Nat.le_of_not_lt hb
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact far hay hlt hz fun _ => hb'
      · have hd : y / C.p = z / C.p := by
          rcases h with h | h
          · omega
          · exact h.2
        have ey := Nat.div_add_mod y C.p
        have ez := Nat.div_add_mod z C.p
        rw [← hd] at ez
        have h1 := List.all_eq_true.1 hY (z % C.p) (List.mem_range.2 (Nat.mod_lt z hp))
        have hz' : Nat.add (Nat.mul (Nat.div y C.p) C.p) (z % C.p) = z := by
          show y / C.p * C.p + z % C.p = z
          rw [Nat.mul_comm]; exact ez
        have hlt : z % C.p < Nat.mod y C.p := by show z % C.p < y % C.p; omega
        rw [cond_ble, ite_eq_left hlt, hz'] at h1
        rw [Nat.eq_of_beq_eq_true h1, ← C.col_swap23]
        refine far haz hgt hy fun _ => ?_
        -- `z` is in the block of `y`, hence not in the block of `a`
        have h2 : (a + C.p) / C.p ≤ y / C.p := Nat.div_le_div_right hb'
        rw [Nat.add_div_right a hp, hd] at h2
        have h3 := Nat.mul_le_mul_right C.p h2
        have h4 : a / C.p * C.p = a := ea
        have h5 : z / C.p * C.p ≤ z := Nat.div_mul_le_self ..
        rw [Nat.succ_mul, h4] at h3; omega
  · rcases h with h | h
    · exact far hay h hz fun h' => absurd h' ha
    · exact absurd h.1 ha

omit hqn in
theorem rot_testBit (hR : C.chkRot = true) {t d M : Nat} (ht : t ≤ C.p) (hd : d < C.n)
    (h : M.testBit (sh C.p C.q t d) = true) : (C.rot t M).testBit d = true := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hR t (List.mem_range.2 (Nat.lt_succ_of_le ht)))
    d (List.mem_range.2 hd)
  simp only [cond_ble, bt_eq] at h1
  show (((M >>> t &&& C.maskA t) ||| (M <<< (C.p - t) &&& C.maskB t)) ||| (M &&& C.maskF)).testBit d
    = true
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  rw [sh_eq] at h
  have hs := Nat.mod_lt d hp
  have ed := Nat.div_add_mod d C.p
  rw [Nat.mul_comm] at ed
  by_cases hdq : d < C.q
  · rw [ite_eq_left hdq] at h h1
    rw [mod_two (x := d % C.p + t) (by omega)] at h
    by_cases hw : d % C.p + t < C.p
    · rw [ite_eq_left (show Nat.add (Nat.mod d C.p) t < C.p from hw)] at h1
      rw [ite_eq_left hw, show d / C.p * C.p + (d % C.p + t) = t + d by omega] at h
      rw [h, h1]; rfl
    · rw [ite_eq_right (show ¬ Nat.add (Nat.mod d C.p) t < C.p from hw)] at h1
      rw [ite_eq_right hw, show d / C.p * C.p + (d % C.p + t - C.p) = d - (C.p - t) by omega] at h
      rw [h, h1, decide_eq_true (show d ≥ C.p - t by omega)]
      simp only [Bool.and_true, Bool.or_true, Bool.true_or]
  · rw [ite_eq_right hdq] at h h1
    rw [h, h1]; simp only [Bool.and_true, Bool.or_true]

/-- `far b c k` contains every `d > c` with `{b,c,d}` of colour `k`. -/
theorem far_testBit (hR : C.chkRot = true) (hC : (List.range C.m).all C.chkC = true)
    {b c d : Nat} (hbc : b < c) (hcd : c < d) (hd : d < C.n) :
    (C.far b c (C.col b c d)).testBit d = true := by
  have hq : C.q = C.p * C.m := rfl
  have ht : C.p - b % C.p ≤ C.p := Nat.sub_le ..
  refine C.rot_testBit hp hR ht hd ?_
  show (C.msk (C.idx b) (sh C.p C.q (C.p - b % C.p) c) (C.col b c d)).testBit
    (sh C.p C.q (C.p - b % C.p) d) = true
  by_cases hb : b < C.q
  · have hc' := sh_gt hp hq hqn hbc (Nat.lt_trans hcd hd)
    have hd' := sh_gt hp hq hqn (Nat.lt_trans hbc hcd) hd
    have hne := sh_inj hp hq ht (Nat.ne_of_lt hcd)
    have hb0 : b / C.p * C.p < C.q := Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) hb
    have hrep : C.rep (b / C.p * C.p) = true := by
      have : Nat.mod (b / C.p * C.p) C.p = 0 := Nat.mul_mod_left ..
      rw [rep, cond_ble, this]; split <;> rfl
    have hidx : C.idx b = C.idx (b / C.p * C.p) := by
      rw [idx_eq, idx_eq, ite_eq_left hb, ite_eq_left hb0, Nat.mul_div_cancel _ hp]
    have hcol : C.col b c d = C.col (b / C.p * C.p) (sh C.p C.q (C.p - b % C.p) c)
        (sh C.p C.q (C.p - b % C.p) d) := by
      rw [← sh_base hp hb]; unfold col; rw [key_shift hp hq C.n ht]
    have hord : sh C.p C.q (C.p - b % C.p) c < sh C.p C.q (C.p - b % C.p) d ∨
        (b / C.p * C.p < C.q ∧
          sh C.p C.q (C.p - b % C.p) c / C.p = sh C.p C.q (C.p - b % C.p) d / C.p) := by
      by_cases hlt : sh C.p C.q (C.p - b % C.p) c < sh C.p C.q (C.p - b % C.p) d
      · exact Or.inl hlt
      · refine Or.inr ⟨hb0, ?_⟩
        have hdq : d < C.q := by
          refine Decidable.byContradiction fun hdq => hlt ?_
          rw [sh_eq C.p C.q _ d, ite_eq_right hdq]
          by_cases hcq : c < C.q
          · have := (sh_lt_iff hp hq (C.p - b % C.p) c).2 hcq; omega
          · rw [sh_eq, ite_eq_right hcq]; exact hcd
        have h1 : c / C.p ≤ d / C.p := Nat.div_le_div_right (Nat.le_of_lt hcd)
        have h2 := Nat.div_le_div_right (c := C.p) (Nat.le_of_not_lt hlt)
        rw [sh_div hp hdq, sh_div hp (Nat.lt_trans hcd hdq)] at h2 ⊢
        exact Nat.le_antisymm h1 h2
    rw [hcol, hidx, ← C.D_eq_col hp hC hrep hc'.1 hd'.1 hc'.2 hd'.2 hne hord]
    exact C.msk_D _ _ hd'.2
  · have hrep : C.rep b = true := by rw [rep, cond_ble, ite_eq_right hb]
    have hs : ∀ v, b < v → sh C.p C.q (C.p - b % C.p) v = v := fun v hv => by
      rw [sh_eq, ite_eq_right (by omega)]
    rw [hs c hbc, hs d (Nat.lt_trans hbc hcd), ← C.D_eq_col hp hC hrep hbc
      (Nat.lt_trans hbc hcd) (Nat.lt_trans hcd hd) hd (Nat.ne_of_lt hcd) (Or.inl hcd)]
    exact C.msk_D _ _ hd

theorem chk_sound (hR : C.chkRot = true) (hC : (List.range C.m).all C.chkC = true)
    (hB : (List.range C.n).all C.chkB = true) {a : Nat} (hr : C.rep a = true) (b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < C.n) : ¬ Mono C.col a b c d := by
  rintro ⟨h1, h2, h3⟩
  have hc := Nat.lt_trans hcd hd
  have hb := Nat.lt_trans hbc hc
  have hac := Nat.lt_trans hab hbc
  have hbd := Nat.lt_trans hbc hcd
  have eq {y z : Nat} (hay : a < y) (hyz : y < z) (hz : z < C.n) :
      C.D (C.idx a) y z = C.col a y z :=
    C.D_eq_col hp hC hr hay (Nat.lt_trans hay hyz) (Nat.lt_trans hyz hz) hz
      (Nat.ne_of_lt hyz) (Or.inl hyz)
  have hA := List.all_eq_true.1 (List.all_eq_true.1 hB b (List.mem_range.2 hb)) a
    (List.mem_range.2 (Nat.lt_trans hab hb))
  rw [cond_ble, ite_eq_left hab, hr, Bool.cond_true] at hA
  have hc1 := List.all_eq_true.1 hA c (List.mem_range.2 hc)
  rw [cond_ble, ite_eq_left hbc] at hc1
  have hk : C.D (C.idx a) b c ∈ [0, 1, 2] := by
    have := C.D_lt (C.idx a) b c
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hK := List.all_eq_true.1 hc1 _ hk
  rw [Nat.beq_refl, Bool.cond_true, eq hab hbc hc] at hK
  have m1 := C.msk_D (C.idx a) b hd
  have m2 := C.msk_D (C.idx a) c hd
  have m3 := C.far_testBit hp hqn hR hC hbc hcd hd
  rw [eq hab hbd hd, ← h1] at m1
  rw [eq hac hcd hd, ← h2] at m2
  rw [← h3] at m3
  have h0 : ((C.msk (C.idx a) b (C.col a b c) &&& C.msk (C.idx a) c (C.col a b c)) &&&
      C.far b c (C.col a b c)) >>> (c + 1) = 0 := Nat.eq_of_beq_eq_true hK
  have ht := congrArg (Nat.testBit · (d - (c + 1))) h0
  simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at ht
  rw [show c + 1 + (d - (c + 1)) = d by omega, Nat.testBit_and, Nat.testBit_and, m1, m2, m3] at ht
  exact Bool.noConfusion ht

end Valid
end Cert

/-- **Main theorem.** A table passing the finite check yields the Ramsey colouring. -/
theorem main (C : Cert) {n : Nat} (hn : C.n = n) (hp : 0 < C.p) (hqn : C.q ≤ C.n)
    (hR : C.chkRot = true) (h : (List.range (C.n + C.m)).all C.chk = true) :
    ∃ color3 : Fin n → Fin n → Fin n → Fin 3,
      (∀ a b c, color3 b a c = color3 a b c) ∧
      (∀ a b c, color3 a c b = color3 a b c) ∧
      (∀ v0 v1 v2 v3 : Fin n,
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
        ¬ (color3 v0 v1 v2 = color3 v0 v1 v3 ∧
           color3 v0 v1 v2 = color3 v0 v2 v3 ∧
           color3 v0 v1 v2 = color3 v1 v2 v3)) := by
  subst hn
  have hB : (List.range C.n).all C.chkB = true := by
    refine List.all_eq_true.2 fun j hj => ?_
    have hj := List.mem_range.1 hj
    have := List.all_eq_true.1 h j (List.mem_range.2 (by omega))
    rwa [Cert.chk, cond_ble, ite_eq_left hj] at this
  have hC : (List.range C.m).all C.chkC = true := by
    refine List.all_eq_true.2 fun i hi => ?_
    have hi := List.mem_range.1 hi
    have := List.all_eq_true.1 h (C.n + i) (List.mem_range.2 (by omega))
    rw [Cert.chk, cond_ble, ite_eq_right (by omega)] at this
    rwa [show Nat.sub (C.n + i) C.n = i from Nat.add_sub_cancel_left ..] at this
  have hq : C.q = C.p * C.m := rfl
  have s12 := C.col_swap12
  have s23 := C.col_swap23
  refine ⟨fun a b c => ⟨C.col a b c, C.D_lt ..⟩,
    fun a b c => Fin.ext (s12 ..), fun a b c => Fin.ext (s23 ..), ?_⟩
  intro v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 hM
  refine no_mono_of_min (n := C.n) s12 s23 ?_ (Fin.val_ne_of_ne h01) (Fin.val_ne_of_ne h02)
    (Fin.val_ne_of_ne h03) (Fin.val_ne_of_ne h12) (Fin.val_ne_of_ne h13) (Fin.val_ne_of_ne h23)
    v0.2 v1.2 v2.2 v3.2
    ⟨congrArg Fin.val hM.1, congrArg Fin.val hM.2.1, congrArg Fin.val hM.2.2⟩
  intro a b c d hab hac had hbc hbd hcd ha hb hc hd hm
  by_cases haq : a < C.q
  · -- rotate `a` to the start of its block
    have ht : C.p - a % C.p ≤ C.p := Nat.sub_le ..
    have gt {y : Nat} (h1 : a < y) (h2 : y < C.n) := sh_gt hp hq hqn h1 h2
    have hrep : C.rep (a / C.p * C.p) = true := by
      have : Nat.mod (a / C.p * C.p) C.p = 0 := Nat.mul_mod_left ..
      rw [Cert.rep, cond_ble, this]; split <;> rfl
    have sinv : ∀ x y z, C.col (sh C.p C.q (C.p - a % C.p) x) (sh C.p C.q (C.p - a % C.p) y)
        (sh C.p C.q (C.p - a % C.p) z) = C.col x y z := fun x y z => by
      unfold Cert.col; rw [key_shift hp hq C.n ht]
    refine no_mono_of_sorted (n := C.n) s12 s23 (C.chk_sound hp hqn hR hC hB hrep) (gt hab hb).1
      (gt hac hc).1 (gt had hd).1 (sh_inj hp hq ht hbc) (sh_inj hp hq ht hbd)
      (sh_inj hp hq ht hcd) (gt hab hb).2 (gt hac hc).2 (gt had hd).2 ?_
    rw [← sh_base hp haq]
    exact ⟨by rw [sinv, sinv]; exact hm.1, by rw [sinv, sinv]; exact hm.2.1,
      by rw [sinv, sinv]; exact hm.2.2⟩
  · have hrep : C.rep a = true := by rw [Cert.rep, cond_ble, ite_eq_right haq]
    exact no_mono_of_sorted s12 s23 (C.chk_sound hp hqn hR hC hB hrep) hab hac had hbc hbd hcd
      hb hc hd hm

/-- Glue for shards. -/
theorem list_all_append {f : Nat → Bool} {l₁ l₂ : List Nat} (h₁ : l₁.all f = true)
    (h₂ : l₂.all f = true) : (l₁ ++ l₂).all f = true := by
  rw [List.all_append, h₁, h₂]; rfl

end Ramsey
