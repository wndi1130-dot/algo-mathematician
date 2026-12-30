import Ramsey.Sound
import Ramsey.N109.Shard0
import Ramsey.N109.Shard1
import Ramsey.N109.Shard2
import Ramsey.N109.Shard3
import Ramsey.N109.Shard4
import Ramsey.N109.Shard5

open Ramsey

/-- Finite check for `R4443_n109_ext_n109_plus1.txt` (SHA-256 C1AD2A8793734D2AFE5A99A59D70C77752416B7D5DA26BD7C1B8035682BE86CB). -/
theorem cert_109 : (List.range 123).all N109.cert.chk = true := by
  rw [show List.range 123 =
    N109.seg0 ++ (N109.seg1 ++ (N109.seg2 ++ (N109.seg3 ++ (N109.seg4 ++ (N109.seg5))))) from
    by decide +kernel]
  exact list_all_append N109.shard0 (list_all_append N109.shard1 (list_all_append N109.shard2 (list_all_append N109.shard3 (list_all_append N109.shard4 (N109.shard5)))))

/-- `R(4,4,4;3) ≥ 110`: a 3-colouring of the triples of 109 points without monochromatic `K_4`. -/
theorem R4_4_4_3_ge_110 :
    ∃ color3 : Fin 109 → Fin 109 → Fin 109 → Fin 3,
      (∀ a b c, color3 b a c = color3 a b c) ∧
      (∀ a b c, color3 a c b = color3 a b c) ∧
      (∀ v0 v1 v2 v3 : Fin 109,
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 →
        v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
        ¬ (color3 v0 v1 v2 = color3 v0 v1 v3 ∧
           color3 v0 v1 v2 = color3 v0 v2 v3 ∧
           color3 v0 v1 v2 = color3 v1 v2 v3)) :=
  Ramsey.main N109.cert rfl (by decide) (by decide +kernel) (by decide +kernel) cert_109

#print axioms R4_4_4_3_ge_110
