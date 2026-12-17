import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace StalkSpan

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

abbrev stalkSpan (I : IdealSheaf k K) (R : Subalgebra k K) : Submodule R K := Submodule.span R (I R)

theorem idealPow_eq_stalkSpan_pow (I : IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) : idealPow I n R = ((stalkSpan I R ^ n : Submodule R K) : Set K) :=
  rfl

theorem idealMul_eq_stalkSpan_mul (I J : IdealSheaf k K) (R : Subalgebra k K) : idealMul I J R = ((stalkSpan I R * stalkSpan J R : Submodule R K) : Set K) := by
  unfold idealMul spanIn
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_mul]
  show (∃ a ∈ I R, ∃ b ∈ J R, f = a * b) ↔ _
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem idealAdd_eq_stalkSpan_sup (I J : IdealSheaf k K) (R : Subalgebra k K) : idealAdd I J R = ((stalkSpan I R ⊔ stalkSpan J R : Submodule R K) : Set K) := by
  unfold idealAdd spanIn
  rw [Submodule.span_union]

theorem stalkSpan_eq_of_eq_coe {I : IdealSheaf k K} {R : Subalgebra k K} {N : Submodule R K} (h : I R = (N : Set K)) : stalkSpan I R = N := by
  unfold stalkSpan
  rw [h, Submodule.span_eq]

theorem stalkSpan_idealPow (I : IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) : stalkSpan (idealPow I n) R = stalkSpan I R ^ n :=
  stalkSpan_eq_of_eq_coe (idealPow_eq_stalkSpan_pow I n R)

theorem stalkSpan_idealMul (I J : IdealSheaf k K) (R : Subalgebra k K) : stalkSpan (idealMul I J) R = stalkSpan I R * stalkSpan J R :=
  stalkSpan_eq_of_eq_coe (idealMul_eq_stalkSpan_mul I J R)

theorem stalkSpan_le_one {I : IdealSheaf k K} {R : Subalgebra k K} (h : I R ⊆ (R : Set K)) : stalkSpan I R ≤ 1 := by
  rw [Submodule.span_le]
  intro x hx
  rw [SetLike.mem_coe, Submodule.one_eq_range]
  exact ⟨⟨x, h hx⟩, rfl⟩

theorem stalkSpan_pow_le_of_idealPow_subset {I J : IdealSheaf k K} {R : Subalgebra k K} {m n : ℕ} (h : idealPow I m R ⊆ idealPow J n R) :
    stalkSpan I R ^ m ≤ stalkSpan J R ^ n := by
  rw [idealPow_eq_stalkSpan_pow, idealPow_eq_stalkSpan_pow] at h
  exact SetLike.coe_subset_coe.1 h

theorem idealAdd_eq_idealPow_of_idealPow_subset {Js π lam : IdealSheaf k K} {R : Subalgebra k K} (a : ℕ) (hJs : Js R ⊆ (R : Set K))
    (hge : idealPow π 6 R ⊆ idealPow lam 16 R) :
    idealAdd (idealMul Js (idealPow π (6 * a))) (idealPow lam (16 * a)) R = idealPow lam (16 * a) R := by
  rw [idealAdd_eq_stalkSpan_sup, stalkSpan_idealMul, stalkSpan_idealPow, stalkSpan_idealPow, idealPow_eq_stalkSpan_pow]
  congr 1
  apply sup_eq_right.2
  have h1 : stalkSpan π R ^ (6 * a) ≤ stalkSpan lam R ^ (16 * a) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left' (stalkSpan_pow_le_of_idealPow_subset hge) a
  calc stalkSpan Js R * stalkSpan π R ^ (6 * a) ≤ 1 * stalkSpan π R ^ (6 * a) := mul_le_mul' (stalkSpan_le_one hJs) le_rfl
    _ = stalkSpan π R ^ (6 * a) := one_mul _
    _ ≤ _ := h1

theorem idealAdd_eq_idealMul_of_idealPow_subset {Js π lam : IdealSheaf k K} {R : Subalgebra k K} (a : ℕ) (hM : idealPow π (4 * a) R ⊆ Js R)
    (hle : idealPow lam 16 R ⊆ idealPow π 10 R) :
    idealAdd (idealMul Js (idealPow π (6 * a))) (idealPow lam (16 * a)) R = idealMul Js (idealPow π (6 * a)) R := by
  rw [idealAdd_eq_stalkSpan_sup, stalkSpan_idealMul, stalkSpan_idealPow, stalkSpan_idealPow, idealMul_eq_stalkSpan_mul, stalkSpan_idealPow]
  congr 1
  apply sup_eq_left.2
  have h4 : stalkSpan π R ^ (4 * a) ≤ stalkSpan Js R := by
    rw [← stalkSpan_idealPow]
    exact Submodule.span_le.2 (fun x hx => Submodule.subset_span (hM hx))
  calc stalkSpan lam R ^ (16 * a) ≤ stalkSpan π R ^ (10 * a) := by
        rw [pow_mul, pow_mul]
        exact pow_le_pow_left' (stalkSpan_pow_le_of_idealPow_subset hle) a
    _ = stalkSpan π R ^ (4 * a) * stalkSpan π R ^ (6 * a) := by rw [← pow_add]; ring_nf
    _ ≤ stalkSpan Js R * stalkSpan π R ^ (6 * a) := mul_le_mul' h4 le_rfl

end
end StalkSpan
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
