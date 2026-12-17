import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.TwistedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} (hC : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ)
include hC hξ

theorem untiltFieldNorm_mul (z w : UntiltField Vp ξ) : untiltFieldNorm Vp ξ (z * w) = untiltFieldNorm Vp ξ z * untiltFieldNorm Vp ξ w := (hC ξ hξ).2.2.1 z w

theorem untiltFieldNorm_add_le_max (z w : UntiltField Vp ξ) : untiltFieldNorm Vp ξ (z + w) ≤ max (untiltFieldNorm Vp ξ z) (untiltFieldNorm Vp ξ w) := (hC ξ hξ).2.2.2.1 z w

theorem untiltFieldNorm_zero : untiltFieldNorm Vp ξ 0 = 0 := ((hC ξ hξ).2.2.2.2.1 0).2 rfl

theorem untiltFieldNorm_one : untiltFieldNorm Vp ξ 1 = 1 := by
  have h := untiltFieldNorm_mul hC hξ 1 1
  rw [one_mul] at h
  have : IsDomain (UntiltRing Vp ξ) := (hC ξ hξ).2.1
  have h0 : untiltFieldNorm Vp ξ 1 ≠ 0 := fun h' => one_ne_zero (((hC ξ hξ).2.2.2.2.1 1).1 h')
  exact (mul_eq_left₀ h0).1 h.symm

theorem untiltFieldNorm_neg (z : UntiltField Vp ξ) : untiltFieldNorm Vp ξ (-z) = untiltFieldNorm Vp ξ z := by
  have h1 : untiltFieldNorm Vp ξ (-1) * untiltFieldNorm Vp ξ (-1) = 1 := by rw [← untiltFieldNorm_mul hC hξ, neg_one_mul, neg_neg, untiltFieldNorm_one hC hξ]
  have h2 : untiltFieldNorm Vp ξ (-1) = 1 := by
    apply NNReal.coe_injective
    have h3 : ((untiltFieldNorm Vp ξ (-1) : ℝ)) * (untiltFieldNorm Vp ξ (-1) : ℝ) = 1 := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ untiltFieldNorm Vp ξ (-1) := NNReal.coe_nonneg _
    simp only [NNReal.coe_one]
    nlinarith
  rw [← neg_one_mul, untiltFieldNorm_mul hC hξ, h2, one_mul]

theorem untiltFieldNorm_sub_comm (z w : UntiltField Vp ξ) : untiltFieldNorm Vp ξ (z - w) = untiltFieldNorm Vp ξ (w - z) := by
  rw [← neg_sub, untiltFieldNorm_neg hC hξ]

theorem untiltFieldNorm_lt_one_iff_of_sub_lt_one {z w : UntiltField Vp ξ} (h : untiltFieldNorm Vp ξ (z - w) < 1) (hw : untiltFieldNorm Vp ξ w ≤ 1) :
    untiltFieldNorm Vp ξ z ≤ 1 ∧ (untiltFieldNorm Vp ξ z < 1 ↔ untiltFieldNorm Vp ξ w < 1) := by
  have ez : z = (z - w) + w := by ring
  have ew : w = (w - z) + z := by ring
  refine ⟨?_, ⟨fun hz => ?_, fun hw' => ?_⟩⟩
  · rw [ez]; exact (untiltFieldNorm_add_le_max hC hξ _ _).trans (max_le h.le hw)
  · rw [ew]; exact lt_of_le_of_lt (untiltFieldNorm_add_le_max hC hξ _ _) (max_lt (by rw [untiltFieldNorm_sub_comm hC hξ]; exact h) hz)
  · rw [ez]; exact lt_of_le_of_lt (untiltFieldNorm_add_le_max hC hξ _ _) (max_lt h hw')
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_localizationAt_iff {A : Subalgebra Λ K} {q : Ideal A} (hq : q.IsPrime) (b : A) :
    IsUnitIn (localizationAt A q) (b : K) ↔ b ∉ q := by
  refine ⟨fun hU hb => ?_, isUnitIn_localizationAt_of_not_mem⟩
  obtain ⟨a, s, hs, e⟩ := (mem_localizationAt_iff hq).1 hU.2.2
  have hb0 : (b : K) ≠ 0 := hU.2.1
  have hs0 := coe_ne_zero_of_not_mem hs
  have e2 : ((s : A) : K) = ((a * b : A) : K) := by
    push_cast
    rw [eq_div_iff hs0] at e
    calc (s : K) = (b : K)⁻¹ * s * b := by field_simp
      _ = a * b := by rw [e]
  have e3 : s = a * b := Subtype.ext e2
  exact hs (e3 ▸ q.mul_mem_left a hb)
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
