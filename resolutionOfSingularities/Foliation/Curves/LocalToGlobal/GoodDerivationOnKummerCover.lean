import Foliation.Curves.LocalToGlobal.ResidueFieldAlgebraic

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem isGood_resDer_of_isGoodDerivation (H : Subalgebra k E) [IsLocalRing H] (hmax : ∀ h : H, h ∈ maximalIdeal H ↔ (h : E) ∈ S.positiveValuationSet)
    (θ : Derivation k E E) (hθ : ∀ x ∈ H, θ x ∈ H) (hg : S.IsGoodDerivation H θ) :
    Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra H θ hθ) := by
  have hmI : S.positiveValuationIdeal H = maximalIdeal H := by
    unfold positiveValuationIdeal
    have : {a : H | (a : E) ∈ S.positiveValuationSet} = (maximalIdeal H : Set H) := by ext a; exact (hmax a).symm
    rw [this, Ideal.span_eq]
  rcases hg with ⟨s, hs, hns⟩ | hN
  · left
    refine ⟨⟨s, hs⟩, fun h' => hns ?_⟩
    exact (hmax _).1 h'
  · right
    intro n
    obtain ⟨s, hs, hlt, hnot⟩ := hN n
    refine ⟨⟨s, hs⟩, (hmax _).2 hlt, fun h' => hnot ?_⟩
    refine ⟨(⇑(restrictDerivationToSubalgebra H θ hθ))^[n] ⟨s, hs⟩, iterate_resDer_coe H θ hθ n ⟨s, hs⟩, ?_⟩
    rw [hmI]; exact h'

theorem mem_maximalIdeal_Stil_iff (hS : S.IsStandard) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) [IsLocalRing (S.chartInterKummer c M)]
    (s : S.chartInterKummer c M) : s ∈ maximalIdeal (S.chartInterKummer c M) ↔ (s : E) ∈ S.positiveValuationSet := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    by_contra hP
    obtain ⟨h0, hi⟩ := inverse_mem_henselRing_of_norm_ev_eq_one hS hL2 hD5 hc hM (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 s.2).1 hP
    exact hnu ⟨⟨s, ⟨(s : E)⁻¹, mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hi, inv_mem (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 s.2).2⟩⟩,
      Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
  · intro hP hu
    have hOsh := henselRing_le_Osh hS hL2 hD5 hc hM
    obtain ⟨u, hu'⟩ := hu
    have h1 : (s : E) * ((u⁻¹ : (↥(S.chartInterKummer c M))ˣ) : S.chartInterKummer c M) = 1 := by
      rw [← hu']; exact congrArg Subtype.val u.mul_inv
    have hvR : (((u⁻¹ : (↥(S.chartInterKummer c M))ˣ) : S.chartInterKummer c M) : E) ∈ S.chartScaledHenselization c M := (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 (Subtype.mem _)).1
    have he := hS.residueEval_mul _ (hOsh (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 s.2).1) _ (hOsh hvR)
    rw [h1, ev_one_of_isStandard hS] at he
    have hle : ‖S.residueEval (((u⁻¹ : (↥(S.chartInterKummer c M))ˣ) : S.chartInterKummer c M) : E)‖ ≤ 1 := norm_ev_le_one_of_mem_henselRing hS hL2 hD5 hc hM hvR
    have hlt : ‖S.residueEval (s : E)‖ < 1 := hP
    have : (1 : ℝ) = ‖S.residueEval (s : E)‖ * ‖S.residueEval (((u⁻¹ : (↥(S.chartInterKummer c M))ˣ) : S.chartInterKummer c M) : E)‖ := by
      rw [← norm_mul, ← he, norm_one]
    nlinarith [norm_nonneg (S.residueEval (s : E)), norm_nonneg (S.residueEval (((u⁻¹ : (↥(S.chartInterKummer c M))ˣ) : S.chartInterKummer c M) : E))]

end

end Foliation.Curves.LocalToGlobal
