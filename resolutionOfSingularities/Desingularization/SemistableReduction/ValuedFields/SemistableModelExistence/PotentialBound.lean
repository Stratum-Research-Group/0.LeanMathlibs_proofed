import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ExpansionDescent
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.MinpolyDegreeDecrease
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.InductiveReduction
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.TaylorShift
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.PotentialBound
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem potential_le_count {l : IntermediateField k Ω} {ζ : Ω} (hζ : w ζ = 1) (ψ : Polynomial Ω) :
    potential w l ζ ψ ≤ count ψ (fun τ => w (ζ - τ) < 1) := by
  classical
  unfold potential count
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun τ h => ?_)
  have := h 0 (zero_mem _)
  rwa [sub_zero, hζ] at this

theorem leadingPotential_le_count {l : IntermediateField k Ω} {ζ : Ω} (hζ : w ζ = 1) (ψ : Finset (Polynomial Ω)) :
    listPotential w l ζ ψ ≤ count (productOfFactors ψ) (fun τ => w (ζ - τ) < 1) :=
  potential_le_count hζ (productOfFactors ψ)

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.PotentialBound

namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.PotentialBound

theorem count_le_potential_bound {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} {p : ℕ} (_hw : ValuedFieldExtensions.trivialValuation k Ω w) : ExpansionRecursion k Ω w p := by
  classical
  intro l l' ζ ψ' d htr hV hT hRS hζ _hj hψ hCf hcnt hB h hSm K hK A hAff Ψ hΨ
  by_cases hc : ∀ c ∈ l', 1 ≤ w (ζ - c)
  · exact hB l' ζ ψ' htr ⟨hV, hT, hRS, Or.inr ⟨hζ, hc⟩⟩ hψ hCf
      ((Nat.mul_le_mul_left p (leadingPotential_le_count hζ ψ')).trans hcnt) h hSm K hK A hAff Ψ hΨ
  push Not at hc
  obtain ⟨c, hcl, hc1⟩ := hc
  have hwc : w c = 1 := by
    have e := Valuation.map_sub_eq_of_lt_left w (x := ζ) (y := ζ - c) (by rwa [hζ])
    rwa [sub_sub_cancel, hζ] at e
  have hc0 : c ≠ 0 := by rintro rfl; simp at hwc
  have hst : StandardForm w l' (ζ - c) := ⟨hV, PotentialDecrease.transcendental_sub hT hcl,
    by rwa [PotentialDecrease.sup_sub hcl], Or.inl hc1⟩
  have hψt : LeadingTermNeZero (taylorCoefficients c ψ') := AffineChartGluing.leadingTermNeZero_taylorCoefficients hψ
  have hpot : p * listPotential w l' (ζ - c) (taylorCoefficients c ψ') ≤ d := by
    show p * potential w l' (ζ - c) (productOfFactors (taylorCoefficients c ψ')) ≤ d
    rw [productOfFactors_taylorCoefficients, PotentialDecrease.potential_taylor hcl]
    exact (Nat.mul_le_mul_left p (leadingPotential_le_count hζ ψ')).trans hcnt
  have hO := hB l' (ζ - c) (taylorCoefficients c ψ') htr hst hψt (AffineChartGluing.coefficientFamily_taylorCoefficients hCf hcl) hpot
  have hev : ∀ P : Polynomial Ω, (taylor c P).eval (ζ - c) = P.eval ζ := fun P => by
    rw [taylor_eval, sub_add_cancel]
  have hSm' : HasSmallValuation w l' (ζ - c) (taylor c h) := ⟨fun i =>
    ⟨AffineChartGluing.coeffVal_taylor (fun j => (hSm.1 j).1) hcl i,
      ValuedFieldExtensions.HenselRoot.valuation_taylor_coeff_le_one h c (fun j => (hSm.1 j).2) hwc.le i⟩,
    by rw [hev]; exact hSm.2⟩
  obtain ⟨g, hg, b, hb, hgb⟩ := (hAff.2.2 c).1 hcl
  have hb0 : b ≠ 0 := by rintro rfl; rw [div_zero] at hgb; exact hc0 hgb
  let A' := A ⊔ Algebra.adjoin (valuationRing k w) ((({c} : Finset Ω)) : Set Ω)
  have hA'0 := hAff.sup_adjoin {c} (by simpa using hwc.le)
  have hl : l' ⊔ IntermediateField.adjoin k (({c} : Finset Ω) : Set Ω) = l' := by
    rw [Finset.coe_singleton]; exact sup_eq_left.2 ((adjoin_simple_le_iff).2 hcl)
  have hA' : IsAffine w l' A' := by rw [← hl]; exact hA'0
  let Ψ' := Ψ ∪ {b}
  have hbΨ : b ∈ Ψ' := Finset.mem_union_right _ (by simp)
  have hΨ' : ∀ a ∈ Ψ', a ∈ l' ∧ a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hΨ a ha
    · rw [Finset.mem_singleton.1 ha]; exact ⟨hAff.le hb, hb0⟩
  obtain ⟨C, hG, hF⟩ := hO _ hSm' K (by rw [PotentialDecrease.sup_sub hcl]; exact hK) A' hA' Ψ' hΨ'
  have hR' : A' ⊔ Algebra.adjoin (valuationRing k w) {ζ - c} ≤ C.R := hG.1.1
  have hAR : A ≤ C.R := fun x hx => hR' ((le_sup_left : A' ≤ _) ((le_sup_left : A ≤ A') hx))
  have hcR : c ∈ C.R := hR' ((le_sup_left : A' ≤ _) ((le_sup_right : _ ≤ A')
    (Algebra.subset_adjoin (by simp))))
  have hUR : ζ - c ∈ C.R := hR' ((le_sup_right : Algebra.adjoin (valuationRing k w) {ζ - c} ≤ _)
    (Algebra.subset_adjoin rfl))
  have hζR : ζ ∈ C.R := by
    have := add_mem hUR hcR; rwa [sub_add_cancel] at this
  have hBR : A ⊔ Algebra.adjoin (valuationRing k w) {ζ} ≤ C.R := sup_le hAR (Algebra.adjoin_le (by simpa using hζR))
  obtain ⟨D, hBD, hD⟩ := MonomialChart.exists_denominatorAlgebra C (A ⊔ Algebra.adjoin (valuationRing k w) {ζ})
  have hcD : c ∈ D := (hD c).2 ⟨b, (le_sup_left : A ≤ _) hb, (hG.2.1 b hbΨ).1, by
    rw [hgb, div_mul_cancel₀ g hb0]; exact (le_sup_left : A ≤ _) hg⟩
  have hζD : ζ ∈ D := hBD ((le_sup_right : Algebra.adjoin (valuationRing k w) {ζ} ≤ _) (Algebra.subset_adjoin rfl))
  have hA'D : A' ⊔ Algebra.adjoin (valuationRing k w) {ζ - c} ≤ D := by
    refine sup_le (sup_le (fun x hx => hBD ((le_sup_left : A ≤ _) hx)) (Algebra.adjoin_le ?_))
      (Algebra.adjoin_le ?_)
    · simpa using hcD
    · simpa using sub_mem hζD hcD
  refine ⟨C, ⟨MonomialChart.HasDenominatorsOver.of_hasDenominatorIn hG.1 hBR fun x hx => (hD x).1 (hA'D hx),
    fun a ha => hG.2.1 a (Finset.mem_union_left _ ha), ?_, fun h1 => absurd hζ h1.ne⟩, ?_⟩
  · intro P hP
    have := hG.2.2.1 (taylor c P) (by unfold taylorCoefficients; exact Finset.mem_image_of_mem _ hP)
    rwa [hev] at this
  · rw [← hev h]; exact hF

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
