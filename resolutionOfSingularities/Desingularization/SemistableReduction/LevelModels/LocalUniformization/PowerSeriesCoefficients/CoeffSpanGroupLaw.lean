import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoeffSpanComposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

theorem hasCoeffsIn_X {R : Subalgebra vk.integer K} (i : σ) : HasCoeffsIn (R : Set K) (X i : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_C {R : Subalgebra vk.integer K} {a : K} (ha : a ∈ R) : HasCoeffsIn (R : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact R.zero_mem

theorem hasCoeffsIn_add {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact R.add_mem (hF d) (hG d)

theorem hasCoeffsIn_zero {R : Subalgebra vk.integer K} : HasCoeffsIn (R : Set K) (0 : MvPowerSeries σ K) := by
  intro d
  rw [map_zero]
  exact R.zero_mem

theorem coeffSet_composeExpansions_subset_sumComm (τ₂ : K → MvPowerSeries σ' K) (τ₁ : K → MvPowerSeries σ K) (I : Set K) :
    coeffSet (composeExpansions τ₂ τ₁) I ⊆
      coeffSet (fun f => ((fun d => composeExpansions τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)) :
        MvPowerSeries (σ ⊕ σ') K)) I := by
  rintro _ ⟨f, hf, d, rfl⟩
  refine ⟨f, hf, Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d, ?_⟩
  have e : Finsupp.equivMapDomain (Equiv.sumComm σ σ') (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d) = d := by
    ext i
    cases i <;> simp [Finsupp.equivMapDomain_apply]
  show _ = composeExpansions τ₂ τ₁ f _
  rw [e]
  rfl

theorem coeffSpan_comm_of_commutesUpToSubstitution [Finite σ] [Finite σ'] {R : Subalgebra vk.integer K} (τ₁ : PowerSeriesHom vk K σ)
    (τ₂ : PowerSeriesHom vk K σ') {I : Set K} (h₁ : MapsCoeffsInto τ₁ (R : Set K)) (h₂ : MapsCoeffsInto τ₂ (R : Set K))
    (hc : CommutesUpToSubstitution R τ₁ τ₂) : coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  rw [← coeffSpan_composeExpansions_eq τ₂ τ₁ h₂, ← coeffSpan_composeExpansions_eq τ₁ τ₂ h₁]
  refine subset_trans (fun x hx => Submodule.span_mono (coeffSet_composeExpansions_subset_sumComm τ₂ τ₁ I) hx) ?_
  refine coeffSpan_subst_subset (c := Sum.elim (fun i => X (Sum.inl i)) g) ?_ (fun f => hg3 f)
  intro i
  cases i with
  | inl i => exact ⟨hasCoeffsIn_X _, constantCoeff_X _⟩
  | inr i =>
    refine ⟨(hg1 i).1, ?_⟩
    show constantCoeff (g i) = 0
    rw [← coeff_zero_eq_constantCoeff_apply]
    apply hg2 i 0
    ext j
    rfl

theorem coeffSpan_coeffSpan_subset_of_hasGroupLaw {R : Subalgebra vk.integer K} (p : LocalPresentation vk K) {I : Set K} (hk : MapsCoeffsInto p.τ (R : Set K))
    (hT : p.T ∈ R) (hg : p.HasGroupLaw) : coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I := by
  rw [← coeffSpan_composeExpansions_eq p.τ p.τ hk]
  refine coeffSpan_subst_subset ?_ hg
  intro i
  refine ⟨hasCoeffsIn_add (hasCoeffsIn_add (hasCoeffsIn_X _) (hasCoeffsIn_X _)) ?_, ?_⟩
  · split_ifs
    · exact hasCoeffsIn_mul (hasCoeffsIn_mul (hasCoeffsIn_C hT) (hasCoeffsIn_X _)) (hasCoeffsIn_X _)
    · exact hasCoeffsIn_zero
  · beta_reduce
    split_ifs <;> simp

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
