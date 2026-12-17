import Desingularization.SemistableReduction.SeriesFamilies.CoeffSet
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem hasCoeffsIn_X {R : Subalgebra k K} (i : σ) : HasCoeffsIn (R : Set K) (X i : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_C {R : Subalgebra k K} {a : K} (ha : a ∈ R) : HasCoeffsIn (R : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact R.zero_mem

theorem hasCoeffsIn_add {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact R.add_mem (hF d) (hG d)

theorem hasCoeffsIn_zero {R : Subalgebra k K} : HasCoeffsIn (R : Set K) (0 : MvPowerSeries σ K) := by
  intro d
  rw [map_zero]
  exact R.zero_mem

theorem coeffSet_compExpand_subset_sumComm (τ₂ : K → MvPowerSeries σ' K) (τ₁ : K → MvPowerSeries σ K) (I : Set K) :
    coeffSet (compExpand τ₂ τ₁) I ⊆
      coeffSet (fun f => ((fun d => compExpand τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)) :
        MvPowerSeries (σ ⊕ σ') K)) I := by
  rintro _ ⟨f, hf, d, rfl⟩
  refine ⟨f, hf, Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d, ?_⟩
  have e : Finsupp.equivMapDomain (Equiv.sumComm σ σ')
      (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d) = d := by
    ext i
    cases i <;> simp [Finsupp.equivMapDomain_apply]
  show _ = compExpand τ₂ τ₁ f _
  rw [e]
  rfl

theorem coeffSpan_comm_subset [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : SeriesAlgHom k K σ)
    (τ₂ : SeriesAlgHom k K σ') {I : Set K} (h₁ : PreservesCoeffs τ₁ (R : Set K)) (h₂ : PreservesCoeffs τ₂ (R : Set K))
    (hc : SeriesCommute R τ₁ τ₂) : coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  rw [← coeffSpan_compExpand τ₂ τ₁ h₂, ← coeffSpan_compExpand τ₁ τ₂ h₁]
  refine subset_trans (fun x hx => Submodule.span_mono (coeffSet_compExpand_subset_sumComm τ₂ τ₁ I) hx) ?_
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

theorem coeffSpan_coeffSpan_subset_of_isGroupLaw {R : Subalgebra k K} (p : LocalPresentation k K) {I : Set K} (hk : PreservesCoeffs p.τ (R : Set K))
    (hT : p.T ∈ R) (hg : p.IsGroupLaw) : coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I := by
  rw [← coeffSpan_compExpand p.τ p.τ hk]
  refine coeffSpan_subst_subset ?_ hg
  intro i
  refine ⟨hasCoeffsIn_add (hasCoeffsIn_add (hasCoeffsIn_X _) (hasCoeffsIn_X _)) ?_, ?_⟩
  · split_ifs
    · exact hasCoeffsIn_mul (hasCoeffsIn_mul (hasCoeffsIn_C hT) (hasCoeffsIn_X _)) (hasCoeffsIn_X _)
    · exact hasCoeffsIn_zero
  · beta_reduce
    split_ifs <;> simp

end Desingularization.SemistableReduction.BallFamilies.CoeffSpan
