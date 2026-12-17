import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.Flatten
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.FlattenSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem compExpand_isDeformation {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} (h1 : IsDeformation τ₁)
    (h2 : IsDeformation τ₂) : IsDeformation (compExpand τ₁ τ₂) := by
  intro f
  rw [← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ ⊕ σ') →₀ ℕ)).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ ⊕ σ') →₀ ℕ)).2 (τ₂ f))) = f
  rw [sumFinsuppEquivProdFinsupp_eq_sumExponentAddEquiv, map_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, h2, h1]

theorem compExpand_preservesCoeffs {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} {S : Set K}
    (h1 : PreservesCoeffs τ₁ S) (h2 : PreservesCoeffs τ₂ S) : PreservesCoeffs (compExpand τ₁ τ₂) S := by
  intro f hf d
  exact h1 _ (h2 f hf _) _

variable (k K) in
noncomputable def constantSeriesAlgHom (σ : Type) : K →ₐ[k] MvPowerSeries σ K := IsScalarTower.toAlgHom k K _

theorem constantSeriesAlgHom_apply (f : K) : constantSeriesAlgHom k K σ f = C f := by
  rw [constantSeriesAlgHom, IsScalarTower.toAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

theorem compExpand_mapsToUnitMultiple {R : Subalgebra k K} {m : K} (τ₁ : K →ₐ[k] MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K) (hkp : PreservesCoeffs τ₁ R) (h1 : MapsToUnitMultiple R τ₁ m) (h2 : MapsToUnitMultiple R τ₂ m) :
    MapsToUnitMultiple R (compExpand τ₁ τ₂) m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h2
  obtain ⟨u₁, hu₁, hu₁1, hp⟩ := h1
  refine ⟨flatten (C u₁) * flattenMapAlgHom τ₁ u, ?_, ?_, ?_⟩
  · rw [hasCoeffsIn_iff_mem_seriesSubring]
    refine Subring.mul_mem _ ((hasCoeffsIn_iff_mem_seriesSubring R _).1 ?_) ((hasCoeffsIn_iff_mem_seriesSubring R _).1 ?_)
    · classical
      intro d
      rw [coeff_flatten, coeff_C]
      split_ifs
      · exact hu₁ _
      · rw [map_zero]
        exact zero_mem R
    · intro d
      rw [coeff_flattenMapAlgHom]
      exact hkp _ (hu _) _
  · have hc2 : constantCoeff (flattenMapAlgHom τ₁ u) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_flattenMapAlgHom]
      simp [coeff_zero_eq_constantCoeff_apply, hu1]
    rw [map_mul, constantCoeff_flatten, constantCoeff_C, hu₁1, one_mul, hc2]
  · rw [compExpand_eq_flattenMapAlgHom, hτ, map_mul, flattenMapAlgHom_C, hp, map_mul, flatten_mul, flatten_C_C, mul_assoc]

theorem exists_algHom_eq_compExpand_isDeformation (τ₁ : K →ₐ[k] MvPowerSeries σ K) (h1 : IsDeformation τ₁) (τ₂ : K → MvPowerSeries σ' K)
    (τ : K →ₐ[k] MvPowerSeries σ' K) (hτ : ∀ f, τ f = τ₂ f) (h2 : IsDeformation τ₂) :
    ∃ τ' : K →ₐ[k] MvPowerSeries (σ ⊕ σ') K, (∀ f, τ' f = compExpand τ₁ τ₂ f) ∧ IsDeformation τ' := by
  have he : ∀ f, (flattenMapAlgHom τ₁).comp τ f = compExpand τ₁ τ₂ f := fun f => by
    rw [AlgHom.comp_apply, hτ, compExpand_eq_flattenMapAlgHom]
  exact ⟨(flattenMapAlgHom τ₁).comp τ, he, fun f => by rw [he]; exact compExpand_isDeformation h1 h2 f⟩

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_seriesAlgHom_eq_compExpand : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} (τ₁ : SeriesAlgHom k K σ) (τ₂ : SeriesAlgHom k K σ'),
    ∃ τ : SeriesAlgHom k K (σ ⊕ σ'), ∀ f, τ f = compExpand τ₁ τ₂ f := by
  intro K _ _ σ σ' τ₁ τ₂
  exact ⟨(flattenMapAlgHom τ₁).comp τ₂, fun f => (compExpand_eq_flattenMapAlgHom τ₁ τ₂ f).symm⟩

theorem compExpand_isDeformation_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K},
    IsDeformation τ₁ → IsDeformation τ₂ → IsDeformation (compExpand τ₁ τ₂) := by
  intro K _ _ σ σ' τ₁ τ₂ h1 h2
  exact compExpand_isDeformation h1 h2

theorem compExpand_preservesCoeffs_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} {S : Set K},
    PreservesCoeffs τ₁ S → PreservesCoeffs τ₂ S → PreservesCoeffs (compExpand τ₁ τ₂) S := by
  intro K _ _ σ σ' τ₁ τ₂ S h1 h2
  exact compExpand_preservesCoeffs h1 h2

theorem exists_seriesAlgHom_composeList_isDeformation : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)),
    ∃ τ : SeriesAlgHom k K (composeList l).σ, (∀ f, τ f = (composeList l).τ f) ∧ IsDeformation τ := by
  intro K _ _ l
  induction l with
  | nil =>
    exact ⟨constantSeriesAlgHom k K _, fun f => by rw [constantSeriesAlgHom_apply]; rfl, fun f => by rw [constantSeriesAlgHom_apply, constantCoeff_C]⟩
  | cons p l ih =>
    obtain ⟨τ, h1, h2⟩ := ih
    have hw : IsDeformation (composeList l).τ := fun f => by rw [← h1]; exact h2 f
    exact exists_algHom_eq_compExpand_isDeformation p.τ p.id0 (composeList l).τ τ h1 hw

theorem composeList_preservesCoeffs : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)) {S : Set K}, (0 : K) ∈ S → (∀ p ∈ l, PreservesCoeffs p.τ S) →
    PreservesCoeffs (composeList l).τ S := by
  intro K _ _ l S h0 hl
  induction l with
  | nil =>
    classical
    intro f hf d
    show coeff d (C f) ∈ S
    rw [coeff_C]
    split_ifs
    · exact hf
    · exact h0
  | cons p l ih =>
    exact compExpand_preservesCoeffs (hl p (by simp)) (ih (fun q hq => hl q (by simp [hq])))

theorem composeList_mapsToUnitMultiple : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)) {R : Subalgebra k K} {m : K}, (∀ p ∈ l, PreservesCoeffs p.τ R) →
    (∀ p ∈ l, MapsToUnitMultiple R p.τ m) → MapsToUnitMultiple R (composeList l).τ m := by
  intro K _ _ l R m hk hs
  induction l with
  | nil => exact ⟨1, (hasCoeffsIn_iff_mem_seriesSubring R 1).2 (Subring.one_mem _), map_one _, (mul_one _).symm⟩
  | cons p l ih =>
    exact compExpand_mapsToUnitMultiple p.τ (composeList l).τ (hk p (by simp)) (hs p (by simp))
      (ih (fun q hq => hk q (by simp [hq])) (fun q hq => hs q (by simp [hq])))

theorem hasCoeffsIn_span_mul_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {S : Set K} {F G : MvPowerSeries σ K},
    HasCoeffsIn R F → HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) G → HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) (F * G) := by
  intro K _ _ σ R S F G hF hG
  exact hasCoeffsIn_span_mul hF hG

theorem hasCoeffsIn_inv_of_isUnit_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {F : MvPowerSeries σ K},
    HasCoeffsIn R F → Desingularization.LogRegularModels.IsUnitIn R (constantCoeff F) → HasCoeffsIn R F⁻¹ ∧ F * F⁻¹ = 1 := by
  intro K _ _ σ R F hF hu
  exact hasCoeffsIn_inv_of_isUnit hF hu

theorem hasCoeffsIn_span_subst_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {S : Set K}
    {c : σ → MvPowerSeries σ' K} {F : MvPowerSeries σ K}, HasZeroConstantCoeffIn R c → HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) F →
    HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) (subst c F) := by
  intro K _ _ σ σ' _ R S c F hc hF
  exact hasCoeffsIn_span_subst hc hF

theorem constantCoeff_subst_and_coeff_single_subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] {c : σ → MvPowerSeries σ' K} (F : MvPowerSeries σ K) (j : σ'),
    (∀ i, constantCoeff (c i) = 0) → constantCoeff (subst c F) = constantCoeff F ∧
    coeff (Finsupp.single j 1) (subst c F) = ∑ i, coeff (Finsupp.single i 1) F * coeff (Finsupp.single j 1) (c i) := by
  intro K _ _ σ σ' _ c F j hc
  exact subst_constantCoeff_and_linearCoeff F j hc

end Desingularization.SemistableReduction.BallFamilies.FlattenSeries
