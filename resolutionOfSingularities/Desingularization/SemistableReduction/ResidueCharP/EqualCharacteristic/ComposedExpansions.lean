import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.ExpansionComposition
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_powerSeriesHom_composeExpansions : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} (τ₁ : PowerSeriesHom vk K σ) (τ₂ : PowerSeriesHom vk K σ'),
    ∃ τ : PowerSeriesHom vk K (σ ⊕ σ'), ∀ f, τ f = composeExpansions τ₁ τ₂ f := by
  intro K _ _ σ σ' τ₁ τ₂
  exact ⟨(flattenMapCoeffsAlgHom τ₁).comp τ₂, fun f => (composeExpansions_eq_flattenMapCoeffsAlgHom τ₁ τ₂ f).symm⟩

theorem isDeformationMap_composeExpansions : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K},
    IsDeformationMap τ₁ → IsDeformationMap τ₂ → IsDeformationMap (composeExpansions τ₁ τ₂) := by
  intro K _ _ σ σ' τ₁ τ₂ h1 h2
  exact isDeformationMap_composeExpansions_of_isDeformationMap h1 h2

theorem mapsCoeffsInto_composeExpansions : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} {S : Set K},
    MapsCoeffsInto τ₁ S → MapsCoeffsInto τ₂ S → MapsCoeffsInto (composeExpansions τ₁ τ₂) S := by
  intro K _ _ σ σ' τ₁ τ₂ S h1 h2
  exact mapsCoeffsInto_composeExpansions_of_mapsCoeffsInto h1 h2

theorem exists_isDeformationMap_expansionOfList : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation vk K)),
    ∃ τ : PowerSeriesHom vk K (expansionOfList l).σ, (∀ f, τ f = (expansionOfList l).τ f) ∧ IsDeformationMap τ := by
  intro K _ _ l
  induction l with
  | nil =>
    exact ⟨constantAlgHom k K _, fun f => by rw [constantAlgHom_apply]; rfl, fun f => by rw [constantAlgHom_apply, constantCoeff_C]⟩
  | cons p l ih =>
    obtain ⟨τ, h1, h2⟩ := ih
    have hw : IsDeformationMap (expansionOfList l).τ := fun f => by rw [← h1]; exact h2 f
    exact exists_algHom_composeExpansions_isDeformationMap p.τ p.id0 (expansionOfList l).τ τ h1 hw

theorem mapsCoeffsInto_expansionOfList : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation vk K)) {S : Set K}, (0 : K) ∈ S → (∀ p ∈ l, MapsCoeffsInto p.τ S) →
    MapsCoeffsInto (expansionOfList l).τ S := by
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
    exact mapsCoeffsInto_composeExpansions_of_mapsCoeffsInto (hl p (by simp)) (ih (fun q hq => hl q (by simp [hq])))

theorem scalesByUnit_expansionOfList : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation vk K)) {R : Subalgebra vk.integer K} {m : K}, (∀ p ∈ l, MapsCoeffsInto p.τ R) →
    (∀ p ∈ l, ScalesByUnit R p.τ m) → ScalesByUnit R (expansionOfList l).τ m := by
  intro K _ _ l R m hk hs
  induction l with
  | nil => exact ⟨1, (hasCoeffsIn_iff_mem_range_map R 1).2 (Subring.one_mem _), map_one _, (mul_one _).symm⟩
  | cons p l ih =>
    exact composeExpansions_multipliesByUnit p.τ (expansionOfList l).τ (hk p (by simp)) (hs p (by simp))
      (ih (fun q hq => hk q (by simp [hq])) (fun q hq => hs q (by simp [hq])))

theorem hasCoeffsIn_span_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {S : Set K} {F G : MvPowerSeries σ K},
    HasCoeffsIn R F → HasCoeffsIn (span R S) G → HasCoeffsIn (span R S) (F * G) := by
  intro K _ _ σ R S F G hF hG
  exact hasCoeffsIn_span_mul_of_hasCoeffsIn hF hG

theorem hasCoeffsIn_inv_and_mul_inv_of_isUnitIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K},
    HasCoeffsIn R F → IsUnitIn R (constantCoeff F) → HasCoeffsIn R F⁻¹ ∧ F * F⁻¹ = 1 := by
  intro K _ _ σ R F hF hu
  exact hasCoeffsIn_inv_and_mul_inv_eq_one hF hu

theorem hasCoeffsIn_span_subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} {S : Set K}
    {c : σ → MvPowerSeries σ' K} {F : MvPowerSeries σ K}, HasCoeffsInWithoutConstant R c → HasCoeffsIn (span R S) F →
    HasCoeffsIn (span R S) (subst c F) := by
  intro K _ _ σ σ' _ R S c F hc hF
  exact hasCoeffsIn_span_subst_of_hasCoeffsInWithoutConstant hc hF

theorem constantCoeff_subst_and_coeff_single_subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] {c : σ → MvPowerSeries σ' K} (F : MvPowerSeries σ K) (j : σ'),
    (∀ i, constantCoeff (c i) = 0) → constantCoeff (subst c F) = constantCoeff F ∧
    coeff (Finsupp.single j 1) (subst c F) = ∑ i, coeff (Finsupp.single i 1) F * coeff (Finsupp.single j 1) (c i) := by
  intro K _ _ σ σ' _ c F j hc
  exact constantCoeff_and_linearCoeff_subst_of_constantCoeff_eq_zero F j hc

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.ExpansionComposition
