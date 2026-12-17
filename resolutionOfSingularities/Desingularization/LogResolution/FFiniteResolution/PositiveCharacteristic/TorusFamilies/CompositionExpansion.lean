import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FlattenPowerSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem isConstantCoeffSection_compExpansion {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} (h1 : IsConstantCoeffSection τ₁)
    (h2 : IsConstantCoeffSection τ₂) : IsConstantCoeffSection (compExpansion τ₁ τ₂) := by
  intro f
  rw [← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ ⊕ σ') →₀ ℕ)).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ ⊕ σ') →₀ ℕ)).2 (τ₂ f))) = f
  rw [sumFinsuppEquivProdFinsupp_eq_sumExponentEquiv, map_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, h2, h1]

theorem preserves_compExpansion {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} {S : Set K}
    (h1 : Preserves τ₁ S) (h2 : Preserves τ₂ S) : Preserves (compExpansion τ₁ τ₂) S := by
  intro f hf d
  exact h1 _ (h2 f hf _) _

variable (k K) in
noncomputable def constantAlgHom (σ : Type) : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K := IsScalarTower.toAlgHom (⊥ : Subfield k) K _

theorem apply_eq_C (f : K) : constantAlgHom k K σ f = C f := by
  rw [constantAlgHom, IsScalarTower.toAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

theorem isUnitMultiple_compExpansion {R : Subalgebra k K} {m : K} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K) (hkp : Preserves τ₁ R) (h1 : IsUnitMultiple R τ₁ m) (h2 : IsUnitMultiple R τ₂ m) :
    IsUnitMultiple R (compExpansion τ₁ τ₂) m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h2
  obtain ⟨u₁, hu₁, hu₁1, hp⟩ := h1
  refine ⟨flatten (C u₁) * mapCoeffsFlatten τ₁ u, ?_, ?_, ?_⟩
  · rw [hasCoeffsIn_iff_mem_coeffSeries]
    refine Subring.mul_mem _ ((hasCoeffsIn_iff_mem_coeffSeries R _).1 ?_) ((hasCoeffsIn_iff_mem_coeffSeries R _).1 ?_)
    · classical
      intro d
      rw [coeff_flatten, coeff_C]
      split_ifs
      · exact hu₁ _
      · rw [map_zero]
        exact zero_mem R
    · intro d
      rw [coeff_mapCoeffsFlatten]
      exact hkp _ (hu _) _
  · have hc2 : constantCoeff (mapCoeffsFlatten τ₁ u) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mapCoeffsFlatten]
      simp [coeff_zero_eq_constantCoeff_apply, hu1]
    rw [map_mul, constantCoeff_flatten, constantCoeff_C, hu₁1, one_mul, hc2]
  · rw [compExpansion_eq_mapCoeffsFlatten, hτ, map_mul, mapCoeffsFlatten_C, hp, map_mul, flatten_mul, flatten_C_C, mul_assoc]

theorem exists_algHom_compExpansion_isConstantCoeffSection (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h1 : IsConstantCoeffSection τ₁) (τ₂ : K → MvPowerSeries σ' K)
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ' K) (hτ : ∀ f, τ f = τ₂ f) (h2 : IsConstantCoeffSection τ₂) :
    ∃ τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ σ') K, (∀ f, τ' f = compExpansion τ₁ τ₂ f) ∧ IsConstantCoeffSection τ' := by
  have he : ∀ f, (mapCoeffsFlatten τ₁).comp τ f = compExpansion τ₁ τ₂ f := fun f => by
    rw [AlgHom.comp_apply, hτ, compExpansion_eq_mapCoeffsFlatten]
  exact ⟨(mapCoeffsFlatten τ₁).comp τ, he, fun f => by rw [he]; exact isConstantCoeffSection_compExpansion h1 h2 f⟩

end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_algHom_compExpansion : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K σ'),
    ∃ τ : PowerSeriesHom k K (σ ⊕ σ'), ∀ f, τ f = compExpansion τ₁ τ₂ f := by
  intro K _ _ σ σ' τ₁ τ₂
  exact ⟨(mapCoeffsFlatten τ₁).comp τ₂, fun f => (compExpansion_eq_mapCoeffsFlatten τ₁ τ₂ f).symm⟩

theorem isConstantCoeffSection_compExpansion_of_isConstantCoeffSection : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K},
    IsConstantCoeffSection τ₁ → IsConstantCoeffSection τ₂ → IsConstantCoeffSection (compExpansion τ₁ τ₂) := by
  intro K _ _ σ σ' τ₁ τ₂ h1 h2
  exact isConstantCoeffSection_compExpansion h1 h2

theorem preserves_compExpansion_of_preserves : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} {S : Set K},
    Preserves τ₁ S → Preserves τ₂ S → Preserves (compExpansion τ₁ τ₂) S := by
  intro K _ _ σ σ' τ₁ τ₂ S h1 h2
  exact preserves_compExpansion h1 h2

theorem exists_algHom_wordExpansion : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)),
    ∃ τ : PowerSeriesHom k K (wordExpansion l).σ, (∀ f, τ f = (wordExpansion l).τ f) ∧ IsConstantCoeffSection τ := by
  intro K _ _ l
  induction l with
  | nil =>
    exact ⟨constantAlgHom k K _, fun f => by rw [apply_eq_C]; rfl, fun f => by rw [apply_eq_C, constantCoeff_C]⟩
  | cons p l ih =>
    obtain ⟨τ, h1, h2⟩ := ih
    have hw : IsConstantCoeffSection (wordExpansion l).τ := fun f => by rw [← h1]; exact h2 f
    exact exists_algHom_compExpansion_isConstantCoeffSection p.τ p.id0 (wordExpansion l).τ τ h1 hw

theorem preserves_wordExpansion_of_zero_mem : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)) {S : Set K}, (0 : K) ∈ S → (∀ p ∈ l, Preserves p.τ S) →
    Preserves (wordExpansion l).τ S := by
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
    exact preserves_compExpansion (hl p (by simp)) (ih (fun q hq => hl q (by simp [hq])))

theorem isUnitMultiple_wordExpansion : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)) {R : Subalgebra k K} {m : K}, (∀ p ∈ l, Preserves p.τ R) →
    (∀ p ∈ l, IsUnitMultiple R p.τ m) → IsUnitMultiple R (wordExpansion l).τ m := by
  intro K _ _ l R m hk hs
  induction l with
  | nil => exact ⟨1, (hasCoeffsIn_iff_mem_coeffSeries R 1).2 (Subring.one_mem _), map_one _, (mul_one _).symm⟩
  | cons p l ih =>
    exact isUnitMultiple_compExpansion p.τ (wordExpansion l).τ (hk p (by simp)) (hs p (by simp))
      (ih (fun q hq => hk q (by simp [hq])) (fun q hq => hs q (by simp [hq])))

theorem hasCoeffsIn_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {S : Set K} {F G : MvPowerSeries σ K},
    HasCoeffsIn R F → HasCoeffsIn (spanIn R S) G → HasCoeffsIn (spanIn R S) (F * G) := by
  intro K _ _ σ R S F G hF hG
  exact hasCoeffsIn_spanIn_mul hF hG

theorem hasCoeffsIn_inv_of_isUnit_constantCoeff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {F : MvPowerSeries σ K},
    HasCoeffsIn R F → IsUnitIn R (constantCoeff F) → HasCoeffsIn R F⁻¹ ∧ F * F⁻¹ = 1 := by
  intro K _ _ σ R F hF hu
  exact hasCoeffsIn_inv_of_isUnitIn_constantCoeff hF hu

theorem hasCoeffsIn_subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {S : Set K}
    {c : σ → MvPowerSeries σ' K} {F : MvPowerSeries σ K}, HasZeroConstantCoeffIn R c → HasCoeffsIn (spanIn R S) F →
    HasCoeffsIn (spanIn R S) (subst c F) := by
  intro K _ _ σ σ' _ R S c F hc hF
  exact hasCoeffsIn_spanIn_subst hc hF

theorem subst_constantCoeff_and_coeff_single_one : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] {c : σ → MvPowerSeries σ' K} (F : MvPowerSeries σ K) (j : σ'),
    (∀ i, constantCoeff (c i) = 0) → constantCoeff (subst c F) = constantCoeff F ∧
    coeff (Finsupp.single j 1) (subst c F) = ∑ i, coeff (Finsupp.single i 1) F * coeff (Finsupp.single j 1) (c i) := by
  intro K _ _ σ σ' _ c F j hc
  exact constantCoeff_and_linearCoeff_subst F j hc

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries
