import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.TorusActions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes.CharacterGradings Desingularization.FunctorialResolution.VectorExtensionGroup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ)

def HasWeightCoeffs {R : Type*} [CommRing R] (e : R →+* S.AmbientFunctionField) (F : AddMonoidAlgebra R (CharacterLattice S.jetData.rank)) : Prop :=
  ∀ l, IsWeightVector (S.coaction hρ) l (e (F.coeff l))

variable {S hρ}

private theorem torus_X_ne_zero {r : ℕ} {K' : Type u} [Field K'] (i : Fin (r + 2)) :
    (algebraMap (MvPolynomial (Fin (r + 2)) K') (FractionRing (MvPolynomial (Fin (r + 2)) K')))
      (MvPolynomial.X i) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)

private theorem weightVector_zero {r L : ℕ} {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K']
    {α : K' →ₐ[k'] VectorExtensionGroup.FunctionField r L K'} {l : Fin (r + 2) → ℤ} :
    IsWeightVector α l 0 := by
  unfold IsWeightVector
  exact ⟨0, 1, by simp, by simp, by simp⟩

private theorem weightVector_one {r L : ℕ} {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K']
    {α : K' →ₐ[k'] VectorExtensionGroup.FunctionField r L K'} :
    IsWeightVector α 0 1 := by
  unfold IsWeightVector
  exact ⟨1, 1, by simp, by simp, by simp⟩

private theorem weightVector_add {r L : ℕ} {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K']
    {α : K' →ₐ[k'] VectorExtensionGroup.FunctionField r L K'} {l : Fin (r + 2) → ℤ} {f g : K'}
    (hf : IsWeightVector α l f) (hg : IsWeightVector α l g) : IsWeightVector α l (f + g) := by
  unfold IsWeightVector at *
  obtain ⟨P, Q, hQ, h1, h2⟩ := hf
  obtain ⟨P', Q', hQ', h1', h2'⟩ := hg
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hQ hQ'
  · simp only [map_add, map_mul]
    linear_combination (algebraMap _ (VectorExtensionGroup.FunctionField r L K') Q') * h1 +
      (algebraMap _ (VectorExtensionGroup.FunctionField r L K') Q) * h1'
  · simp only [map_add, map_mul]
    rw [h2, h2']
    ring

private theorem weightVector_mul {r L : ℕ} {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K']
    {α : K' →ₐ[k'] VectorExtensionGroup.FunctionField r L K'} {l l' : Fin (r + 2) → ℤ} {f g : K'}
    (hf : IsWeightVector α l f) (hg : IsWeightVector α l' g) : IsWeightVector α (l + l') (f * g) := by
  unfold IsWeightVector at *
  obtain ⟨P, Q, hQ, h1, h2⟩ := hf
  obtain ⟨P', Q', hQ', h1', h2'⟩ := hg
  refine ⟨P * P', Q * Q', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hQ hQ'
  · simp only [map_mul]
    linear_combination (α g * algebraMap _ (VectorExtensionGroup.FunctionField r L K') Q') * h1 +
      (algebraMap _ (VectorExtensionGroup.FunctionField r L K') P) * h1'
  · have hm : (∏ i, (algebraMap (MvPolynomial (Fin (r + 2)) K') (FractionRing (MvPolynomial (Fin (r + 2)) K')))
          (MvPolynomial.X i) ^ (l + l') i) =
        (∏ i, (algebraMap (MvPolynomial (Fin (r + 2)) K') (FractionRing (MvPolynomial (Fin (r + 2)) K')))
          (MvPolynomial.X i) ^ l i) *
        ∏ i, (algebraMap (MvPolynomial (Fin (r + 2)) K') (FractionRing (MvPolynomial (Fin (r + 2)) K')))
          (MvPolynomial.X i) ^ l' i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (torus_X_ne_zero i)]
    simp only [map_mul]
    rw [h2, h2', hm]
    ring

private theorem weightVector_inv {r L : ℕ} {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K']
    {α : K' →ₐ[k'] VectorExtensionGroup.FunctionField r L K'} {l : Fin (r + 2) → ℤ} {f : K'}
    (hf : IsWeightVector α l f) (hf0 : f ≠ 0) : IsWeightVector α (-l) f⁻¹ := by
  unfold IsWeightVector at *
  obtain ⟨P, Q, hQ, h1, h2⟩ := hf
  have hmono : (∏ i, (algebraMap (MvPolynomial (Fin (r + 2)) K') (FractionRing (MvPolynomial (Fin (r + 2)) K')))
      (MvPolynomial.X i) ^ l i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (torus_X_ne_zero i)
  have hneg : (∏ i, (algebraMap (MvPolynomial (Fin (r + 2)) K') (FractionRing (MvPolynomial (Fin (r + 2)) K')))
      (MvPolynomial.X i) ^ (-l) i) =
      (∏ i, (algebraMap (MvPolynomial (Fin (r + 2)) K') (FractionRing (MvPolynomial (Fin (r + 2)) K')))
      (MvPolynomial.X i) ^ l i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]
  have hfK : algebraMap K' (FractionRing (MvPolynomial (Fin (r + 2)) K')) f ≠ 0 :=
    (map_ne_zero _).2 hf0
  have hα : α f ≠ 0 := (map_ne_zero α).2 hf0
  refine ⟨Q, P, ?_, ?_, ?_⟩
  · rw [h2]; exact mul_ne_zero (mul_ne_zero hfK hmono) hQ
  · rw [map_inv₀, ← h1, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  · rw [h2, hneg, map_inv₀]
    field_simp

private theorem weightVector_algebraMap {r L : ℕ} {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K']
    {α : K' →ₐ[k'] VectorExtensionGroup.FunctionField r L K'} (c : k') :
    IsWeightVector α 0 (algebraMap k' K' c) := by
  unfold IsWeightVector
  have hC : restrictToTorus r L K' (MvPolynomial.C (algebraMap k' K' c)) =
      algebraMap K' (FractionRing (MvPolynomial (Fin (r + 2)) K')) (algebraMap k' K' c) := by
    unfold restrictToTorus
    simp
  refine ⟨MvPolynomial.C (algebraMap k' K' c), 1, by simp, ?_, ?_⟩
  · rw [AlgHom.commutes, map_one, mul_one,
      IsScalarTower.algebraMap_apply k' K' (VectorExtensionGroup.FunctionField r L K'),
      IsScalarTower.algebraMap_apply K' (MvPolynomial (Coordinate r L) K') (VectorExtensionGroup.FunctionField r L K'),
      MvPolynomial.algebraMap_eq]
  · rw [hC]
    simp

theorem isWeight_sum {ι : Type*} (s : Finset ι) {l : CharacterLattice S.jetData.rank} (f : ι → S.AmbientFunctionField)
    (hf : ∀ i ∈ s, IsWeightVector (S.coaction hρ) l (f i)) : IsWeightVector (S.coaction hρ) l (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact weightVector_zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact weightVector_add (hf i (Finset.mem_insert_self i t))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem isWeight_pow {l : CharacterLattice S.jetData.rank} {f : S.AmbientFunctionField} (hf : IsWeightVector (S.coaction hρ) l f) (n : ℕ) :
    IsWeightVector (S.coaction hρ) (n • l) (f ^ n) := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero]; exact weightVector_one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact weightVector_mul ih hf

theorem hasWeightCoeffs_add {R : Type*} [CommRing R] {e : R →+* S.AmbientFunctionField} {F G : AddMonoidAlgebra R (CharacterLattice S.jetData.rank)}
    (hF : HasWeightCoeffs S hρ e F) (hG : HasWeightCoeffs S hρ e G) : HasWeightCoeffs S hρ e (F + G) := by
  intro l
  rw [coeff_add, Finsupp.add_apply, map_add]
  exact weightVector_add (hF l) (hG l)

theorem hasWeightCoeffs_mul {R : Type*} [CommRing R] {e : R →+* S.AmbientFunctionField} {F G : AddMonoidAlgebra R (CharacterLattice S.jetData.rank)}
    (hF : HasWeightCoeffs S hρ e F) (hG : HasWeightCoeffs S hρ e G) : HasWeightCoeffs S hρ e (F * G) := by
  classical
  intro l
  rw [coeff_mul]
  simp only [Finsupp.sum, map_sum]
  refine isWeight_sum _ _ fun a _ => isWeight_sum _ _ fun b _ => ?_
  split_ifs with hab
  · rw [map_mul, ← hab]; exact weightVector_mul (hF a) (hG b)
  · rw [map_zero]; exact weightVector_zero

theorem hasWeightCoeffs_single {R : Type*} [CommRing R] {e : R →+* S.AmbientFunctionField} (w : CharacterLattice S.jetData.rank) (x : R)
    (hx : IsWeightVector (S.coaction hρ) w (e x)) : HasWeightCoeffs S hρ e (single w x) := by
  classical
  intro l
  rw [coeff_single]
  by_cases hl : w = l
  · subst hl; rw [Finsupp.single_eq_same]; exact hx
  · rw [Finsupp.single_apply, if_neg hl, map_zero]; exact weightVector_zero

theorem hasWeightCoeffs_map {R R' : Type*} [CommRing R] [CommRing R'] {e : R →+* S.AmbientFunctionField} {e' : R' →+* S.AmbientFunctionField} (g : R →+* R')
    (hg : e'.comp g = e) {F : AddMonoidAlgebra R (CharacterLattice S.jetData.rank)} (hF : HasWeightCoeffs S hρ e F) :
    HasWeightCoeffs S hρ e' (mapRingHom _ g F) := by
  intro l
  rw [coeff_mapRingHom, ← RingHom.comp_apply, hg]
  exact hF l

theorem isWeight_embed_X_inl (i : Fin S.L) :
    IsWeightVector (S.coaction hρ) (coordWeight S hρ i) (S.polynomialEmbed (MvPolynomial.X (Sum.inl i))) := by
  have hl : representationEval S.ρ (genericTorusMatrix (k := k) (r := S.jetData.rank) (L1 := S.L))
      genericTorusUnit genericTorusSecondUnit i i =
      ∏ a, torusCoordinate k S.L S.jetData.rank a ^ coordWeight S hρ i a := by
    have h1 := rep_torus_eq_diagonal S hρ (torusUnits (k := k) (L1 := S.L) (r := S.jetData.rank))
    rw [diagonalUnits_torusUnits] at h1
    have e0 : torusUnits (k := k) (L1 := S.L) (r := S.jetData.rank) (Fin.natAdd S.jetData.rank 0) =
        genericTorusUnit := rfl
    have e1 : torusUnits (k := k) (L1 := S.L) (r := S.jetData.rank) (Fin.natAdd S.jetData.rank 1) =
        genericTorusSecondUnit := rfl
    rw [e0, e1] at h1
    rw [h1, Matrix.diagonal_apply_eq, diagonal_entry_eq_prod_pow_coordWeight S hρ, Units.coe_prod]
    simp [torusUnits]
  have e : S.polynomialEmbed (MvPolynomial.X (Sum.inl i)) =
      extendedCoord k (Sum.inl i : ExtendedVariables S.L S.jetData.rank) := by
    simp [JetSetup.polynomialEmbed, extendedCoord]
  rw [e]
  exact isWeight_constant_coordinate S.ρ hρ S.M i _ hl

private theorem isWeight_embed_parameter :
    IsWeightVector (S.coaction hρ) (weightT S.jetData.rank) (S.polynomialEmbed S.parameterVariable) := by
  have e : S.polynomialEmbed S.parameterVariable =
      extendedCoord k (tVar : ExtendedVariables S.L S.jetData.rank) := by
    simp [JetSetup.polynomialEmbed, extendedCoord, tVar]
  rw [e]
  exact isWeight_parameter S.ρ hρ S.M

private theorem hasWeightCoeffs_pow {R : Type*} [CommRing R] {e : R →+* S.AmbientFunctionField}
    {F : AddMonoidAlgebra R (CharacterLattice S.jetData.rank)} (hF : HasWeightCoeffs S hρ e F) (n : ℕ) :
    HasWeightCoeffs S hρ e (F ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def]
    exact hasWeightCoeffs_single 0 1 (by rw [map_one]; exact weightVector_one)
  | succ n ih => rw [pow_succ]; exact hasWeightCoeffs_mul ih hF

private theorem polynomialEmbed_rename_inl (p : MvPolynomial (Fin S.L) k) :
    S.polynomialEmbed (MvPolynomial.rename Sum.inl p) = S.baseEmbedding p := by
  simp [JetSetup.polynomialEmbed, JetSetup.baseEmbedding, MvPolynomial.rename_rename]

private theorem awayToField_algebraMap {p : MvPolynomial (Fin S.L) k} (hp : S.baseEmbedding p ≠ 0)
    (x : S.ParameterPolynomialRing) :
    Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hp
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing p) x) = S.polynomialEmbed x := by
  simp [Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField]

private theorem parameterAwayToField_algebraMap {p : MvPolynomial (Fin S.L) k} (hp : S.baseEmbedding p ≠ 0)
    (y : S.LocalizedParameterRing p) :
    Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField hp
      (algebraMap (S.LocalizedParameterRing p) (LocalizationAtT S p) y) =
      Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hp y := by
  simp [Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField]

theorem hasWeightCoeffs_coactionPoly (p : S.ParameterPolynomialRing) : HasWeightCoeffs S hρ S.polynomialEmbed.toRingHom (coactionPoly S hρ p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : coactionPoly S hρ (MvPolynomial.C a) = single 0 (MvPolynomial.C a) := by
      simp [coactionPoly]
    rw [e]
    apply hasWeightCoeffs_single
    have e2 : S.polynomialEmbed.toRingHom (MvPolynomial.C a) = algebraMap k S.AmbientFunctionField a := by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [e2]
    exact weightVector_algebraMap a
  | add p q hp hq => rw [map_add]; exact hasWeightCoeffs_add hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine hasWeightCoeffs_mul hp ?_
    rcases v with i | u
    · rw [coactionPoly_X_inl]
      exact hasWeightCoeffs_single _ _ (isWeight_embed_X_inl i)
    · cases u
      have e : (MvPolynomial.X (Sum.inr ()) : S.ParameterPolynomialRing) = S.parameterVariable := rfl
      rw [e, coactionPoly_T]
      exact hasWeightCoeffs_single _ _ isWeight_embed_parameter

theorem exists_eq_mul_invSelf_pow {R S' : Type*} [CommRing R] [CommRing S'] [Algebra R S'] (x : R) [IsLocalization.Away x S']
    (z : S') : ∃ (n : ℕ) (a : R), z = algebraMap R S' a * IsLocalization.Away.invSelf x ^ n := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers x) z
  refine ⟨n, a, ?_⟩
  simp only at hz
  rw [← hz, mul_assoc, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

variable (h : MvPolynomial (Fin S.L) k) {wh : CharacterLattice S.jetData.rank}
  (hwh : coactionPoly S hρ (MvPolynomial.rename Sum.inl h) = single wh (MvPolynomial.rename Sum.inl h))
  (hh : S.baseEmbedding h ≠ 0)

include hwh in
theorem isWeight_embed_center : IsWeightVector (S.coaction hρ) wh (S.baseEmbedding h) := by
  have H := hasWeightCoeffs_coactionPoly (S := S) (hρ := hρ) (MvPolynomial.rename Sum.inl h) wh
  rw [hwh, coeff_single, Finsupp.single_eq_same] at H
  have e : S.polynomialEmbed.toRingHom (MvPolynomial.rename Sum.inl h) = S.baseEmbedding h :=
    polynomialEmbed_rename_inl h
  rw [e] at H
  exact H

theorem coactionAway_invSelf : coactionAway S hρ h hwh (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) =
    single (-wh) (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) := by
  have hu : coactionAway S hρ h hwh (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)
      (MvPolynomial.rename Sum.inl h)) =
      single wh (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h)) := by
    rw [coactionAway_algebraMap, hwh, mapRingHom_single]
  have h1 : coactionAway S hρ h hwh (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) *
      single wh (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h)) = 1 := by
    rw [← hu, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h2 : single wh (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h)) *
      single (-wh) (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) = 1 := by
    rw [single_mul_single, add_neg_cancel, IsLocalization.Away.mul_invSelf, AddMonoidAlgebra.one_def]
  exact left_inv_eq_right_inv h1 h2

theorem embedAway_invSelf : Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) =
    (S.baseEmbedding h)⁻¹ := by
  have hu : Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h)) =
      S.baseEmbedding h := by
    rw [awayToField_algebraMap, polynomialEmbed_rename_inl]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hu, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

theorem hasWeightCoeffs_coactionAway (z : S.LocalizedParameterRing h) : HasWeightCoeffs S hρ (Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh) (coactionAway S hρ h hwh z) := by
  obtain ⟨n, a, rfl⟩ := exists_eq_mul_invSelf_pow (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing) z
  rw [map_mul, map_pow, coactionAway_algebraMap, coactionAway_invSelf h hwh]
  refine hasWeightCoeffs_mul (hasWeightCoeffs_map _ ?_ (hasWeightCoeffs_coactionPoly a))
    (hasWeightCoeffs_pow (hasWeightCoeffs_single _ _ ?_) n)
  · exact RingHom.ext fun x => awayToField_algebraMap hh x
  · rw [embedAway_invSelf h hh]
    exact weightVector_inv (isWeight_embed_center h hwh) hh

theorem hasWeightCoeffs_coactionLocalization (z : LocalizationAtT S h) : HasWeightCoeffs S hρ (Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField hh) (coactionLocalization S hρ h hwh z) := by
  obtain ⟨n, a, rfl⟩ := exists_eq_mul_invSelf_pow
    (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) z
  rw [map_mul, map_pow, coactionLocalization_algebraMap, coactionLocalization_invSelf]
  refine hasWeightCoeffs_mul (hasWeightCoeffs_map _ ?_ (hasWeightCoeffs_coactionAway h hwh hh a))
    (hasWeightCoeffs_pow (hasWeightCoeffs_single _ _ ?_) n)
  · exact RingHom.ext fun y => parameterAwayToField_algebraMap hh y
  · have ht : Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField hh
        (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h)
          (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) =
        S.polynomialEmbed S.parameterVariable := by
      rw [parameterAwayToField_algebraMap, awayToField_algebraMap]
    have hprod := congrArg (Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField hh)
      (IsLocalization.Away.mul_invSelf
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))
    rw [map_mul, ht, map_one] at hprod
    have hne : S.polynomialEmbed S.parameterVariable ≠ 0 := left_ne_zero_of_mul_eq_one hprod
    rw [eq_inv_of_mul_eq_one_right hprod]
    exact weightVector_inv isWeight_embed_parameter hne

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
