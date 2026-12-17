import Desingularization.FunctorialResolution.JetTubes.ChartNormalization.AwayLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchParameters.PatchParameters
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

end JetSetup
end
end Desingularization.FunctorialResolution.JetTubes

namespace Desingularization.FunctorialResolution.JetTubes.ChartNormalization
open Desingularization.FunctorialResolution.JetTubes.JetSetup
noncomputable section
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

variable {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b ≠ 0)

private theorem mem_quotientIdealI_of_mem_baseIdealGenerators {p : MvPolynomial (Fin S.L) k}
    (hp : p ∈ S.baseIdealGenerators) : p ∈ S.quotientIdealI := by
  unfold JetSetup.baseIdealGenerators at hp
  generalize_proofs hq at hp
  rw [← Classical.choose_spec hq]
  exact Submodule.subset_span hp

private theorem rename_ne_zero (hh : S.baseEmbedding h ≠ 0) :
    (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing) ≠ 0 := by
  intro e
  apply hh
  rw [← polynomialEmbed_rename, e, map_zero]

private theorem parameterAwayToField_algebraMap (u : S.LocalizedParameterRing h) :
    parameterAwayToField hh (algebraMap (S.LocalizedParameterRing h)
      (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable)) u) =
      awayToField hh u := by
  unfold parameterAwayToField
  exact IsLocalization.Away.lift_eq _ _ u

private theorem subringToField_algebraMap (u : S.LocalizedParameterRing h) :
    subringToField hh (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) u) = awayToField hh u :=
  parameterAwayToField_algebraMap hh u

private theorem awayToField_invSelf :
    awayToField hh (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) =
      (S.baseEmbedding h)⁻¹ := by
  have h1 := congrArg (awayToField hh)
    (IsLocalization.Away.mul_invSelf (R := S.ParameterPolynomialRing) (S := S.LocalizedParameterRing h)
      (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing))
  rw [map_mul, map_one, awayToField_algebraMap, polynomialEmbed_rename] at h1
  exact eq_inv_of_mul_eq_one_right h1

private theorem subringToField_algebraMap_base (p : S.ParameterPolynomialRing) :
    subringToField hh (algebraMap S.ParameterPolynomialRing (S.chartDilatation h) p) = S.polynomialEmbed p := by
  rw [IsScalarTower.algebraMap_apply S.ParameterPolynomialRing (S.LocalizedParameterRing h) (S.chartDilatation h),
    subringToField_algebraMap, awayToField_algebraMap]

private theorem toField_C (d : S.chartDilatation h) : toField hh (MvPolynomial.C d) = subringToField hh d := by
  simp only [toField, MvPolynomial.eval₂Hom_C]

private theorem toField_injective : Function.Injective (toField hh) := by
  classical
  letI : Algebra (S.chartDilatation h) S.AmbientFunctionField := (subringToField hh).toAlgebra
  letI : Algebra S.ParameterPolynomialRing S.AmbientFunctionField :=
    ((subringToField hh).comp (algebraMap S.ParameterPolynomialRing (S.chartDilatation h))).toAlgebra
  haveI : IsScalarTower S.ParameterPolynomialRing (S.chartDilatation h) S.AmbientFunctionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let y : Fin S.jetData.rank → S.AmbientFunctionField := fun j => S.ambientCoordinate (Sum.inr (Sum.inr j))
  have hE : AlgebraicIndependent S.ParameterPolynomialRing y := by
    rw [algebraicIndependent_iff_injective_aeval]
    let ρ : Fin S.L ⊕ Unit → Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank := Sum.elim Sum.inl (fun _ => Sum.inr (Sum.inl ()))
    let ψ : MvPolynomial (Fin S.jetData.rank) S.ParameterPolynomialRing →+* MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k :=
      MvPolynomial.eval₂Hom (MvPolynomial.rename ρ).toRingHom (fun j => MvPolynomial.X (Sum.inr (Sum.inr j)))
    let θ : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k →ₐ[k] MvPolynomial (Fin S.jetData.rank) S.ParameterPolynomialRing :=
      MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (MvPolynomial.X (Sum.inl i)))
        (Sum.elim (fun _ => MvPolynomial.C (MvPolynomial.X (Sum.inr ()))) MvPolynomial.X))
    have hθψ : ∀ q, θ (ψ q) = q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        simp only [ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        induction a using MvPolynomial.induction_on with
        | C c => simp [θ]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p v hp =>
          rcases v with i | u <;> simp [θ, ρ, hp]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, map_mul, hp]
        simp [ψ, θ]
    have hψ : Function.Injective ψ := Function.LeftInverse.injective hθψ
    have hcomp : ∀ q, MvPolynomial.aeval y q =
        algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField (ψ q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C]
        show subringToField hh (algebraMap S.ParameterPolynomialRing (S.chartDilatation h) a) = _
        rw [subringToField_algebraMap_base]
        simp [ψ, polynomialEmbed, ρ]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp => simp [ψ, hp, y, ambientCoordinate]
    intro q1 q2 hq
    apply hψ
    apply IsFractionRing.injective (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k)
      (FractionRing (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k))
    have := hq
    rw [hcomp, hcomp] at this
    exact this
  haveI : IsDomain (S.LocalizedParameterRing h) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (rename_ne_zero hh))
  haveI : Algebra.IsAlgebraic S.ParameterPolynomialRing (S.LocalizedParameterRing h) :=
    IsLocalization.isAlgebraic _ (Submonoid.powers (MvPolynomial.rename Sum.inl h))
  haveI : Algebra.IsAlgebraic (S.LocalizedParameterRing h)
      (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable)) :=
    IsLocalization.isAlgebraic _ (Submonoid.powers ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))
  haveI : Algebra.IsAlgebraic S.ParameterPolynomialRing
      (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable)) :=
    Algebra.IsAlgebraic.trans S.ParameterPolynomialRing (S.LocalizedParameterRing h) _
  haveI : Algebra.IsAlgebraic S.ParameterPolynomialRing (S.chartDilatation h) :=
    ⟨fun x => (isAlgebraic_algHom_iff ((S.chartDilatation h).val.restrictScalars S.ParameterPolynomialRing)
      Subtype.val_injective).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have hB : AlgebraicIndependent (S.chartDilatation h) y := hE.extendScalars _
  rw [algebraicIndependent_iff_injective_aeval] at hB
  exact hB

private theorem isIntegral_of_forall_mem_isIntegral {C F : Type*} [CommRing C] [Field F] [Algebra C F] [Algebra k F]
    {R : Subalgebra k F} (hR : ∀ r ∈ R, IsIntegral C r) {x : F} (hx : IsIntegral R x) : IsIntegral C x := by
  let I := integralClosure C F
  let φ : R →+* I :=
    { toFun := fun r => ⟨r.1, hR r.1 r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hmon, heval⟩ := hx
  have hxI : IsIntegral I x := ⟨p.map φ, hmon.map φ, by rw [Polynomial.eval₂_map]; exact heval⟩
  exact isIntegral_trans (A := I) x hxI

private theorem eq_zero_of_localizedMap_eq_zero (w : S.ParameterAwayLocalization h b) (hw : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb w = 0) : w = 0 := by
  have key : ∀ x y : S.DilatationPolynomialRing h,
      algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) x =
          algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) y ↔
        toField hh x = toField hh y := fun x y =>
    ⟨fun e => by rw [← localizedRingToField_algebraMap hh b hb x, ← localizedRingToField_algebraMap hh b hb y, e],
      fun e => congrArg _ (toField_injective hh e)⟩
  have hinj : Function.Injective (localizedRingToField hh b hb) := (IsLocalization.lift_injective_iff _).mpr key
  exact hinj (by rw [hw, map_zero])

private theorem exists_toFunctionField_eq_div (p : MvPolynomial (Fin S.L) k) (hp : p ∈ S.baseIdealGenerators) :
    ∃ z : S.DilatationPolynomialRing h, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z = S.baseEmbedding p / S.tCoordinate ^ S.M := by
  have hw : algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl p) ∈
      S.dilatationCenter h := by
    unfold JetSetup.dilatationCenter
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _
      (mem_quotientIdealI_of_mem_baseIdealGenerators hp)))
  have hd : algebraMap (S.LocalizedParameterRing h)
      (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl p)) *
        IsLocalization.Away.invSelf
          ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable) ^ S.M ∈
      S.chartDilatation h := by
    unfold JetSetup.chartDilatation dilatation
    exact Algebra.subset_adjoin ⟨_, hw, rfl⟩
  refine ⟨MvPolynomial.C ⟨_, hd⟩, ?_⟩
  rw [toField_C]
  show parameterAwayToField hh (_ * _) = _
  rw [map_mul, map_pow, parameterAwayToField_invSelf, parameterAwayToField_algebraMap, awayToField_algebraMap,
    polynomialEmbed_rename, inv_pow, div_eq_mul_inv]

section

variable (𝔞 : Ideal (S.DilatationPolynomialRing h)) [Algebra (S.adjoinedChart h 𝔞 b) S.AmbientFunctionField]
  (hA : ∀ d : S.adjoinedChart h 𝔞 b, algebraMap (S.adjoinedChart h 𝔞 b) S.AmbientFunctionField d = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb d.1)
include hA

private theorem isIntegral_localizedMap_of_mem (y : S.ParameterAwayLocalization h b) (hy : y ∈ S.adjoinedChart h 𝔞 b) : IsIntegral (S.adjoinedChart h 𝔞 b) (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb y) := by
  rw [← hA ⟨y, hy⟩]
  exact isIntegral_algebraMap

private theorem isIntegral_toFunctionField (z : S.DilatationPolynomialRing h) : IsIntegral (S.adjoinedChart h 𝔞 b) (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z) := by
  rw [← localizedRingToField_algebraMap hh b hb z]
  exact isIntegral_localizedMap_of_mem hh b hb 𝔞 hA _ (Subalgebra.algebraMap_mem _ z)

private theorem isIntegral_algebraMap_base (c : k) : IsIntegral (S.adjoinedChart h 𝔞 b) (algebraMap k S.AmbientFunctionField c) := by
  have e : algebraMap k S.AmbientFunctionField c = toField hh (MvPolynomial.C
      (algebraMap S.ParameterPolynomialRing (S.chartDilatation h) (MvPolynomial.C c))) := by
    rw [toField_C, subringToField_algebraMap_base, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [e]
  exact isIntegral_toFunctionField hh b hb 𝔞 hA _

private def integralElements : Subalgebra k S.AmbientFunctionField where
  carrier := {y | IsIntegral (S.adjoinedChart h 𝔞 b) y}
  mul_mem' ha hb' := IsIntegral.mul ha hb'
  add_mem' ha hb' := IsIntegral.add ha hb'
  zero_mem' := isIntegral_zero
  one_mem' := isIntegral_one
  algebraMap_mem' c := isIntegral_algebraMap_base hh b hb 𝔞 hA c

private theorem initialAlgebra_le_integralElements : S.baseAlgebra ≤ integralElements hh b hb 𝔞 hA := by
  unfold JetSetup.baseAlgebra
  refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    show IsIntegral _ _
    rcases v with i | (u | j)
    · have e : S.ambientCoordinate (Sum.inl i) = toField hh (MvPolynomial.C
          (algebraMap S.ParameterPolynomialRing (S.chartDilatation h) (MvPolynomial.X (Sum.inl i)))) := by
        rw [toField_C, subringToField_algebraMap_base]
        simp [polynomialEmbed, ambientCoordinate]
      rw [e]
      exact isIntegral_toFunctionField hh b hb 𝔞 hA _
    · cases u
      have e : S.ambientCoordinate (Sum.inr (Sum.inl ())) = toField hh (S.chartParameter h) := by
        rw [toField_parameter]
      rw [e]
      exact isIntegral_toFunctionField hh b hb 𝔞 hA _
    · have e : S.ambientCoordinate (Sum.inr (Sum.inr j)) = toField hh (MvPolynomial.X j) := by
        simp [toField]
      rw [e]
      exact isIntegral_toFunctionField hh b hb 𝔞 hA _
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz⟩ := exists_toFunctionField_eq_div hh p hp
    show IsIntegral _ _
    dsimp only
    rw [← hz]
    exact isIntegral_toFunctionField hh b hb 𝔞 hA z

private theorem normalizedAlgebra_le_integralElements : S.normalizedBaseAlgebra ≤ integralElements hh b hb 𝔞 hA := by
  unfold JetSetup.normalizedBaseAlgebra Desingularization.LogRegularModels.normalization
  refine Algebra.adjoin_le ?_
  intro x hx
  exact isIntegral_of_forall_mem_isIntegral (fun _ hr => initialAlgebra_le_integralElements hh b hb 𝔞 hA hr) hx

set_option maxHeartbeats 4000000 in
private theorem chartAlgebra_le_integralElements : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedChart hh b ≤ integralElements hh b hb 𝔞 hA := by
  unfold localizedChart Desingularization.SemistableReduction.BirationalAlgebra.away
  refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
  · refine Algebra.adjoin_le (Set.union_subset (normalizedAlgebra_le_integralElements hh b hb 𝔞 hA) ?_)
    rintro _ rfl
    show IsIntegral _ _
    have e : (S.baseEmbedding h)⁻¹ = toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h)
        (S.chartDilatation h) (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)))) := by
      rw [toField_C, subringToField_algebraMap, awayToField_invSelf]
    rw [e]
    exact isIntegral_toFunctionField hh b hb 𝔞 hA _
  · rintro _ rfl
    show IsIntegral _ _
    have hmem : algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) *
        IsLocalization.Away.invSelf (b * S.chartParameter h) ∈ S.adjoinedChart h 𝔞 b := by
      unfold JetSetup.adjoinedChart
      exact Algebra.subset_adjoin (Or.inl rfl)
    have e : (toField hh b)⁻¹ = localizedRingToField hh b hb
        (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) *
          IsLocalization.Away.invSelf (b * S.chartParameter h)) := by
      rw [map_mul, localizedRingToField_algebraMap, localizedRingToField_invSelf, toField_parameter]
      have ht := S.parameter_ne_zero
      field_simp
    rw [e]
    exact isIntegral_localizedMap_of_mem hh b hb 𝔞 hA _ hmem

set_option maxHeartbeats 4000000 in
private theorem prepatch_le_integralElements : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.adjoinedBlowupChart hh 𝔞 b ≤ integralElements hh b hb 𝔞 hA := by
  unfold adjoinedBlowupChart
  refine Algebra.adjoin_le (Set.union_subset (chartAlgebra_le_integralElements hh b hb 𝔞 hA) ?_)
  rintro _ ⟨f, hf, rfl⟩
  show IsIntegral _ _
  rcases hf with rfl | ⟨a, ha, rfl⟩
  · dsimp only
    rw [div_self (pow_ne_zero _ S.parameter_ne_zero)]
    exact isIntegral_one
  · dsimp only
    have hmem : algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (a * b ^ S.innerBound) *
        IsLocalization.Away.invSelf (b * S.chartParameter h) ^ S.innerBound ∈ S.adjoinedChart h 𝔞 b := by
      unfold JetSetup.adjoinedChart
      exact Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
    have e : toField hh a / S.tCoordinate ^ S.innerBound = localizedRingToField hh b hb
        (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (a * b ^ S.innerBound) *
          IsLocalization.Away.invSelf (b * S.chartParameter h) ^ S.innerBound) := by
      rw [map_mul, map_pow, localizedRingToField_algebraMap, localizedRingToField_invSelf, map_mul, map_pow,
        mul_pow_mul_inv_mul_pow _ _ _ _ hb S.parameter_ne_zero]
    rw [e]
    exact isIntegral_localizedMap_of_mem hh b hb 𝔞 hA _ hmem

private theorem isIntegral_normalizedPatch_of_prepatch' {x : S.AmbientFunctionField} (hx : IsIntegral (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.adjoinedBlowupChart hh 𝔞 b) x) : IsIntegral (S.adjoinedChart h 𝔞 b) x := by
  exact isIntegral_of_forall_mem_isIntegral (fun _ hr => prepatch_le_integralElements hh b hb 𝔞 hA hr) hx

private theorem isIntegral_of_isIntegral_localizedMap' {y : S.ParameterAwayLocalization h b} (hy : IsIntegral (S.adjoinedChart h 𝔞 b) (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb y)) :
    IsIntegral (S.adjoinedChart h 𝔞 b) y := by
  have hinj : Function.Injective (localizedRingToField hh b hb) := fun w₁ w₂ e => by
    rw [← sub_eq_zero]
    apply eq_zero_of_localizedMap_eq_zero hh b hb
    rw [map_sub, e, sub_self]
  let φ : S.ParameterAwayLocalization h b →ₐ[S.adjoinedChart h 𝔞 b] S.AmbientFunctionField :=
    { localizedRingToField hh b hb with commutes' := fun d => (hA d).symm }
  exact (isIntegral_algHom_iff φ hinj).mp hy

end

def IsIntegralOverNormalizedPatch : Prop := ∀ (𝔞 : Ideal (S.DilatationPolynomialRing h)) [Algebra (S.adjoinedChart h 𝔞 b) S.AmbientFunctionField],
  (∀ d : S.adjoinedChart h 𝔞 b, algebraMap (S.adjoinedChart h 𝔞 b) S.AmbientFunctionField d = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb d.1) →
  ∀ {x : S.AmbientFunctionField}, IsIntegral (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.adjoinedBlowupChart hh 𝔞 b) x → IsIntegral (S.adjoinedChart h 𝔞 b) x

theorem isIntegral_normalizedPatch_of_prepatch : IsIntegralOverNormalizedPatch hh b hb := by
  intro 𝔞 _ hA x hx
  exact isIntegral_normalizedPatch_of_prepatch' hh b hb 𝔞 hA hx

def IsIntegralPullback : Prop := ∀ (𝔞 : Ideal (S.DilatationPolynomialRing h)) [Algebra (S.adjoinedChart h 𝔞 b) S.AmbientFunctionField],
  (∀ d : S.adjoinedChart h 𝔞 b, algebraMap (S.adjoinedChart h 𝔞 b) S.AmbientFunctionField d = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb d.1) →
  ∀ {y : S.ParameterAwayLocalization h b}, IsIntegral (S.adjoinedChart h 𝔞 b) (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb y) → IsIntegral (S.adjoinedChart h 𝔞 b) y

theorem isIntegral_of_isIntegral_localizedMap : IsIntegralPullback hh b hb := by
  intro 𝔞 _ hA y hy
  exact isIntegral_of_isIntegral_localizedMap' hh b hb 𝔞 hA hy

end
end Desingularization.FunctorialResolution.JetTubes.ChartNormalization

namespace Desingularization.FunctorialResolution.JetTubes
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
noncomputable section
namespace JetSetup
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
