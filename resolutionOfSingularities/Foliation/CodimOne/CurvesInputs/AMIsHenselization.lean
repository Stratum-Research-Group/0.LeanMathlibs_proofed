import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem ovSub_le_FTaField_of_isStdRg (hS : S.IsStandardRings) : ovSubalgebra_of_isStdRg hS ≤ (FTaField_of_isStdRg hS).toSubalgebra := fun _ h => h.1

theorem algebraicIndependent_omega_OvSub_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : AlgebraicIndependent (ovSubalgebra_of_isStdRg hS) (S.scaledParam M) := by
  let ι : ovSubalgebra_of_isStdRg hS →+* FTaField_of_isStdRg hS :=
    { toFun := fun a => ⟨a, a.2.1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (ovSubalgebra_of_isStdRg hS) (FTaField_of_isStdRg hS) := ι.toAlgebra
  haveI : IsScalarTower (ovSubalgebra_of_isStdRg hS) (FTaField_of_isStdRg hS) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap (ovSubalgebra_of_isStdRg hS) (FTaField_of_isStdRg hS)) := fun a b h =>
    Subtype.ext (congrArg (fun z : FTaField_of_isStdRg hS => (z : E)) h)
  exact (algebraicIndependent_omega_FTaField_of_isStdRg hS hReg hM).restrictScalars hinj

theorem isIntegrallyClosed_of_valuationRing' (A : Type*) [CommRing A] [IsDomain A] [ValuationRing A] :
    IsIntegrallyClosed A := inferInstance

theorem aeval_omega_mem_valuationRingLiftAdjoinScaledParams_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (p : MvPolynomial (Fin S.dim) (ovSubalgebra_of_isStdRg hS)) :
    MvPolynomial.aeval (S.scaledParam M) p ∈ S.valuationRingLiftAdjoinScaledParams M := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact Algebra.subset_adjoin (Or.inl a.2)
  | add p q hp hq => rw [_root_.map_add]; exact (S.valuationRingLiftAdjoinScaledParams M).add_mem hp hq
  | mul_X p i hp =>
    rw [_root_.map_mul, MvPolynomial.aeval_X]
    exact (S.valuationRingLiftAdjoinScaledParams M).mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_aeval_omega_eq_of_mem_valuationRingLiftAdjoinScaledParams_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} {x : E} (hx : x ∈ S.valuationRingLiftAdjoinScaledParams M) :
    ∃ p : MvPolynomial (Fin S.dim) (ovSubalgebra_of_isStdRg hS), MvPolynomial.aeval (S.scaledParam M) p = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C ⟨x, h⟩, by rw [MvPolynomial.aeval_C]; rfl⟩
    · exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  | algebraMap r =>
    exact ⟨MvPolynomial.C (algebraMap k (ovSubalgebra_of_isStdRg hS) r), by rw [MvPolynomial.aeval_C]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, _root_.map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, _root_.map_mul _ _ _⟩

theorem isIntegrallyClosed_valuationRingLiftAdjoinScaledParams_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsIntegrallyClosed (S.valuationRingLiftAdjoinScaledParams M) := by
  have hVR := valuationRing_OvSub_of_isStdRg hS
  have hIC : IsIntegrallyClosed (ovSubalgebra_of_isStdRg hS) := @isIntegrallyClosed_of_valuationRing' (ovSubalgebra_of_isStdRg hS) _ _ hVR
  have hind : Function.Injective (MvPolynomial.aeval (S.scaledParam M) :
      MvPolynomial (Fin S.dim) (ovSubalgebra_of_isStdRg hS) →ₐ[ovSubalgebra_of_isStdRg hS] E) := algebraicIndependent_omega_OvSub_of_isStdRg hS hReg hM
  let Φ : MvPolynomial (Fin S.dim) (ovSubalgebra_of_isStdRg hS) →+* S.valuationRingLiftAdjoinScaledParams M :=
    { toFun := fun p => ⟨MvPolynomial.aeval (S.scaledParam M) p, aeval_omega_mem_valuationRingLiftAdjoinScaledParams_of_isStdRg hS p⟩
      map_one' := Subtype.ext (by simp only [_root_.map_one, Subalgebra.coe_one])
      map_mul' := fun _ _ => Subtype.ext (by simp only [_root_.map_mul, Subalgebra.coe_mul])
      map_zero' := Subtype.ext (by simp only [_root_.map_zero, ZeroMemClass.coe_zero])
      map_add' := fun _ _ => Subtype.ext (by simp only [_root_.map_add, Subalgebra.coe_add]) }
  have hbij : Function.Bijective Φ := by
    refine ⟨fun p q h => hind (congrArg (fun z : S.valuationRingLiftAdjoinScaledParams M => (z : E)) h), fun y => ?_⟩
    obtain ⟨p, hp⟩ := exists_aeval_omega_eq_of_mem_valuationRingLiftAdjoinScaledParams_of_isStdRg hS y.2
    exact ⟨p, Subtype.ext hp⟩
  haveI := @CodimOne.CurvesInputs.isIntegrallyClosed_mvPolynomial_fin (ovSubalgebra_of_isStdRg hS) _ _ hIC S.dim
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective Φ hbij)

theorem isIntegrallyClosed_localizationAtPw_valuationRingLiftAdjoinScaledParams_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsIntegrallyClosed (localizationAtPw_of_isStdRg hS (S.valuationRingLiftAdjoinScaledParams M) (adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM))) := by
  have hIC := isIntegrallyClosed_valuationRingLiftAdjoinScaledParams_of_isStdRg hS hReg hM
  have hB0' : S.valuationRingLiftAdjoinScaledParams M ≤ S.valuationRingPreimage := adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM)
  have hle : notMemPwSubmonoid_of_isStdRg hS hB0' ≤ nonZeroDivisors (S.valuationRingLiftAdjoinScaledParams M) := by
    intro b hb
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    exact ne_zero_of_not_mem_Pw_of_isStdRg hS hb (congrArg Subtype.val h0)
  exact @isIntegrallyClosed_of_isLocalization (S.valuationRingLiftAdjoinScaledParams M) (localizationAtPw_of_isStdRg hS (S.valuationRingLiftAdjoinScaledParams M) hB0') _ _
    (toLocalizationAtPw_of_isStdRg hS hB0').toAlgebra hIC _ (notMemPwSubmonoid_of_isStdRg hS hB0') hle (isLocalization_localizationAtPw_of_isStdRg hS hB0')

theorem isHenselizationAt_valuationRingLiftAdjoinScaledParams_valuationRingScaledHenselization_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsHenselizationAt (S.valuationRingLiftAdjoinScaledParams M) (S.valuationRingScaledHenselization M) S.positiveValuationSet :=
  isHenselizationAt_adjoin_henselizationIn_of_isStdRg hS hEx (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM) (isIntegrallyClosed_localizationAtPw_valuationRingLiftAdjoinScaledParams_of_isStdRg hS hReg hM)

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
