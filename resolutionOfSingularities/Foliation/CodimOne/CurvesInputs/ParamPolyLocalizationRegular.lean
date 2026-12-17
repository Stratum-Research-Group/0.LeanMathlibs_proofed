import Foliation.CodimOne.CurvesInputs.StrictHenselizationOfEssEtale
import Foliation.Curves.LocalToGlobal.HeightCoordinateIdeal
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
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.LocalizationAtKernelOfEv
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
import Foliation.CodimOne.CurvesInputs.StrictHenselizationAsNormalHenselization
import Foliation.CodimOne.CurvesInputs.NormalityAndDominatingValuation
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting CodimOne.CurvesInputs LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.adjoin_liftField_n_le_Osh (hS : S.IsStandardRings) : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ S.strictHenselization :=
  (adjoin_liftField_n_le_Osharp hS).trans hS.kummerNormalization_le

theorem _root_.Foliation.CodimOne.CurvesInputs.adjoin_liftField_n_eq_adjoin_over_liftField (hS : S.IsStandardRings) :
    ((Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) : Subalgebra k E) : Set E) =
      ((Algebra.adjoin S.liftField (Set.range S.regularParams) : Subalgebra S.liftField E) : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with hx | ⟨i, rfl⟩
      · exact (Algebra.adjoin S.liftField (Set.range S.regularParams)).algebraMap_mem (⟨x, hx⟩ : S.liftField)
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r =>
      have := (Algebra.adjoin S.liftField (Set.range S.regularParams)).algebraMap_mem (algebraMap k S.liftField r)
      rw [← IsScalarTower.algebraMap_apply] at this
      exact this
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    | algebraMap f => exact Algebra.subset_adjoin (Or.inl f.2)
    | add x y _ _ hx hy => exact (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)).add_mem hx hy
    | mul x y _ _ hx hy => exact (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)).mul_mem hx hy

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.mvPolynomialEquivAdjoinParams (hS : S.IsStandardRings) :
    MvPolynomial (Fin S.dim) S.liftField ≃+* Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) :=
  let A := (algebraicIndependent_param_liftField_of_isStdRg hS regularSystemOfParametersAlgebraicIndependent).aevalEquiv
  { toFun := fun p => ⟨(A p : E), by rw [← SetLike.mem_coe, adjoin_liftField_n_eq_adjoin_over_liftField hS]; exact (A p).2⟩
    invFun := fun x => A.symm ⟨x, by
      have := x.2
      rw [← SetLike.mem_coe, adjoin_liftField_n_eq_adjoin_over_liftField hS] at this
      exact this⟩
    left_inv := fun p => A.symm_apply_apply p
    right_inv := fun x => Subtype.ext (by
      show ((A (A.symm _) : _) : E) = x
      rw [A.apply_symm_apply])
    map_mul' := fun p q => Subtype.ext (by
      show ((A (p * q) : _) : E) = (A p : E) * (A q : E)
      rw [map_mul]; rfl)
    map_add' := fun p q => Subtype.ext (by
      show ((A (p + q) : _) : E) = (A p : E) + (A q : E)
      rw [map_add]; rfl) }

theorem _root_.Foliation.CodimOne.CurvesInputs.coe_mvPolynomialEquivAdjoinParams (hS : S.IsStandardRings) (p : MvPolynomial (Fin S.dim) S.liftField) :
    ((mvPolynomialEquivAdjoinParams hS p : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) : E) = MvPolynomial.aeval S.regularParams p := rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.comap_evKernel_eq_ker_constantCoeff (hS : S.IsStandardRings) :
    (evKernelIdeal hS _ (adjoin_liftField_n_le_Osh hS)).comap (mvPolynomialEquivAdjoinParams hS : MvPolynomial (Fin S.dim) S.liftField →+* _) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin S.dim) S.liftField →+* S.liftField) := by
  ext p
  rw [Ideal.mem_comap, mem_evKernelIdeal, RingHom.mem_ker]
  let ψ : S.strictHenselization →+* Ω := (evAlgHom_of_isStdRg hS).toRingHom
  let j : S.liftField →+* S.strictHenselization := (algebraMap S.liftField E).codRestrict S.strictHenselization (fun x => ft_subset_strictHensel_of_isStdRg hS x.2)
  let nO : Fin S.dim → S.strictHenselization := fun i => ⟨S.regularParams i, n_mem_Osh_of_isStdRg hS i⟩
  have e1 : (⟨((mvPolynomialEquivAdjoinParams hS p : _) : E), adjoin_liftField_n_le_Osh hS (mvPolynomialEquivAdjoinParams hS p).2⟩ : S.strictHenselization) = MvPolynomial.eval₂ j nO p := by
    apply Subtype.ext
    have := MvPolynomial.hom_eval₂ p j S.strictHenselization.val.toRingHom nO
    show MvPolynomial.aeval S.regularParams p = _
    rw [MvPolynomial.aeval_def]
    exact this.symm
  have e2 : S.residueEval ((mvPolynomialEquivAdjoinParams hS p : _) : E) = (ψ.comp j) (MvPolynomial.constantCoeff p) := by
    have h1 : S.residueEval ((mvPolynomialEquivAdjoinParams hS p : _) : E) = ψ (MvPolynomial.eval₂ j nO p) := by
      rw [← e1]; rfl
    rw [h1, MvPolynomial.hom_eval₂]
    have h2 : (fun i => ψ (nO i)) = 0 := funext fun i => ev_n_eq_zero_of_isStdRg hS i
    rw [h2, MvPolynomial.eval₂_zero_apply]
  show S.residueEval ((mvPolynomialEquivAdjoinParams hS p : _) : E) = 0 ↔ _
  rw [e2]
  exact map_eq_zero_iff _ (ψ.comp j).injective

theorem _root_.Foliation.CodimOne.CurvesInputs.adjoin_liftField_n_le_paramPolyLocalization (hS : S.IsStandardRings) : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ paramPolyLocalization S := le_localizationAt_Pn_of_isStdRg hS _

theorem _root_.Foliation.CodimOne.CurvesInputs.paramPolyLocalization_isLocalization (hS : S.IsStandardRings) :
    @IsLocalization.AtPrime _ _ (paramPolyLocalization S) _ (Subalgebra.inclusion (adjoin_liftField_n_le_paramPolyLocalization hS)).toRingHom.toAlgebra
      (evKernelIdeal hS _ (adjoin_liftField_n_le_Osh hS)) _ :=
  isLocalizationAtPrime_evKernelIdeal_of_between hS (L := paramPolyLocalization S) (adjoin_liftField_n_le_Osh hS) (adjoin_liftField_n_le_paramPolyLocalization hS) le_rfl
    (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (adjoin_liftField_n_le_Osh hS) (le_localizationAt_Pn_of_isStdRg hS _ hb) h0)

theorem _root_.Foliation.CodimOne.CurvesInputs.paramPolyLocalization_isRegularLocalRing (hS : S.IsStandardRings) : IsRegularLocalRing (paramPolyLocalization S) := by
  letI : Algebra (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) (paramPolyLocalization S) :=
    (Subalgebra.inclusion (adjoin_liftField_n_le_paramPolyLocalization hS)).toRingHom.toAlgebra
  haveI := paramPolyLocalization_isLocalization hS
  haveI : IsRegularRing (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) := IsRegularRing.of_ringEquiv (mvPolynomialEquivAdjoinParams hS)
  haveI : IsRegularLocalRing (Localization.AtPrime (evKernelIdeal hS _ (adjoin_liftField_n_le_Osh hS))) :=
    (isRegularRing_iff.1 inferInstance) _
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (evKernelIdeal hS _ (adjoin_liftField_n_le_Osh hS)).primeCompl
      (Localization.AtPrime (evKernelIdeal hS _ (adjoin_liftField_n_le_Osh hS))) (paramPolyLocalization S)).toRingEquiv

theorem _root_.Foliation.CodimOne.CurvesInputs.ringKrullDim_paramPolyLocalization (hS : S.IsStandardRings) : ringKrullDim (paramPolyLocalization S) = S.dim := by
  letI : Algebra (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) (paramPolyLocalization S) :=
    (Subalgebra.inclusion (adjoin_liftField_n_le_paramPolyLocalization hS)).toRingHom.toAlgebra
  haveI := paramPolyLocalization_isLocalization hS
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (evKernelIdeal hS _ (adjoin_liftField_n_le_Osh hS)) (paramPolyLocalization S)]
  have h := RingEquiv.height_comap (mvPolynomialEquivAdjoinParams hS) (evKernelIdeal hS _ (adjoin_liftField_n_le_Osh hS))
  have h2 : (evKernelIdeal hS _ (adjoin_liftField_n_le_Osh hS)).comap (mvPolynomialEquivAdjoinParams hS) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin S.dim) S.liftField →+* S.liftField) := comap_evKernel_eq_ker_constantCoeff hS
  rw [h2, height_ker_constantCoeff] at h
  rw [← h]; rfl

end Foliation.Curves.LocalToGlobal
