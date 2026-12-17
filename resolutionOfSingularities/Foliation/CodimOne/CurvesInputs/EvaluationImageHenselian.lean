import Foliation.CodimOne.CurvesInputs.EssentiallyEtaleKappaPrimeLocalization
import Foliation.Curves.Local.Uniformization.ChartRingHenselization
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.KappaPrimeChartLocalization
import Foliation.CodimOne.CurvesInputs.RegularLocalChartLocalization
import Foliation.CodimOne.CurvesInputs.ChartVariablesPolynomialAlgebra
import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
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
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.interLiftedClosure (hS : S.IsStandardRings) (H : Subalgebra k E) : Subalgebra k E := H ⊓ (FTaField_of_isStdRg hS).toSubalgebra

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.evalInterLiftedClosure (hS : S.IsStandardRings) (H : Subalgebra k E) : CodimOne.CurvesInputs.interLiftedClosure hS H →+* Ω :=
  (evAlgHom_of_isStdRg hS).toRingHom.comp (Subalgebra.inclusion (show CodimOne.CurvesInputs.interLiftedClosure hS H ≤ S.strictHenselization from fun x hx => hx.2.1)).toRingHom

theorem _root_.Foliation.CodimOne.CurvesInputs.evalInterLiftedClosure_apply (hS : S.IsStandardRings) (H : Subalgebra k E) (x : CodimOne.CurvesInputs.interLiftedClosure hS H) : CodimOne.CurvesInputs.evalInterLiftedClosure hS H x = S.residueEval x := rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.evalInterLiftedClosure_injective (hS : S.IsStandardRings) (H : Subalgebra k E) : Function.Injective (CodimOne.CurvesInputs.evalInterLiftedClosure hS H) :=
  fun a b h => Subtype.ext (ev_injOn_liftFieldAlgClosure_of_isStdRg hS _ a.2.2 _ b.2.2 h)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.evalImageSubring (hS : S.IsStandardRings) (H : Subalgebra k E) : Subalgebra k Ω :=
  (AlgHom.range ((evAlgHom_of_isStdRg hS).comp (Subalgebra.inclusion (show CodimOne.CurvesInputs.interLiftedClosure hS H ≤ S.strictHenselization from fun x hx => hx.2.1))))

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_evalImageSubring (hS : S.IsStandardRings) (H : Subalgebra k E) {a : Ω} :
    a ∈ CodimOne.CurvesInputs.evalImageSubring hS H ↔ ∃ h ∈ H, h ∈ S.liftFieldAlgClosure ∧ S.residueEval h = a := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.2.1, x.2.2, rfl⟩
  · rintro ⟨h, hH, hF, rfl⟩; exact ⟨⟨h, hH, hF⟩, rfl⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_liftFieldAlgClosure_of_monic_root_of_mem_Osh (hS : S.IsStandardRings) {η : E} (hη : η ∈ S.strictHenselization) {q : Polynomial E} (hq : q.Monic)
    (hcoef : ∀ n, q.coeff n ∈ S.liftFieldAlgClosure) (hroot : q.IsRoot η) : η ∈ S.liftFieldAlgClosure := by
  refine ⟨hη, ?_⟩
  letI : Algebra S.liftField (FTaField_of_isStdRg hS) := (IntermediateField.inclusion (ft_le_FTaField_of_isStdRg hS)).toRingHom.toAlgebra
  haveI : IsScalarTower S.liftField (FTaField_of_isStdRg hS) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic S.liftField (FTaField_of_isStdRg hS) := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic S.liftField (x : E) := x.2.2
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom S.liftField (FTaField_of_isStdRg hS) E)
      (algebraMap (FTaField_of_isStdRg hS) E).injective).1 hx
  have hlift : q ∈ Polynomial.lifts (algebraMap (FTaField_of_isStdRg hS) E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨q.coeff n, hcoef n⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hq
  have h1 : IsAlgebraic (FTaField_of_isStdRg hS) η := by
    refine ⟨q', hq'm.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq'map]
    exact hroot
  exact h1.restrictScalars S.liftField

theorem _root_.Foliation.CodimOne.CurvesInputs.evalImageSubring_isDominatedHenselianSubring (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.valuationRingPreimage) (hH : IsHenselianLocalAt H S.positiveValuationSet) :
    IsDominatedHenselianSubring (CodimOne.CurvesInputs.evalImageSubring hS H) := by
  have hHsh : H ≤ S.strictHenselization := hHO.trans (oc_le_strictHensel_of_isStdRg hS)
  have hD := isLocalInNormBall_of_isHenselianLocalAt_of_isStdRg hS hHsh hH
  obtain ⟨instH, hmax⟩ := hH
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨h, hH', -, rfl⟩ := (CodimOne.CurvesInputs.mem_evalImageSubring hS H).1 ha
    exact ((mem_Oc_iff_of_isStdRg hS).1 (hHO hH')).2
  · intro a ha h1
    obtain ⟨h, hH', hF, rfl⟩ := (CodimOne.CurvesInputs.mem_evalImageSubring hS H).1 ha
    have hne : S.residueEval h ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
    refine (CodimOne.CurvesInputs.mem_evalImageSubring hS H).2 ⟨h⁻¹, hD.2 h hH' h1, (FTaField_of_isStdRg hS).inv_mem hF, ?_⟩
    exact ev_inv_of_mem_Osh_of_isStdRg hS (hHsh hH') hne
  · intro F hFm hFc hF0 hF1

    have hlift : F ∈ Polynomial.lifts (CodimOne.CurvesInputs.evalInterLiftedClosure hS H) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      obtain ⟨h, hH', hF, he⟩ := (CodimOne.CurvesInputs.mem_evalImageSubring hS H).1 (hFc n)
      exact ⟨⟨h, hH', hF⟩, he⟩
    obtain ⟨q, hqmap, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hFm
    let ι : CodimOne.CurvesInputs.interLiftedClosure hS H →+* H := (Subalgebra.inclusion (show CodimOne.CurvesInputs.interLiftedClosure hS H ≤ H from fun x hx => hx.1)).toRingHom
    let qH : Polynomial H := q.map ι
    have hqHm : qH.Monic := hqm.map ι
    have hcoef : ∀ n, S.residueEval (((q.coeff n : CodimOne.CurvesInputs.interLiftedClosure hS H)) : E) = F.coeff n := by
      intro n; rw [← hqmap, Polynomial.coeff_map]; rfl
    have h0 : qH.eval 0 ∈ maximalIdeal H := by
      rw [hmax, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      show ‖S.residueEval ((q.coeff 0 : CodimOne.CurvesInputs.interLiftedClosure hS H) : E)‖ < 1
      rw [hcoef]; exact hF0
    have h1 : IsUnit (qH.derivative.eval 0) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Polynomial.coeff_map]
      have hu : ((ι (q.coeff (0 + 1)) : H) : E) ∉ S.positiveValuationSet := by
        show ¬ ‖S.residueEval ((q.coeff (0 + 1) : CodimOne.CurvesInputs.interLiftedClosure hS H) : E)‖ < 1
        rw [hcoef]; simp [hF1]
      have hu' : IsUnit (ι (q.coeff (0 + 1))) := by
        by_contra hn
        exact hu ((hmax _).1 hn)
      simpa using hu'
    obtain ⟨η, hroot, hη⟩ := HenselianLocalRing.is_henselian qH hqHm 0 h0 h1
    rw [sub_zero] at hη

    have hηF : (η : E) ∈ S.liftFieldAlgClosure := by
      refine CodimOne.CurvesInputs.mem_liftFieldAlgClosure_of_monic_root_of_mem_Osh hS (hHsh η.2) (q := qH.map H.val) (hqHm.map _) (fun n => ?_) ?_
      · rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact (q.coeff n).2.2
      · rw [Polynomial.IsRoot, Polynomial.eval_map]
        have h5 : Polynomial.eval₂ (H.val : H →+* E) (H.val η) qH = H.val (qH.eval η) :=
          Polynomial.eval₂_hom (H.val : H →+* E) η
        have h6 : qH.eval η = 0 := hroot
        rw [h6, _root_.map_zero] at h5
        exact h5
    let η' : CodimOne.CurvesInputs.interLiftedClosure hS H := ⟨η, η.2, hηF⟩
    refine ⟨S.residueEval η, (CodimOne.CurvesInputs.mem_evalImageSubring hS H).2 ⟨η, η.2, hηF, rfl⟩, ?_, ?_⟩
    · have he : S.residueEval (η : E) = CodimOne.CurvesInputs.evalInterLiftedClosure hS H η' := rfl
      rw [Polynomial.IsRoot, he, ← hqmap, Polynomial.eval_map, Polynomial.eval₂_hom]
      have hq0 : q.eval η' = 0 := by
        apply Subtype.ext
        have h2 : ι (q.eval η') = qH.eval (ι η') := by rw [Polynomial.eval_map, Polynomial.eval₂_hom]
        have h3 : ι η' = η := Subtype.ext rfl
        rw [h3] at h2
        have h4 := congrArg Subtype.val h2
        rw [hroot] at h4
        exact h4
      rw [hq0, _root_.map_zero]
    · exact (hmax η).1 hη

end Foliation.Curves.LocalToGlobal
