import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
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

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.transcendentalCoordLifts (S : StrictHenselianSetting k Ω E) : Fin S.frame.residueTrdeg → E := fun j => S.residueEvalInv (S.frame.residueCoord j)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.liftedRationalFunctionField (S : StrictHenselianSetting k Ω E) : IntermediateField k E := IntermediateField.adjoin k (Set.range (CodimOne.CurvesInputs.transcendentalCoordLifts S))

theorem _root_.Foliation.CodimOne.CurvesInputs.t_mem_Ka_of_isStdRg (hS : S.IsStandardRings) (j : Fin S.frame.residueTrdeg) : S.frame.residueCoord j ∈ algClosureInCompletion S.residueField :=
  Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_residueField ((isMonomialFrame_of_isStdRg hS).residueCoord_mem j)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.transcendentalCoordsInKa (hS : S.IsStandardRings) : Fin S.frame.residueTrdeg → algClosureInCompletion S.residueField := fun j => ⟨S.frame.residueCoord j, CodimOne.CurvesInputs.t_mem_Ka_of_isStdRg hS j⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.coe_aeval_transcendentalCoordsInKa_of_isStdRg (hS : S.IsStandardRings) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    ((MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordsInKa hS) P : algClosureInCompletion S.residueField) : Ω) = MvPolynomial.aeval S.frame.residueCoord P := by
  have := MvPolynomial.comp_aeval_apply (f := CodimOne.CurvesInputs.transcendentalCoordsInKa hS) (algClosureInCompletion S.residueField).val P
  exact this

theorem _root_.Foliation.CodimOne.CurvesInputs.aeval_t_mem_Ka_of_isStdRg (hS : S.IsStandardRings) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    MvPolynomial.aeval S.frame.residueCoord P ∈ algClosureInCompletion S.residueField := by
  rw [← CodimOne.CurvesInputs.coe_aeval_transcendentalCoordsInKa_of_isStdRg hS P]; exact (MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordsInKa hS) P).2

theorem _root_.Foliation.CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg (hS : S.IsStandardRings) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    S.residueEvalInv (MvPolynomial.aeval S.frame.residueCoord P) = MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) P := by
  rw [← CodimOne.CurvesInputs.coe_aeval_transcendentalCoordsInKa_of_isStdRg hS P]
  have h1 : S.residueEvalInv ((MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordsInKa hS) P : algClosureInCompletion S.residueField) : Ω) =
      ((CodimOne.CurvesInputs.upAlgHom hS (MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordsInKa hS) P) : FTaField_of_isStdRg hS) : E) := rfl
  rw [h1]
  have h2 := MvPolynomial.comp_aeval_apply (f := CodimOne.CurvesInputs.transcendentalCoordsInKa hS) (CodimOne.CurvesInputs.upAlgHom hS) P
  have h3 := MvPolynomial.comp_aeval_apply (f := fun i => CodimOne.CurvesInputs.upAlgHom hS (CodimOne.CurvesInputs.transcendentalCoordsInKa hS i)) (FTaField_of_isStdRg hS).val P
  change (FTaField_of_isStdRg hS).val (CodimOne.CurvesInputs.upAlgHom hS (MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordsInKa hS) P)) = _
  rw [h2, h3]
  rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.transcendentalCoordLifts_mem_FTaField_of_isStdRg (hS : S.IsStandardRings) (j : Fin S.frame.residueTrdeg) : CodimOne.CurvesInputs.transcendentalCoordLifts S j ∈ FTaField_of_isStdRg hS := CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS (CodimOne.CurvesInputs.t_mem_Ka_of_isStdRg hS j)

theorem _root_.Foliation.CodimOne.CurvesInputs.liftedRationalFunctionField_le_FTaField_of_isStdRg (hS : S.IsStandardRings) : CodimOne.CurvesInputs.liftedRationalFunctionField S ≤ FTaField_of_isStdRg hS :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact CodimOne.CurvesInputs.transcendentalCoordLifts_mem_FTaField_of_isStdRg hS j)

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_aeval_transcendentalCoordLifts_of_isStdRg (hS : S.IsStandardRings) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    S.residueEval (MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) P) = MvPolynomial.aeval S.frame.residueCoord P := by
  rw [← CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg hS P, CodimOne.CurvesInputs.ev_up_of_isStdRg hS (CodimOne.CurvesInputs.aeval_t_mem_Ka_of_isStdRg hS P)]

theorem _root_.Foliation.CodimOne.CurvesInputs.aeval_transcendentalCoordLifts_mem_FTaField_of_isStdRg (hS : S.IsStandardRings) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) P ∈ FTaField_of_isStdRg hS := by
  rw [← CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg hS P]; exact CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS (CodimOne.CurvesInputs.aeval_t_mem_Ka_of_isStdRg hS P)

theorem _root_.Foliation.CodimOne.CurvesInputs.norm_ev_eq_one_of_mem_liftedRationalFunctionField_of_isStdRg (hS : S.IsStandardRings) {a : E} (ha : a ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S) (h0 : a ≠ 0) : ‖S.residueEval a‖ = 1 := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  have hQ : Q ≠ 0 := by rintro rfl; apply h0; simp
  have hP : P ≠ 0 := by rintro rfl; apply h0; simp
  have hQ1 := (isMonomialFrame_of_isStdRg hS).residueCoord_algIndep Q hQ
  have hP1 := (isMonomialFrame_of_isStdRg hS).residueCoord_algIndep P hP
  have hevQ : S.residueEval (MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) Q) ≠ 0 := by
    rw [CodimOne.CurvesInputs.ev_aeval_transcendentalCoordLifts_of_isStdRg hS]; intro h; rw [h, norm_zero] at hQ1; exact zero_ne_one hQ1
  change ‖S.residueEval ((MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) P) / (MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) Q))‖ = 1
  rw [ev_div_of_isStdRg hS (CodimOne.CurvesInputs.aeval_transcendentalCoordLifts_mem_FTaField_of_isStdRg hS P).1 (CodimOne.CurvesInputs.aeval_transcendentalCoordLifts_mem_FTaField_of_isStdRg hS Q).1 hevQ, norm_div, CodimOne.CurvesInputs.ev_aeval_transcendentalCoordLifts_of_isStdRg hS, CodimOne.CurvesInputs.ev_aeval_transcendentalCoordLifts_of_isStdRg hS, hP1,
    hQ1, div_one]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_div_of_isStdRg (hS : S.IsStandardRings) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) (hb0 : b ≠ 0) :
    S.residueEvalInv (a / b) = S.residueEvalInv a / S.residueEvalInv b := by
  have hub : S.residueEval (S.residueEvalInv b) ≠ 0 := by rw [CodimOne.CurvesInputs.ev_up_of_isStdRg hS hb]; exact hb0
  refine CodimOne.CurvesInputs.up_eq_of_mem_liftFieldAlgClosure_of_ev_eq_of_isStdRg hS ((algClosureInCompletion S.residueField).div_mem ha hb) ((FTaField_of_isStdRg hS).div_mem (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha) (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS hb)) ?_
  rw [ev_div_of_isStdRg hS (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha).1 (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS hb).1 hub, CodimOne.CurvesInputs.ev_up_of_isStdRg hS ha, CodimOne.CurvesInputs.ev_up_of_isStdRg hS hb]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_liftedRationalFunctionField_of_isStdRg (hS : S.IsStandardRings) {z : Ω} (hz : z ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord)) : S.residueEvalInv z ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : MvPolynomial.aeval S.frame.residueCoord Q = 0
  · change S.residueEvalInv (MvPolynomial.aeval S.frame.residueCoord P / MvPolynomial.aeval S.frame.residueCoord Q) ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S
    rw [hQ, div_zero, show S.residueEvalInv 0 = 0 by simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (0 : k)]
    exact (CodimOne.CurvesInputs.liftedRationalFunctionField S).zero_mem
  change S.residueEvalInv (MvPolynomial.aeval S.frame.residueCoord P / MvPolynomial.aeval S.frame.residueCoord Q) ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S
  rw [CodimOne.CurvesInputs.up_div_of_isStdRg hS (CodimOne.CurvesInputs.aeval_t_mem_Ka_of_isStdRg hS P) (CodimOne.CurvesInputs.aeval_t_mem_Ka_of_isStdRg hS Q) hQ, CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg hS, CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg hS]
  refine (CodimOne.CurvesInputs.liftedRationalFunctionField S).div_mem ?_ ?_
  · exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  · exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_up_eq_of_mem_liftedRationalFunctionField_of_isStdRg (hS : S.IsStandardRings) {x : E} (hx : x ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S) :
    ∃ z ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord), S.residueEvalInv z = x := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  have hmem : ∀ R : MvPolynomial (Fin S.frame.residueTrdeg) k,
      MvPolynomial.aeval S.frame.residueCoord R ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord) := fun R =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
  by_cases hQ : MvPolynomial.aeval S.frame.residueCoord Q = 0
  · refine ⟨0, (IntermediateField.adjoin k _).zero_mem, ?_⟩
    have hQ' : MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) Q = 0 := by rw [← CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg hS, hQ]; simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (0 : k)
    change S.residueEvalInv 0 = MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) P / MvPolynomial.aeval (CodimOne.CurvesInputs.transcendentalCoordLifts S) Q
    rw [hQ', div_zero]; simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (0 : k)
  refine ⟨MvPolynomial.aeval S.frame.residueCoord P / MvPolynomial.aeval S.frame.residueCoord Q, div_mem (hmem P) (hmem Q), ?_⟩
  rw [CodimOne.CurvesInputs.up_div_of_isStdRg hS (CodimOne.CurvesInputs.aeval_t_mem_Ka_of_isStdRg hS P) (CodimOne.CurvesInputs.aeval_t_mem_Ka_of_isStdRg hS Q) hQ, CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg hS, CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg hS]
  rfl

end Foliation.Curves.LocalToGlobal
