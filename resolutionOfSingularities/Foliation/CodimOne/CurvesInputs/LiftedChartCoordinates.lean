import Foliation.Curves.LocalToGlobal.KummerCoverEssentiallyEtale
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.LocalToGlobal.ConstantCoeffKernel
import Foliation.Curves.Local.Derivations.ChartCoordinateDerivations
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
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ FTaField_of_isStdRg hS := (up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS ha).1

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_up_of_isStdRg (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEval (S.residueEvalInv a) = a := (up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS ha).2

theorem _root_.Foliation.CodimOne.CurvesInputs.up_eq_of_mem_liftFieldAlgClosure_of_ev_eq_of_isStdRg (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) {b : E} (hb : b ∈ S.liftFieldAlgClosure) (h : S.residueEval b = a) :
    S.residueEvalInv a = b :=
  ev_injOn_liftFieldAlgClosure_of_isStdRg hS _ (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha) _ hb (by rw [CodimOne.CurvesInputs.ev_up_of_isStdRg hS ha, h])

theorem _root_.Foliation.CodimOne.CurvesInputs.up_add_of_isStdRg (hS : S.IsStandardRings) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b :=
  CodimOne.CurvesInputs.up_eq_of_mem_liftFieldAlgClosure_of_ev_eq_of_isStdRg hS ((algClosureInCompletion S.residueField).add_mem ha hb) ((FTaField_of_isStdRg hS).add_mem (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha) (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS hb))
    (by rw [hS.residueEval_add _ (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha).1 _ (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS hb).1, CodimOne.CurvesInputs.ev_up_of_isStdRg hS ha, CodimOne.CurvesInputs.ev_up_of_isStdRg hS hb])

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mul_of_isStdRg (hS : S.IsStandardRings) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b :=
  CodimOne.CurvesInputs.up_eq_of_mem_liftFieldAlgClosure_of_ev_eq_of_isStdRg hS ((algClosureInCompletion S.residueField).mul_mem ha hb) ((FTaField_of_isStdRg hS).mul_mem (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha) (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS hb))
    (by rw [hS.residueEval_mul _ (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha).1 _ (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS hb).1, CodimOne.CurvesInputs.ev_up_of_isStdRg hS ha, CodimOne.CurvesInputs.ev_up_of_isStdRg hS hb])

theorem _root_.Foliation.CodimOne.CurvesInputs.up_algebraMap_of_isStdRg (hS : S.IsStandardRings) (r : k) : S.residueEvalInv (algebraMap k Ω r) = algebraMap k E r :=
  CodimOne.CurvesInputs.up_eq_of_mem_liftFieldAlgClosure_of_ev_eq_of_isStdRg hS ((algClosureInCompletion S.residueField).algebraMap_mem r) ((FTaField_of_isStdRg hS).algebraMap_mem r) (hS.residueEval_algebraMap r)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.upAlgHom (hS : S.IsStandardRings) : algClosureInCompletion S.residueField →ₐ[k] FTaField_of_isStdRg hS where
  toFun a := ⟨S.residueEvalInv a, CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS a.2⟩
  map_one' := Subtype.ext (by
    show S.residueEvalInv 1 = 1
    simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (1 : k))
  map_mul' a b := Subtype.ext (CodimOne.CurvesInputs.up_mul_of_isStdRg hS a.2 b.2)
  map_zero' := Subtype.ext (by
    show S.residueEvalInv 0 = 0
    simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (0 : k))
  map_add' a b := Subtype.ext (CodimOne.CurvesInputs.up_add_of_isStdRg hS a.2 b.2)
  commutes' r := Subtype.ext (CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS r)

@[simp] theorem _root_.Foliation.CodimOne.CurvesInputs.coe_upAlgHom (hS : S.IsStandardRings) (a : algClosureInCompletion S.residueField) : ((CodimOne.CurvesInputs.upAlgHom hS a : FTaField_of_isStdRg hS) : E) = S.residueEvalInv a := rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.upAlgHom_injective (hS : S.IsStandardRings) : Function.Injective (CodimOne.CurvesInputs.upAlgHom hS) := fun a b h => by
  apply Subtype.ext
  have h' : S.residueEvalInv (a : Ω) = S.residueEvalInv (b : Ω) := congrArg Subtype.val h
  rw [← CodimOne.CurvesInputs.ev_up_of_isStdRg hS a.2, ← CodimOne.CurvesInputs.ev_up_of_isStdRg hS b.2, h']

theorem _root_.Foliation.CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (e : Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) : c.coord e ∈ algClosureInCompletion S.residueField := by
  rcases e with i | j | p
  · exact CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc
      (CodimOne.CurvesInputs.chart_R_mono c (Nat.zero_le _) (Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨i, rfl⟩)))
  · exact Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_residueField ((isMonomialFrame_of_isStdRg hS).residueCoord_mem j)
  · exact CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc (CodimOne.CurvesInputs.chart_u_mem_topRing c p)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartCoordinatesInKa (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index → algClosureInCompletion S.residueField := fun e => ⟨c.coord e, CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS h7 hc e⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.algebraicIndependent_omega_up_chartCoordinates_of_isStdRg (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    AlgebraicIndependent k (Sum.elim (S.scaledParam M) (fun e => S.residueEvalInv (c.coord e))) := by
  have h0 : AlgebraicIndependent k c.coord := c.algebraicIndependent_coord hS.frame_standard hL1 (isTower_of_isStdRg hS) hc
  have e0 : ((algClosureInCompletion S.residueField).val : algClosureInCompletion S.residueField →ₐ[k] Ω) ∘ CodimOne.CurvesInputs.chartCoordinatesInKa hS h7 hc = c.coord := rfl
  have h1 : AlgebraicIndependent k (CodimOne.CurvesInputs.chartCoordinatesInKa hS h7 hc) := by
    apply AlgebraicIndependent.of_comp (algClosureInCompletion S.residueField).val
    rw [e0]; exact h0
  have h2 : AlgebraicIndependent k (CodimOne.CurvesInputs.upAlgHom hS ∘ CodimOne.CurvesInputs.chartCoordinatesInKa hS h7 hc) := h1.map' (CodimOne.CurvesInputs.upAlgHom_injective hS)
  have h3 := AlgebraicIndependent.sumElim_comp h2 (algebraicIndependent_omega_FTaField_of_isStdRg hS hReg hM)
  have e3 : (algebraMap (FTaField_of_isStdRg hS) E ∘ (CodimOne.CurvesInputs.upAlgHom hS ∘ CodimOne.CurvesInputs.chartCoordinatesInKa hS h7 hc)) = fun e => S.residueEvalInv (c.coord e) := rfl
  rw [e3] at h3
  exact h3

end Foliation.Curves.LocalToGlobal
