import Foliation.CodimOne.CurvesInputs.ChartRingLocalIndEtale
import Foliation.Compat.Algebra.DimensionFormula
import Foliation.Compat.Algebra.KrullDimAndTrdeg
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationImageHenselian
import Foliation.CodimOne.CurvesInputs.EssentiallyEtaleKappaPrimeLocalization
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
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Cardinal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.residueFieldCoordinates (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) : S.CoordIndex → S.residueField :=
  fun p => ⟨S.residueCoord p, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoord_mem_residueField_of_isStandardRings hS h1 p⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.map_adjoin_residueFieldCoordinates_of_isStdRg (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) :
    (Algebra.adjoin k (Set.range (CodimOne.CurvesInputs.residueFieldCoordinates hS h1))).map (S.residueField.val) =
      Algebra.adjoin k (Set.range S.residueCoord) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.trdeg_residueField_le_card_Idx_of_isStdRg (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) :
    Algebra.trdeg k S.residueField ≤ (Fintype.card S.CoordIndex : Cardinal) := by
  have hmap := CodimOne.CurvesInputs.map_adjoin_residueFieldCoordinates_of_isStdRg hS h1
  let f : Algebra.adjoin k (Set.range (CodimOne.CurvesInputs.residueFieldCoordinates hS h1)) →+* Algebra.adjoin k (Set.range S.residueCoord) :=
    { toFun := fun r => ⟨((r : S.residueField) : Ω), by rw [← hmap]; exact ⟨r, r.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro s
    have hs : (s : Ω) ∈ (Algebra.adjoin k (Set.range (CodimOne.CurvesInputs.residueFieldCoordinates hS h1))).map S.residueField.val := by rw [hmap]; exact s.2
    obtain ⟨r, hr, hre⟩ := hs
    exact ⟨⟨r, hr⟩, Subtype.ext hre⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (CodimOne.CurvesInputs.residueFieldCoordinates hS h1))) S.residueField := by
    refine ⟨fun z => ?_⟩
    have hz : (z : Ω) ∈ relAlgClosure (IntermediateField.adjoin k (Set.range S.residueCoord)) :=
      ka_le_relAlgClosure_adjoin_residueCoord_of_isStdRg hS (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_residueField z.2)
    rw [mem_relAlgClosure_iff] at hz
    have h2 : IsAlgebraic (Algebra.adjoin k (Set.range S.residueCoord)) (z : Ω) :=
      (IntermediateField.isAlgebraic_adjoin_iff (F := k) (s := Set.range S.residueCoord)).1 hz.isAlgebraic
    exact h2.of_ringHom_of_comp_eq f (S.residueField.val : S.residueField →+* Ω) hf (Subtype.val_injective) rfl
  calc Algebra.trdeg k S.residueField ≤ #(Set.range (CodimOne.CurvesInputs.residueFieldCoordinates hS h1)) := Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
    _ ≤ Cardinal.lift #S.CoordIndex := by
        have := Cardinal.mk_range_le_lift (f := CodimOne.CurvesInputs.residueFieldCoordinates hS h1)
        rwa [Cardinal.lift_id'] at this
    _ = (Fintype.card S.CoordIndex : Cardinal) := by rw [Cardinal.mk_fintype, Cardinal.lift_natCast]

end Foliation.Curves.LocalToGlobal
