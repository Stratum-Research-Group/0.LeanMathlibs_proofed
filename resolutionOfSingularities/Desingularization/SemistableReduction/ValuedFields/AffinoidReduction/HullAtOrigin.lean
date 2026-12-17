import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CountableExceptionalSet
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GradedPieceRoots
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FirstBreak
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution

theorem exists_at_zero {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hD0 : AdditiveCurves.InitialDatum k p) (hSep : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableIntermediate k p) (hLC : TowerLayerConjecture k p) (hChartPoly : chartPolynomial k p)
    (hVC : HullDynamics.valuationCompatibleFiber k p) (hFH : HullDynamics.fiberHom k) : ExistsBaseHull k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hfr hsj hbig hJ hst E L Y hHH
  have : IsAlgClosed P := hbig.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hroot : ∀ x : P, ∃ y, y ^ p = x := fun x =>
    IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  obtain ⟨g, hgiso, hg⟩ := hLC K P v ι n t s j hj S κ w β hv hfr hsj hbig hJ hst E L Y
  obtain ⟨-, -, Ψ, -, -, hPo, -⟩ := hChartPoly K E.Q v L.η hfr.vff hfr.thick
    (fun g => (Y.iso g).trans (hv g)) n t s j hj Y.S hfr hsj E.big
  obtain ⟨H, hOv⟩ := hHH ⊤ L.η g Ψ (Or.inr rfl) hgiso hg hPo
  obtain ⟨lift, hl1, hl2, hl3⟩ := exists_lift hroot hVC hfr.sep Y H
  refine ⟨⟨H, lift, hl1, hl2, hl3, ⟨Ψ, hOv, hPo⟩⟩, fun E' => ?_⟩
  exact countable_set hroot hD0 hSep hVC hFH (finiteZeros (k := k) (p := p))
    Desingularization.SemistableReduction.RegularModels.GeometricFields.exists_root_of_nested hv hfr Y H Ψ hOv hPo E'

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
