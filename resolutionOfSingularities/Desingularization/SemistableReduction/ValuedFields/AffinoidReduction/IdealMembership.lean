import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.Hulls
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {p : ℕ}

theorem mem_ideal_of (hConj : StandardFormConjecture k p) (hBC : StandardBaseChange k p) (hLC : TowerLayerConjecture k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (S : ChartPredatum p ι t j)
    (κ : ExtensionKind) (w β : Fin j → series j P) (hv : ∀ g, ‖ι g‖ = v g) (hF : Frame k p v t s) (hsj : s ≤ j)
    (hP : LargeAction k P) (hJ : S.ideal) (hst : IsTowerLevel S hj κ w β)
    (E : FieldExtensionData k P) (L : FieldTower S hj w E) (Y : TowerLayer L) : Y.S.ideal := by
  obtain ⟨g, hg, hgη⟩ := hLC K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y
  obtain ⟨S1, hS1, hJ1⟩ := hBC K P v ι hF.vff hF.thick hv n t j S E hP
  obtain ⟨τ, σ, -, -, -, -, hJJ, -⟩ := hConj K E.Q (E.i.comp ι) L.η n t j hj S1 Y.S g E.big hF.vff.1 hF.sep
    (Y.M_eq.trans hS1.1.symm) hg (fun h => hgη h)
  exact hJJ (hJ1 hJ)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
