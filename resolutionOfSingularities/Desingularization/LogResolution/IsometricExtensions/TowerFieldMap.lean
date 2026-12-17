import Desingularization.LogResolution.IsometricExtensions.IsometricSubstMapExistence
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsTowerFieldMap_of_towerProperties {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) : ExistsTowerFieldMap k p := by
  intro j P _ _ _ G hbig r w hw
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : IsAlgClosed P := hbig.ac
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hbig.sph
  have hM : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  obtain ⟨σ, hσ, hfin, htow⟩ := PartialDerivativeLeibniz.exists_isIsometricSubstMap_finrank_eq_pow (G := G) hT hM hw
  have h0 : ∀ m, constantCoeff ((w m : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
    fun m => ((hT j P hM r _ hw).1.1 m).2
  have hu : ∀ m, σ (G.ψ (G.u m)) = G.ψ (w m) := fun m =>
    hσ.2 _ _ (by rw [G.u_eq, subst_X (hasSubst_of_constantCoeff_zero h0)])
  have hfun : (fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) =
      fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m))) :=
    funext fun m => by rw [hu]
  refine ⟨hfun ▸ htow, σ, ⟨hσ.1, hσ.2, fun x => ?_⟩, hfin⟩
  rw [PartialDerivativeLeibniz.taylor_map_eq_subst σ x, hfun]

end Desingularization.LogResolution.FiberSystems
