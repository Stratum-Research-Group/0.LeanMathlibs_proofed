import Desingularization.LogResolution.ContractionFlows.ArtinSchreierSplittingRadii
import Desingularization.LogResolution.ContractionFlows.UniversalLeafDisc
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma constantCoeff_jacobian (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) = (linearPartMatrix v).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, linearPartMatrix]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma exists_inverse_levelMaps {p : ℕ} (T : ArtinSchreierTower j P) (l : ℕ) : ∃ d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0) ∧
    (∀ m, subst (T.v l) (d m) = X m) ∧ ∀ m, subst d (T.v l m) = X m := by
  obtain ⟨d, hd, h1, h2, -⟩ := exists_subst_inverse_of_norm_det_eq_one (T.v l) (fun m => ⟨coeffNormLeOne_levelMaps T l m, constantCoeff_levelMaps T l m⟩)
    (by rw [← constantCoeff_jacobian]; exact (T.aut l).1.2)
  exact ⟨d, hd, h2, h1⟩

variable [CompleteSpace P]

theorem exists_isUniversalLeaf_levelMap {k : Type u} [Field k] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] (hA : ExistsArtinSchreierUniversalSolutionEverywhere k p)
    (hTL : TowerProperties.{u} p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (T : ArtinSchreierTower j P)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hββ : ∀ m, β m = subst (T.levelCoords p T.r) (β' m))
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (hFO : T.HasFiniteOrbits p β) {i : Fin j} {lam : P} (hlam : lam ≠ 0)
    {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) :
    ∀ n l, l + n = T.r → ∃ u A, IsUniversalLeaf (levelMap p T l n) U u A := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hM : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  intro n
  induction n with
  | zero => intro l _; exact ⟨U, PowerSeries.X, isUniversalLeaf_X hU⟩
  | succ n ih =>
    intro l hln
    obtain ⟨u, A, hG⟩ := ih (l + 1) (by omega)
    obtain ⟨d, hd, hvd, hdv⟩ := exists_inverse_levelMaps (p := p) T (l + 1)
    have hk : T.r - (l + 1) = n := by omega
    have hG' : IsUniversalLeaf (levelMap p T (l + 1) (T.r - (l + 1))) U u A := by rw [hk]; exact hG
    have hfin := finite_setOf_artinSchreierSplitsOn_radii hTL hM T hβ' hββ hβ hJ hFO hlam hU hline (by omega) hG' hd hvd hdv
    have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => (hG.1 m).2
    have hHI : CoeffNormLeOne (subst u (d (T.a l)) : PowerSeries P) := coeffNormLeOne_subst_of_constantCoeff_eq_zero hu0 (fun m => (hG.1 m).1) (hd _).1
    have hH0 : PowerSeries.constantCoeff (subst u (d (T.a l)) : PowerSeries P) = 0 := constantCoeff_subst_eq_zero hu0 (hd _).2
    obtain ⟨e, y, he0, hy0, hE⟩ := hA P hP (T.π l) 0 (subst u (d (T.a l))) (T.π_lt l).1 hHI
      (by rw [hH0, zero_pow hp.ne', mul_zero, sub_zero]) (T.π_lt l).2 (by simp) hfin
    exact ⟨_, _, isUniversalLeaf_subst_artinSchreierLevelMap (T.π_lt l).2 (fun m => ⟨coeffNormLeOne_levelMap hp T n (l + 1) m, constantCoeff_levelMap hp T n (l + 1) m⟩)
      (fun m => ⟨coeffNormLeOne_levelMaps T (l + 1) m, constantCoeff_levelMaps T (l + 1) m⟩) hd hvd hdv hU hG he0 hy0 hE⟩

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
