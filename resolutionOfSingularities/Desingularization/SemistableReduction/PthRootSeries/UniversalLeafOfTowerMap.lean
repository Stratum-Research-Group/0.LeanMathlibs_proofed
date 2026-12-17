import Desingularization.SemistableReduction.PthRootSeries.FiniteSplittingRadii
import Desingularization.SemistableReduction.PthRootSeries.LeafDisc
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma constantCoeff_jacobian_eq_det_linearPartMatrix (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) = (linearPartMatrix v).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, linearPartMatrix]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma exists_subst_inverse_levelMap {p : ℕ} (T : ArtinSchreierTower j P) (l : ℕ) : ∃ d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, CoeffsNormLeOne (d m) ∧ constantCoeff (d m) = 0) ∧
    (∀ m, subst (T.v l) (d m) = X m) ∧ ∀ m, subst d (T.v l m) = X m := by
  obtain ⟨d, hd, h1, h2, -⟩ := exists_subst_inverse_coeffsNormLeOne (T.v l) (fun m => ⟨coeffsNormLeOne_levelMap T l m, constantCoeff_levelMap T l m⟩)
    (by rw [← constantCoeff_jacobian_eq_det_linearPartMatrix]; exact (T.aut l).1.2)
  exact ⟨d, hd, h2, h1⟩

variable [CompleteSpace P]

theorem exists_isUniversalLeafOnDisc_towerMap {k : Type u} [Field k] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] (hA : ArtinSchreierUniversalSolutionRecentred k p)
    (hTL : TowerProperties.{u} p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (T : ArtinSchreierTower j P)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hββ : ∀ m, β m = subst (T.levelCoords p T.r) (β' m))
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (hFO : T.FiniteOrbits p β) {i : Fin j} {lam : P} (hlam : lam ≠ 0)
    {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffsNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) :
    ∀ n l, l + n = T.r → ∃ u A, IsUniversalLeafOnDisc (towerMap p T l n) U u A := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hM : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  intro n
  induction n with
  | zero => intro l _; exact ⟨U, PowerSeries.X, isUniversalLeafOnDisc_X hU⟩
  | succ n ih =>
    intro l hln
    obtain ⟨u, A, hG⟩ := ih (l + 1) (by omega)
    obtain ⟨d, hd, hvd, hdv⟩ := exists_subst_inverse_levelMap (p := p) T (l + 1)
    have hk : T.r - (l + 1) = n := by omega
    have hG' : IsUniversalLeafOnDisc (towerMap p T (l + 1) (T.r - (l + 1))) U u A := by rw [hk]; exact hG
    have hfin := finite_setOf_artinSchreierSplitsOn_radii hTL hM T hβ' hββ hβ hJ hFO hlam hU hline (by omega) hG' hd hvd hdv
    have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => (hG.1 m).2
    have hHI : CoeffsNormLeOne (subst u (d (T.a l)) : PowerSeries P) := coeffsNormLeOne_subst hu0 (fun m => (hG.1 m).1) (hd _).1
    have hH0 : PowerSeries.constantCoeff (subst u (d (T.a l)) : PowerSeries P) = 0 := constantCoeff_subst_eq_zero hu0 (hd _).2
    obtain ⟨e, y, he0, hy0, hE⟩ := hA P hP (T.π l) 0 (subst u (d (T.a l))) (T.π_lt l).1 hHI
      (by rw [hH0, zero_pow hp.ne', mul_zero, sub_zero]) (T.π_lt l).2 (by simp) hfin
    exact ⟨_, _, isUniversalLeafOnDisc_subst_artinSchreierLevelMap (T.π_lt l).2 (fun m => ⟨coeffsNormLeOne_towerMap hp T n (l + 1) m, constantCoeff_towerMap hp T n (l + 1) m⟩)
      (fun m => ⟨coeffsNormLeOne_levelMap T (l + 1) m, constantCoeff_levelMap T (l + 1) m⟩) hd hvd hdv hU hG he0 hy0 hE⟩

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
