import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierLevelMap
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution Desingularization.SemistableReduction.ArtinSchreierDiscs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} (p : ℕ)

noncomputable def towerStepMap (T : ArtinSchreierTower j P) (l : ℕ) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l)

noncomputable def towerMap (T : ArtinSchreierTower j P) : ℕ → ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  | _, 0 => fun m => X m
  | l, n + 1 => fun m => subst (towerStepMap p T l) (towerMap T (l + 1) n m)

variable {p}

lemma levelCoords_succ (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) :
    T.levelCoords p (l + 1) m = subst (T.levelCoords p l) (towerStepMap p T l m) := rfl

lemma constantCoeff_levelMap (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : constantCoeff (T.v l m) = 0 := (T.aut l).2 m

lemma coeffsNormLeOne_levelMap (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : CoeffsNormLeOne (T.v l m) :=
  fun I => ((T.aut l).1.1 m).1 I

lemma norm_artinSchreierParameter_le_one (T : ArtinSchreierTower j P) (l : ℕ) : ‖T.π l‖ ≤ 1 := (T.π_lt l).2.le

lemma constantCoeff_towerStepMap (hp : 0 < p) (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : constantCoeff (towerStepMap p T l m) = 0 :=
  constantCoeff_artinSchreierLevelMap hp (constantCoeff_levelMap T (l + 1)) _ _ m

lemma coeffsNormLeOne_towerStepMap (hp : 0 < p) (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : CoeffsNormLeOne (towerStepMap p T l m) :=
  coeffsNormLeOne_artinSchreierLevelMap hp (coeffsNormLeOne_levelMap T (l + 1)) _ (norm_artinSchreierParameter_le_one T l) m

lemma constantCoeff_levelCoords (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (l : ℕ) (m : Fin j), constantCoeff (T.levelCoords p l m) = 0
  | 0, m => constantCoeff_levelMap T 0 m
  | l + 1, m => by rw [levelCoords_succ]; exact constantCoeff_subst_eq_zero (constantCoeff_levelCoords hp T l) (constantCoeff_towerStepMap hp T l m)

lemma coeffsNormLeOne_levelCoords (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (l : ℕ) (m : Fin j), CoeffsNormLeOne (T.levelCoords p l m)
  | 0, m => coeffsNormLeOne_levelMap T 0 m
  | l + 1, m => by rw [levelCoords_succ]; exact coeffsNormLeOne_subst (constantCoeff_levelCoords hp T l) (coeffsNormLeOne_levelCoords hp T l) (coeffsNormLeOne_towerStepMap hp T l m)

lemma constantCoeff_towerMap (hp : 0 < p) (T : ArtinSchreierTower j P) :
    ∀ (n l : ℕ) (m : Fin j), constantCoeff (towerMap p T l n m) = 0
  | 0, l, m => by simp [towerMap]
  | n + 1, l, m => constantCoeff_subst_eq_zero (constantCoeff_towerStepMap hp T l) (constantCoeff_towerMap hp T n (l + 1) m)

lemma coeffsNormLeOne_towerMap (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (n l : ℕ) (m : Fin j), CoeffsNormLeOne (towerMap p T l n m)
  | 0, l, m => coeffsNormLeOne_X m
  | n + 1, l, m => coeffsNormLeOne_subst (constantCoeff_towerStepMap hp T l) (coeffsNormLeOne_towerStepMap hp T l) (coeffsNormLeOne_towerMap hp T n (l + 1) m)

lemma levelCoords_add_eq_subst_towerMap (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (n l : ℕ) (m : Fin j),
    T.levelCoords p (l + n) m = subst (T.levelCoords p l) (towerMap p T l n m)
  | 0, l, m => by simp only [towerMap, Nat.add_zero]; exact (subst_X (constantCoeff_levelCoords hp T l) m).symm
  | n + 1, l, m => by
    show T.levelCoords p (l + (n + 1)) m = subst (T.levelCoords p l) (subst (towerStepMap p T l) (towerMap p T (l + 1) n m))
    rw [subst_subst (constantCoeff_towerStepMap hp T l) (constantCoeff_levelCoords hp T l), show l + (n + 1) = (l + 1) + n by omega,
      levelCoords_add_eq_subst_towerMap hp T n (l + 1) m]
    rfl

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
