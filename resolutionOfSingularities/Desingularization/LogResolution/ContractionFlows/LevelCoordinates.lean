import Desingularization.LogResolution.ContractionFlows.ArtinSchreierConjugation
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} (p : ℕ)

noncomputable def nextLevelMap (T : ArtinSchreierTower j P) (l : ℕ) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l)

noncomputable def levelMap (T : ArtinSchreierTower j P) : ℕ → ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  | _, 0 => fun m => X m
  | l, n + 1 => fun m => subst (nextLevelMap p T l) (levelMap T (l + 1) n m)

variable {p}

lemma levelCoords_succ (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) :
    T.levelCoords p (l + 1) m = subst (T.levelCoords p l) (nextLevelMap p T l m) := rfl

lemma constantCoeff_levelMaps (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : constantCoeff (T.v l m) = 0 := (T.aut l).2 m

lemma coeffNormLeOne_levelMaps (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : CoeffNormLeOne (T.v l m) :=
  fun I => ((T.aut l).1.1 m).1 I

lemma norm_artinSchreierParam_le_one (T : ArtinSchreierTower j P) (l : ℕ) : ‖T.π l‖ ≤ 1 := (T.π_lt l).2.le

lemma constantCoeff_nextLevelMap (hp : 0 < p) (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : constantCoeff (nextLevelMap p T l m) = 0 :=
  constantCoeff_artinSchreierConj hp (constantCoeff_levelMaps T (l + 1)) _ _ m

lemma coeffNormLeOne_nextLevelMap (hp : 0 < p) (T : ArtinSchreierTower j P) (l : ℕ) (m : Fin j) : CoeffNormLeOne (nextLevelMap p T l m) :=
  coeffNormLeOne_artinSchreierConj hp (coeffNormLeOne_levelMaps T (l + 1)) _ (norm_artinSchreierParam_le_one T l) m

lemma constantCoeff_levelCoords (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (l : ℕ) (m : Fin j), constantCoeff (T.levelCoords p l m) = 0
  | 0, m => constantCoeff_levelMaps T 0 m
  | l + 1, m => by rw [levelCoords_succ]; exact constantCoeff_subst_eq_zero (constantCoeff_levelCoords hp T l) (constantCoeff_nextLevelMap hp T l m)

lemma coeffNormLeOne_levelCoords (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (l : ℕ) (m : Fin j), CoeffNormLeOne (T.levelCoords p l m)
  | 0, m => coeffNormLeOne_levelMaps T 0 m
  | l + 1, m => by rw [levelCoords_succ]; exact coeffNormLeOne_subst_of_constantCoeff_eq_zero (constantCoeff_levelCoords hp T l) (coeffNormLeOne_levelCoords hp T l) (coeffNormLeOne_nextLevelMap hp T l m)

lemma constantCoeff_levelMap (hp : 0 < p) (T : ArtinSchreierTower j P) :
    ∀ (n l : ℕ) (m : Fin j), constantCoeff (levelMap p T l n m) = 0
  | 0, l, m => by simp [levelMap]
  | n + 1, l, m => constantCoeff_subst_eq_zero (constantCoeff_nextLevelMap hp T l) (constantCoeff_levelMap hp T n (l + 1) m)

lemma coeffNormLeOne_levelMap (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (n l : ℕ) (m : Fin j), CoeffNormLeOne (levelMap p T l n m)
  | 0, l, m => coeffNormLeOne_X m
  | n + 1, l, m => coeffNormLeOne_subst_of_constantCoeff_eq_zero (constantCoeff_nextLevelMap hp T l) (coeffNormLeOne_nextLevelMap hp T l) (coeffNormLeOne_levelMap hp T n (l + 1) m)

lemma levelCoords_add_eq_subst_levelMap (hp : 0 < p) (T : ArtinSchreierTower j P) : ∀ (n l : ℕ) (m : Fin j),
    T.levelCoords p (l + n) m = subst (T.levelCoords p l) (levelMap p T l n m)
  | 0, l, m => by simp only [levelMap, Nat.add_zero]; exact (subst_X_of_constantCoeff_eq_zero (constantCoeff_levelCoords hp T l) m).symm
  | n + 1, l, m => by
    show T.levelCoords p (l + (n + 1)) m = subst (T.levelCoords p l) (subst (nextLevelMap p T l) (levelMap p T (l + 1) n m))
    rw [subst_subst (constantCoeff_nextLevelMap hp T l) (constantCoeff_levelCoords hp T l), show l + (n + 1) = (l + 1) + n by omega,
      levelCoords_add_eq_subst_levelMap hp T n (l + 1) m]
    rfl

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
