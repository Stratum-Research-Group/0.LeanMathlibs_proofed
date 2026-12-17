import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IdealSheafPullbackPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.TowerCartier
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : IsNoetherian X.V := by
  obtain ⟨-, h2, h3, -⟩ := X.crs
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := inferInstance
  have : LocallyOfFiniteType X.str := h2
  have : QuasiCompact X.str := h3
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have : CompactSpace X.V := QuasiCompact.compactSpace_of_compactSpace X.str
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.comap_prod {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} (s : Finset ι) (F : ι → Y.IdealSheafData) :
    (∏ i ∈ s, F i).comap f = ∏ i ∈ s, (F i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Scheme.IdealSheafData.comap_top f
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_mul, ih]

section
variable {p : ℕ} [Fact p.Prime] {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMapTo_eqToHom (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (j : ℕ) : ∀ (m m' : ℕ) (_ : m = m') (k : ℕ)
    (h1 : (T.level k).2.V = (T.level (j + m)).2.V) (h2 : (T.level k).2.V = (T.level (j + m')).2.V),
    eqToHom h1 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd T m j = eqToHom h2 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd T m' j := by
  intro m m' e k h1 h2
  subst e
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (k : ℕ) (h : k ≤ k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T k k h = 𝟙 _ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMapTo_eqToHom T k (k - k) 0 (by omega) k _ rfl]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (k j : ℕ) (h : j ≤ k) (h' : j ≤ k + 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T (k + 1) j h' = T.ν k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T k j h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMapTo_eqToHom T j (j + d + 1 - j) (d + 1) (by omega) (j + d + 1) _ rfl,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMapTo_eqToHom T j (j + d - j) d (by omega) (j + d) _ rfl]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (K : ∀ j, (T.level j).2.V.IdealSheafData) (E : ℕ → ℕ) (n : ℕ) :
    (T.level n).2.V.IdealSheafData :=
  ∏ j : Fin n, ((K j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T n j (Nat.le_of_lt j.2))) ^ (E j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct_succ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (K : ∀ j, (T.level j).2.V.IdealSheafData) (E E' : ℕ → ℕ) (n m : ℕ)
    (hE' : ∀ j < n, E' j = m * E j) (hn : E' n = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct T K E' (n + 1) = (K n).comap (T.ν n) * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct T K E n).comap (T.ν n)) ^ m := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct
  rw [Fin.prod_univ_castSucc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.comap_prod, ← Finset.prod_pow, mul_comm]
  congr 1
  · simp only [Fin.val_last]
    rw [hn, pow_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ T n n le_rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self, Category.comp_id]
  · apply Finset.prod_congr rfl
    intro j _
    simp only [Fin.val_castSucc]
    rw [hE' j j.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ T n j (Nat.le_of_lt j.2), Scheme.IdealSheafData.comap_comp,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_pow, ← pow_mul, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exists_ample_exceptionalProduct (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.NormalizedBlowupAmple.{u}) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleComposes.{u}) (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.NormalizedBlowupPullsBackCartier.{u}) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0)
    (K : ∀ j, (T.level j).2.V.IdealSheafData) (L : ℕ) (hT : ∀ j < L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (T.ν j) (K j)) :
    ∀ n, 1 ≤ n → n ≤ L → ∃ E : ℕ → ℕ, (∀ j, 1 ≤ E j) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple (T.toBase n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct T K E n) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hnL
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup X0
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup (T.level n).2
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup (T.level (n + 1)).2
    have hN := hT n (by omega)
    have hAn := hA _ _ (T.ν n) (K n) hN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · refine ⟨fun _ => 1, fun _ => le_rfl, ?_⟩
      have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct T K (fun _ => 1) 1 = (K 0).comap (T.ν 0) := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct
        rw [Fin.prod_univ_one]
        simp only [Fin.val_zero, pow_one]
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ T 0 0 le_rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self, Category.comp_id]
      have hr : T.toBase 1 = T.ν 0 := Category.comp_id _
      rw [h1, hr]
      exact hAn
    · obtain ⟨E, hE1, hE⟩ := ih hpos (by omega)
      have hEC' := hEC _ _ (T.ν n) (K n) _ hN hE.1
      obtain ⟨m, hm, hAm⟩ := hC _ _ _ (T.ν n) (T.toBase n) _ _ hAn hE hEC'
      refine ⟨fun j => if j < n then m * E j else 1, ?_, ?_⟩
      · intro j
        dsimp only
        split_ifs
        · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := hE1 j; omega))
        · exact le_rfl
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct_succ T K E _ n m (fun j hj => if_pos hj) (if_neg (lt_irrefl n))]
        exact hAm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isEffectiveCartier_comap_tower (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.NormalizedBlowupPullsBackCartier.{u}) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (K : ∀ j, (T.level j).2.V.IdealSheafData) (L : ℕ)
    (hT : ∀ j < L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (T.ν j) (K j)) (M : X0.V.IdealSheafData) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor M) :
    ∀ n, n ≤ L → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (M.comap (T.toBase n)) := by
  intro n
  induction n with
  | zero =>
    intro _
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (M.comap (𝟙 X0.V))
    rw [Scheme.IdealSheafData.comap_id]
    exact hM
  | succ n ih =>
    intro hn
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup (T.level n).2
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup (T.level (n + 1)).2
    rw [show T.toBase (n + 1) = T.ν n ≫ T.toBase n from rfl, Scheme.IdealSheafData.comap_comp]
    exact hEC _ _ (T.ν n) (K n) _ (hT n (by omega)) (ih (by omega))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.TowerCartier
