import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.CartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.TowerCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.CartierOfSupport
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.TowerCartierComaps
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.towerMap_comp_projection (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (j : ℕ) : ∀ (k : ℕ) (h : j ≤ k), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T k j h ≫ T.toBase j = T.toBase k := by
  intro k
  induction k with
  | zero =>
    intro h
    obtain rfl : j = 0 := by omega
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self, Category.id_comp]
  | succ k ih =>
    intro h
    rcases Nat.lt_or_ge k j with hk | hk
    · obtain rfl : j = k + 1 := by omega
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self, Category.id_comp]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ T k j hk h, Category.assoc, ih hk]
      rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.towerMap_split (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (j : ℕ) : ∀ (k : ℕ) (h : j ≤ k) (h' : j + 1 ≤ k),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T k j h = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T k (j + 1) h' ≫ T.ν j := by
  intro k
  induction k with
  | zero => intro _ h'; omega
  | succ k ih =>
    intro h h'
    rcases Nat.lt_or_ge j k with hk | hk
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ T k j (by omega) h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ T k (j + 1) (by omega) h',
        ih (by omega) (by omega), Category.assoc]
    · obtain rfl : j = k := by omega
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ T j j le_rfl h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self, Category.comp_id,
        Category.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_comap_towerMap (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (K : ∀ j, (T.level j).2.V.IdealSheafData) (L : ℕ)
    (hT : ∀ j < L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (T.ν j) (K j)) (j : ℕ) (M : (T.level j).2.V.IdealSheafData) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor M) :
    ∀ (k : ℕ) (h : j ≤ k), k ≤ L → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (M.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T k j h)) := by
  intro k
  induction k with
  | zero =>
    intro h _
    obtain rfl : j = 0 := by omega
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self, Scheme.IdealSheafData.comap_id]
    exact hM
  | succ k ih =>
    intro h hkL
    rcases Nat.lt_or_ge k j with hk | hk
    · obtain rfl : j = k + 1 := by omega
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_self, Scheme.IdealSheafData.comap_id]
      exact hM
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.towerMap_succ T k j hk h, Scheme.IdealSheafData.comap_comp]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isEffectiveCartier_comap_normalizedBlowup (hT k (by omega)) (ih hk (by omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_centre_comap (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (K : ∀ j, (T.level j).2.V.IdealSheafData) (L : ℕ)
    (hT : ∀ j < L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (T.ν j) (K j)) (j k : ℕ) (hj : j < k) (hk : k ≤ L) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((K j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T k j hj.le)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.towerMap_split T j k hj.le hj, Scheme.IdealSheafData.comap_comp]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_comap_towerMap T K L hT (j + 1) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup (hT j (by omega))) k hj hk

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.boundary_support_subset {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) :
    (X.π.support : Set X.V) ⊆ X.Tm.support := by
  intro x hx
  obtain ⟨U, hxU⟩ := _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem x
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hxU] at hx ⊢
  rw [Scheme.mem_zeroLocus_iff] at hx ⊢
  intro f hf hxf
  have hr : 0 < X.r0 := by have := X.r0_ge; omega
  have h1 : f ^ X.r0 ∈ X.π.ideal U := by
    rw [← X.Tm_pow U]
    exact Ideal.pow_mem_pow hf _
  refine hx _ h1 ?_
  rw [Scheme.basicOpen_pow _ _ hr]
  exact hxf

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.TowerCartierComaps
