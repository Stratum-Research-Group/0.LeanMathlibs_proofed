import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.InvarianceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.SupportBounds
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.support_subset_of_pow_le {X : Scheme.{u}} {π I : X.IdealSheafData} {M : ℕ}
    (h : ∀ U : X.affineOpens, π.ideal U ^ M ≤ I.ideal U) :
    (I.support : Set X) ⊆ π.support := by
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hx' := (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := I) (U := ⟨U, hU⟩) hxU).mp hx
  refine (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := π) (U := ⟨U, hU⟩) hxU).mpr ?_
  rw [Scheme.mem_zeroLocus_iff] at hx' ⊢
  intro f hf
  have hfM : f ^ M ∈ I.ideal ⟨U, hU⟩ := h _ (Ideal.pow_mem_pow hf M)
  have h1 := hx' _ hfM
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0
    rw [pow_zero, Scheme.basicOpen_one] at h1
    exact absurd hxU h1
  · rwa [Scheme.basicOpen_pow X f h0] at h1

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.boundary_eq_comap_of_isBlowupTower (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (I : X0.V.IdealSheafData)
    (L : ℕ) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (J K : ∀ j, (T.level j).2.V.IdealSheafData) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ j, j ≤ L → (T.level j).2.π = X0.π.comap (T.toBase j)
  | 0, _ => by
    show X0.π = X0.π.comap (𝟙 _)
    rw [Scheme.IdealSheafData.comap_id]
  | j + 1, hj => by
    obtain ⟨-, -, -, -, -, -, hπ, -⟩ := hT j (by omega)
    rw [hπ, boundary_eq_comap_of_isBlowupTower Tr T I L Θ D J K hT j (by omega)]
    show (X0.π.comap (T.toBase j)).comap (T.ν j) = X0.π.comap (T.ν j ≫ T.toBase j)
    rw [Scheme.IdealSheafData.comap_comp]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerComapIsEffectiveCartier_of_pow_eq (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerLastIdealNormEq.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.EffectiveCartierOfUntiltNormPowEq.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealBallStable.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p := by
  intro Tr hTr s0 X0 I M hM L Θ D T J K hT hL
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  obtain ⟨hD, hSB, hAdm, hWin, hNBl, -, hπ, -⟩ := hT L' (Nat.lt_succ_self _)
  have hBS := hB _ _ _ _ _ hSB
  have hZW := (hTr (T.level L').1).2
  obtain ⟨-, hCart, -, -⟩ := (hZW.2.2.1 (Θ L') (T.level L').2 (J L') (K L') hBS hAdm hWin).2.2 _ _ hNBl
  refine hP (T.level (L' + 1)).1 (T.level (L' + 1)).2 (I.comap (T.toBase (L' + 1))) ((J L').comap (T.ν L')) (D L') hD hCart
    ?_ ?_ ?_
  · intro x hx
    rw [hπ, Scheme.IdealSheafData.support_comap]
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hSB.2.1 hx
  · intro x hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.boundary_eq_comap_of_isBlowupTower Tr T I (L' + 1) Θ D J K hT (L' + 1) le_rfl, Scheme.IdealSheafData.support_comap]
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.support_subset_of_pow_le hM hx
  · intro O _ _ _ Vp hAC hF χ j hχ hj
    exact hN Tr hTr s0 X0 I M hM L' Θ D T J K hT hL O Vp hAC hF χ j hχ hj

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.SupportBounds
