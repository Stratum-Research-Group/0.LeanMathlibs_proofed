import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.InitialTowerModels
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.tower_invariants_const {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) : ∀ j ≤ L, (T.level j).2.r0 = X0.r0 ∧ (T.level j).2.n = X0.n
  | 0, _ => ⟨rfl, rfl⟩
  | j + 1, hj => by
    obtain ⟨hr, hn⟩ := tower_invariants_const h j (Nat.le_of_succ_le hj)
    obtain ⟨-, -, -, -, -, -, -, -, h8, h9, -⟩ := h j (Nat.lt_of_succ_le hj)
    exact ⟨h8.trans hr, h9.trans hn⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.ringKrullDim_stalk_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f.base x)) :=
  (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.exists_coaction_of_initial_tower_model {p : ℕ} [Fact p.Prime] (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionOnInitialVariety.{u} p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionAlongTower.{u} p) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionTransfersToModel.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LastTowerStageCarriesCoaction.{u} p := by
  intro Tr κ E Er q t U hRH
  obtain ⟨hTr, -, -, hκ, -, -, hRun⟩ := id hRH
  obtain ⟨-, -, -, -, hX0r, hX0n, hT1, hι, hιD, -, -, -, hT2, -⟩ := hRun
  obtain ⟨c0, hc0, hc0u, hc0w, hc0I⟩ := h0 Tr κ E Er q t U hRH
  have hroom0 : ∃ n : ℕ, (∀ x : U.X0.V, ringKrullDim (U.X0.V.presheaf.stalk x) ≤ n) ∧ 2 * (n + 1) + 1 ≤ U.X0.r0 :=
    ⟨κ.nmax, fun x => hX0n ▸ U.X0.dim_le x, hX0r ▸ hκ.2.1⟩
  obtain ⟨cW, hcW, hcWu, hcWw⟩ := hT Tr hTr Er q 1 U.X0 U.e0 c0 hc0 hc0u hc0w hroom0 _ hc0I κ.L κ.Θ1 κ.D1 U.T1
    U.J1 U.K1 hT1
  obtain ⟨cV, hcV, hcVu, hcVw, hcVI⟩ := hV Tr κ E Er q t U hRH cW hcW hcWu hcWw
  obtain ⟨hrL, hnL⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.tower_invariants_const hT1 κ.L le_rfl
  have hroom1 : ∃ n : ℕ, (∀ x : U.firstOpen.V, ringKrullDim (U.firstOpen.V.presheaf.stalk x) ≤ n) ∧ 2 * (n + 1) + 1 ≤ U.firstOpen.r0 := by
    refine ⟨κ.nmax, fun x => ?_, ?_⟩
    · have := hι
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.ringKrullDim_stalk_of_isOpenImmersion U.ι x, ← hX0n, ← hnL]
      exact (U.T1.level κ.L).2.dim_le _
    · rw [hιD.2.2.1, hrL, hX0r]
      exact hκ.2.1
  obtain ⟨c2, hc2, hc2u, -⟩ := hT Tr hTr Er q _ U.firstOpen U.firstOpenToBase cV hcV hcVu hcVw hroom1 U.I2 hcVI κ.L' κ.Θ2 κ.D2 U.T2
    U.J2 U.K2 hT2
  exact ⟨c2, hc2, hc2u⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.InitialTowerModels
