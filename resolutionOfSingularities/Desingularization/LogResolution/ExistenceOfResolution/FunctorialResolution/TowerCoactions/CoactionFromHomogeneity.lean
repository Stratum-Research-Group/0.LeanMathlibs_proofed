import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.CoactionFromHomogeneity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.trivialCoaction (X : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X := ⟨∅, fun _ => LaurentPolynomial.C⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.tower_map_succ {p : ℕ} [Fact p.Prime] {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (j : ℕ) :
    T.toBase (j + 1) = T.ν j ≫ T.toBase j := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.tower_coaction_of_homogeneity {p : ℕ} [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.NormalizedBlowupCarriesCoaction.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColoursAreHomogeneous.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerCentresAreHomogeneous.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionAlongTower.{u} p := by
  intro Tr hTr Er Y0 q s0 X0 f c hc hcu hcw hroom I hI L Θ D T J K hT
  have key : ∀ j ≤ L, ∃ cs : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (T.level k).2.V, cs 0 = c ∧
      (∀ k ≤ j, (cs k).IsAdmissible ∧ (cs k).IsWeightedOver Er q (T.toBase k ≫ f) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata (T.level k).2 (cs k)) ∧
      (∀ k < j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant (cs k) (cs (k + 1)) (T.ν k)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun k => match k with
        | 0 => c
        | _ + 1 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.trivialCoaction _, rfl, fun k hk => ?_, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      refine ⟨hc, ?_, hcw⟩
      show c.IsWeightedOver Er q (𝟙 _ ≫ f)
      rw [Category.id_comp]
      exact hcu
    | succ j ih =>
      intro hjL
      have hj : j < L := hjL
      obtain ⟨cs, hcs0, hg, hh⟩ := ih (Nat.le_of_lt hj)
      have hKj : (cs j).IsHomogeneousIdeal (K j) :=
        hK Tr hTr Er q s0 X0 f c hc hcu hcw hroom I hI L Θ D T J K hT cs j hj hcs0 hg hh
      obtain ⟨-, -, -, -, hNBl, -, hπ, hTm, -, -, -, -⟩ := hT j hj
      obtain ⟨hOKj, hUpj, hWj⟩ := hg j le_rfl
      obtain ⟨c', hOK', hHom', hUp', hCm'⟩ := hN (T.level j).2 (cs j) hOKj (K j) hKj (T.ν j) hNBl
      let cs' : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (T.level k).2.V := fun k =>
        if h : k = j + 1 then cast (congrArg (fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (T.level k).2.V) h.symm) c' else cs k
      have e1 : cs' (j + 1) = c' := by simp only [cs', dif_pos rfl]; rfl
      have e2 : ∀ k, k ≠ j + 1 → cs' k = cs k := fun k hk => by simp only [cs', dif_neg hk]
      refine ⟨cs', by rw [e2 0 (by omega)]; exact hcs0, fun k hk => ?_, fun k hk => ?_⟩
      · rcases Nat.lt_or_ge k (j + 1) with hlt | hge
        · rw [e2 k (by omega)]
          exact hg k (by omega)
        · obtain rfl : k = j + 1 := le_antisymm hk hge
          rw [e1]
          refine ⟨hOK', ?_, ?_, ?_, ?_⟩
          · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.tower_map_succ, Category.assoc]
            exact hUp' Er q _ hUpj
          · rw [hπ]
            exact hCm' _ hWj.1
          · rw [hTm]
            exact hCm' _ hWj.2.1
          · have hπ' : c'.IsHomogeneousIdeal (T.level (j + 1)).2.π := by
              rw [hπ]
              exact hCm' _ hWj.1
            exact hC (T.level (j + 1)).2 c' hOK' hπ'
      · rcases Nat.lt_or_ge k j with hlt | hge
        · rw [e2 k (by omega), e2 (k + 1) (by omega)]
          exact hh k hlt
        · obtain rfl : k = j := by omega
          rw [e2 k (by omega), e1]
          exact hHom'
  obtain ⟨cs, -, hg, -⟩ := key L le_rfl
  exact ⟨cs L, hg L le_rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.CoactionFromHomogeneity
