import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCellMultiplicity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCells
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarSubdivisionCover
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSubdivisionCompatibility
section

open scoped Classical

section

variable {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} {τ : Finset (ℕ → ℚ)}
  {a : (ℕ → ℚ) → ℚ} {ε : ℚ} {m : (ℕ → ℚ) × Finset (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.moved_mem_starSubdivision {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) (hτp : τ ⊆ p.2) {v : ℕ → ℚ} (hv : v ∈ τ) :
    (p.1 + ε • m p v, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_starSubdivision.mpr ⟨p, hp, Or.inr ⟨hτp, v, hv, rfl⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.mem_starSubdivision_of_not_subset {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) (hτp : ¬ τ ⊆ p.2) :
    p ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_starSubdivision.mpr ⟨p, hp, Or.inl ⟨hτp, rfl⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.dualForm_eq_zero_on_erase (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) (hτp : τ ⊆ p.2)
    {v : ℕ → ℚ} (hv : v ∈ τ) {t : ℕ → ℚ} (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (p.2.erase v)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (m p v) t = 0 := by
  obtain ⟨b, _, rfl⟩ := ht
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul]
  refine Finset.sum_eq_zero ?_
  intro x hx
  rw [S.dualForm_spec p hp hτp v hv x (Finset.mem_of_mem_erase hx), if_neg (Finset.ne_of_mem_erase hx), mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.isCompatibleResolution_starSubdivision (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m) := by
  have G := S.isCompatibleResolution
  have hray' : ∀ p ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m, ∀ q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m, ∀ r ∈ q.2,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r := fun p hp q hq r hr => (S.ray_le_starSubdivision p hp q hq r hr).1
  have hne : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m).Nonempty := by
    obtain ⟨p, hp, hτp⟩ := S.exists_cell_superset
    obtain ⟨v, hv⟩ := S.support_nonempty
    exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.moved_mem_starSubdivision hp hτp hv⟩
  refine ⟨hne, ?_, ?_, ?_, ?_, S.ray_le_starSubdivision, ?_⟩
  · intro p' hp'
    obtain ⟨p, hp, (⟨hτp, hpe⟩ | ⟨hτp, v, hv, hpe⟩)⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_starSubdivision.mp hp' <;> rw [hpe]
    · exact G.isCell p hp
    · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.isLatticeCell_starCell (G.isCell p hp) hτp S.weights_mem_Ioo hv S.weightedSum_mem_lattice S.weightedSum_mem_positive).1
  · intro p' hp'
    obtain ⟨p, hp, (⟨hτp, hpe⟩ | ⟨hτp, v, hv, hpe⟩)⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_starSubdivision.mp hp' <;> rw [hpe]
    · exact G.boundary_unimodular p hp
    · intro R' hR' ⟨j, hj, hz⟩
      have hwR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∉ R' := fun h => (S.weightedSum_coord_pos j hj).ne' (hz _ h)
      refine G.boundary_unimodular p hp R' (fun x hx => ?_) ⟨j, hj, hz⟩
      rcases Finset.mem_insert.mp (hR' hx) with h | h
      · exact absurd (h ▸ hx) hwR'
      · exact Finset.mem_of_mem_erase h
  · intro p' hp'
    obtain ⟨p, hp, (⟨hτp, hpe⟩ | ⟨hτp, v, hv, hpe⟩)⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_starSubdivision.mp hp' <;> rw [hpe]
    · exact G.linearForm_nonneg p hp
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · rw [S.linearForm_moved_weightedSum hp hτp hv]
        have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_nonneg_of_mem_positiveSpan (G.linearForm_nonneg p hp) (S.weightedSum_mem_positiveSpan_cell hτp)
        linarith [S.step_pos]
      · rw [S.linearForm_moved_erase hp hτp hv hr']
        exact G.linearForm_nonneg p hp r (Finset.mem_of_mem_erase hr')
  · intro t ht
    obtain ⟨p, hp, htp⟩ := G.covers t ht
    by_cases hτp : τ ⊆ p.2
    · obtain ⟨v, hv, htv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_mem_positiveSpan_starCell hτp (fun x hx => (S.weights_mem_Ioo x hx).1) S.support_nonempty
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_not_mem (G.isCell p hp) hτp (fun x hx => (S.weights_mem_Ioo x hx).2)) htp
      exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.moved_mem_starSubdivision hp hτp hv, htv⟩
    · exact ⟨p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.mem_starSubdivision_of_not_subset hp hτp, htp⟩
  · intro t ht hb
    have hray := fun p hp q hq r hr => (G.ray_compat p hp q hq r hr).1
    obtain ⟨p, hp, htp⟩ := G.covers t ht
    rw [← G.boundary_value t ht hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.inf'_linearForm_eq G.nonempty hray hp htp]
    by_cases hτp : τ ⊆ p.2
    · obtain ⟨v, hv, htv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_mem_positiveSpan_starCell hτp (fun x hx => (S.weights_mem_Ioo x hx).1) S.support_nonempty
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_not_mem (G.isCell p hp) hτp (fun x hx => (S.weights_mem_Ioo x hx).2)) htp
      obtain ⟨j, hj, htj⟩ := hb
      have hte := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_erase_of_coord_eq_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveCone_of_isCell (G.isCell p hp)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_not_mem (G.isCell p hp) hτp (fun x hx => (S.weights_mem_Ioo x hx).2))
        htv htj (S.weightedSum_coord_pos j hj)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.inf'_linearForm_eq hne hray' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.moved_mem_starSubdivision hp hτp hv) htv]
      dsimp only
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_add_smul, S.dualForm_eq_zero_on_erase hp hτp hv hte, mul_zero, add_zero]
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.inf'_linearForm_eq hne hray' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.mem_starSubdivision_of_not_subset hp hτp) htp

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSubdivisionCompatibility
