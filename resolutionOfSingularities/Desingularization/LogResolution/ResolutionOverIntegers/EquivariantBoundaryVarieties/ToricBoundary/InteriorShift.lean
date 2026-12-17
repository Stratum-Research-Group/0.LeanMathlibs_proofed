import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquation
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

theorem exists_add_nsmul_mem_of_isInterior {n : ℕ} {Q : AddSubmonoid (Fin n → ℤ)} (hQ : IsToric Q) {α : Fin n → ℤ} (hα : IsInterior Q α)
    (w : Fin n → ℤ) : ∃ N : ℕ, w + N • α ∈ Q := by
  have hw : w ∈ AddSubgroup.closure (Q : Set (Fin n → ℤ)) := by
    rw [hQ.2.2]; exact AddSubgroup.mem_top w
  induction hw using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨0, by simpa using hx⟩
  | zero => exact ⟨0, by simpa using Q.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have h : x + y + (N + M) • α = (x + N • α) + (y + M • α) := by
      rw [add_nsmul]; abel
    rw [h]
    exact Q.add_mem hN hM
  | neg x _ hx =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨m, hm⟩ := hα.2 _ hN
    refine ⟨m, ?_⟩
    have h : -x + m • α = N • α + (m • α - (x + N • α)) := by abel
    rw [h]
    exact Q.add_mem (Q.nsmul_mem hα.1 N) hm

section
variable {r l : ℕ} {Q' : AddSubmonoid (Fin (r + l) → ℤ)} (hQ'T : IsToric Q') {α : Fin r → ℤ}
  (hα' : IsInterior Q' (Fin.append α 0))

noncomputable def interiorShiftMultiplicity (d : Fin l → ℤ) : ℕ :=
  Classical.choose (exists_add_nsmul_mem_of_isInterior hQ'T hα' (Fin.append (0 : Fin r → ℤ) d))

noncomputable def interiorShift (d : Fin l → ℤ) : Q' :=
  ⟨Fin.append (0 : Fin r → ℤ) d + interiorShiftMultiplicity hQ'T hα' d • Fin.append α 0,
    Classical.choose_spec (exists_add_nsmul_mem_of_isInterior hQ'T hα' (Fin.append (0 : Fin r → ℤ) d))⟩

theorem coe_interiorShift (d : Fin l → ℤ) :
    ((interiorShift hQ'T hα' d : Q') : Fin (r + l) → ℤ) = Fin.append (interiorShiftMultiplicity hQ'T hα' d • α) d := by
  show Fin.append (0 : Fin r → ℤ) d + interiorShiftMultiplicity hQ'T hα' d • Fin.append α 0 = _
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
end

theorem append_castAdd_natAdd {r l : ℕ} (q : Fin (r + l) → ℤ) :
    Fin.append (fun i => q (Fin.castAdd l i)) (fun j => q (Fin.natAdd r j)) = q := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
