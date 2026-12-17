import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MinimalMonomialSupport
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalInSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
universe u

theorem exists_eq_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (h : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, a = q₁ - q₂ := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := h ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hx
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hy
    exact ⟨a₁ + b₁, Q.add_mem ha₁ hb₁, a₂ + b₂, Q.add_mem ha₂ hb₂, by abel⟩
  | neg x _ hx =>
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hx
    exact ⟨a₂, ha₂, a₁, ha₁, by abel⟩

theorem isInterior_of_le {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hQQ' : Q ≤ Q') {a₀ : Fin r → ℤ} (ha₀ : a₀ ∈ Q) (hord : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) :
    IsInterior Q' a₀ := by
  refine ⟨hQQ' ha₀, fun a _ => ?_⟩
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := exists_eq_sub_of_closure_eq_top hgen a
  obtain ⟨n, hn⟩ := hord q₁ hq₁
  refine ⟨n, ?_⟩
  have heq : n • a₀ - (q₁ - q₂) = (n • a₀ - q₁) + q₂ := by abel
  rw [heq]
  exact hQQ' (Q.add_mem hn hq₂)

theorem closure_eq_top_of_le {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hQQ' : Q ≤ Q') : AddSubgroup.closure (Q' : Set (Fin r → ℤ)) = ⊤ :=
  top_le_iff.1 (hgen ▸ AddSubgroup.closure_mono hQQ')

theorem fin_append_zero {α : Type*} {r : ℕ} (u : Fin r → α) (v : Fin 0 → α) : (Fin.append u v : Fin (r + 0) → α) = u := by
  funext i; rw [Fin.append_right_nil u v rfl]; rfl

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_mapToExtensionField_self (A : Subalgebra k K) : (mapToExtensionField (K' := K) A : Set K) = A := by
  ext x; simp [mapToExtensionField]

theorem units_map_algebraMap_self {r : ℕ} (e : Fin r → Kˣ) :
    (fun i => Units.map (algebraMap K K : K →* K) (e i)) = e := by
  funext i; ext; simp
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
