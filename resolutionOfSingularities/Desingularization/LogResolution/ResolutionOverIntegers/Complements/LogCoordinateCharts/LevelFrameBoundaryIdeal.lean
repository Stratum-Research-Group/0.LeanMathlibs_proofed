import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousMapSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ : Type u} [CommRing Λ] {L : Type u} [Field L] [Algebra Λ L]

theorem mem_piece_zero_of_trivial_grading (G : TorusGrading Λ L 0) (z : L) : z ∈ G.pc 0 := by
  obtain ⟨a, ha, b, hb, _, rfl⟩ := G.frac z
  have h0 : ∀ l : Fin 0 → ℤ, l = 0 := fun l => Subsingleton.elim _ _
  have hs : (⨆ l, G.pc l) = G.pc 0 := by
    apply le_antisymm (iSup_le fun l => by rw [h0 l]) (le_iSup G.pc 0)
  rw [hs] at ha hb
  have := G.mul _ _ _ _ ha (G.inv _ _ hb)
  rwa [div_eq_mul_inv, show (0 : Fin 0 → ℤ) = 0 + -0 by simp]

theorem snoc_zero_zero {i : ℕ} : (Fin.snoc (0 : Fin i → ℤ) (0 : ℤ) : Fin (i + 1) → ℤ) = 0 := by
  funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem snoc_single_zero_eq_single_castSucc {i : ℕ} (b : Fin i) :
    (Fin.snoc (Pi.single b (1 : ℤ) : Fin i → ℤ) (0 : ℤ) : Fin (i + 1) → ℤ) = Pi.single b.castSucc 1 := by
  funext j; refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Pi.single_apply, (Fin.castSucc_lt_last b).ne']
  · simp [Pi.single_apply, Fin.castSucc_inj]

theorem snoc_zero_one_eq_single_last {i : ℕ} : (Fin.snoc (0 : Fin i → ℤ) (1 : ℤ) : Fin (i + 1) → ℤ) = Pi.single (Fin.last i) 1 := by
  funext j; refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp [Pi.single_apply, (Fin.castSucc_lt_last j).ne]

theorem isUnitIn_mul {R : Subalgebra Λ L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra Λ L} {a : L} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem spanIn_singleton_mul_of_isUnitIn {R : Subalgebra Λ L} {a v : L} (hv : IsUnitIn R v) : spanIn R {a * v} = spanIn R {a} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨v, hv.1⟩, by rw [mul_comm]; rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨v⁻¹, hv.2.2⟩, ?_⟩
    show v⁻¹ * (a * v) = a
    field_simp [hv.2.1]
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
