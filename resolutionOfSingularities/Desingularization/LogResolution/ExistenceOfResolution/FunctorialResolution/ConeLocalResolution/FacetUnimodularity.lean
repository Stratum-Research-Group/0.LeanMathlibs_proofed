import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.FacetUnimodularity
section

open scoped Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_mem_lattice (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support ∈ c.dualLattice := by
  refine ⟨fun i hi => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hi], fun l _ => ⟨∑ i ∈ c.support, l i, ?_⟩⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  push_cast
  exact Finset.sum_congr rfl (fun i hi => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hi])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_mem_positive (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support ∈ c.positiveOrthant :=
  ⟨fun i hi => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hi], fun i => by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight; split_ifs <;> norm_num⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_of_facet_unimodular {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {j : ℕ} {R : Finset (ℕ → ℚ)} (hj : j ∈ c.support)
    (hU : (c.face (c.support.erase j)).IsUnimodularBasis R) {r : ℕ → ℚ} (hr : r ∈ R) :
    r ∈ c.dualLattice ∧ r ∈ c.positiveOrthant ∧ (∀ i ∉ c.support.erase j, r i = 0) := by
  have h := hU.2.1 hr
  have hsub : c.support.erase j ⊆ c.support := Finset.erase_subset j c.support
  have hP := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_face_positive_iff c hsub r).mp h.2
  exact ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_face_lattice_iff c hsub hP.2).mp h.1, hP.1, hP.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_not_mem_facet_cell {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {j : ℕ} {R : Finset (ℕ → ℚ)} (hj : j ∈ c.support)
    (hU : (c.face (c.support.erase j)).IsUnimodularBasis R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support ∉ R := by
  intro hw
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_of_facet_unimodular hj hU hw).2.2 j (Finset.notMem_erase j c.support)
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hj] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_not_mem_span_facet {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {j : ℕ} {R : Finset (ℕ → ℚ)} (hj : j ∈ c.support)
    (hU : (c.face (c.support.erase j)).IsUnimodularBasis R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support ∉ Submodule.span ℚ (↑R : Set (ℕ → ℚ)) := by
  intro hw
  have hle : Submodule.span ℚ (↑R : Set (ℕ → ℚ)) ≤ LinearMap.ker (LinearMap.proj j : (ℕ → ℚ) →ₗ[ℚ] ℚ) := by
    rw [Submodule.span_le]
    intro r hr
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_of_facet_unimodular hj hU hr).2.2 j (Finset.notMem_erase j c.support)
  have := hle hw
  simp only [LinearMap.mem_ker, LinearMap.proj_apply] at this
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hj] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.insert_unitWeight_isLatticeCell {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {j : ℕ} {R : Finset (ℕ → ℚ)} (hj : j ∈ c.support)
    (hU : (c.face (c.support.erase j)).IsUnimodularBasis R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c (insert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) R) ∧
      ∀ R' ⊆ insert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) R, (∃ k ∈ c.support, ∀ r ∈ R', r k = 0) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c R' := by
  have hwR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_not_mem_facet_cell hj hU
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hwR, hU.1]
    show (c.support.erase j).card + 1 = c.support.card
    rw [Finset.card_erase_of_mem hj]
    have := Finset.card_pos.mpr ⟨j, hj⟩
    omega
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_mem_lattice c, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_mem_positive c⟩
    · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_of_facet_unimodular hj hU hr
      exact ⟨this.1, this.2.1⟩
  · have h1 : LinearIndepOn ℚ id (↑R : Set (ℕ → ℚ)) := hU.2.2.1
    have h2 : LinearIndepOn ℚ id (↑(insert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) R) : Set (ℕ → ℚ)) := by
      rw [Finset.coe_insert]
      exact h1.id_insert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_not_mem_span_facet hj hU)
    exact h2
  · rintro R' hR' ⟨k, hk, hk0⟩
    have hw' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support ∉ R' := fun h => by have := hk0 _ h; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hk] at this
    have hR'R : R' ⊆ R := (Finset.subset_insert_iff_of_notMem hw').mp hR'
    have hNB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints (c.face (c.support.erase j)) R' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.generatesLatticePoints_subset hU.2.2.1 hU.2.2.2 hR'R
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.generatesLatticePoints_of_face c (Finset.erase_subset j c.support) (fun r hr => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_of_facet_unimodular hj hU (hR'R hr)).2.2) hNB

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.FacetUnimodularity
