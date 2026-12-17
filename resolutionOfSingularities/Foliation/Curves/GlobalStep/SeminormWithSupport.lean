import Foliation.Curves.GlobalStep.LocalStructureInduction
import Foliation.Compat.Regularity.RealValuationCenter

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep IsLocalRing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

open Classical in

noncomputable def ptOfResidueValuation (ξ : Subalgebra k K) [IsLocalRing ξ] (u : ResidueField ξ → ℝ) (h0 : ∀ z, 0 ≤ u z)
    (h1 : u 1 = 1) (hm : ∀ a b, u (a * b) = u a * u b) (ha : ∀ a b, u (a + b) ≤ max (u a) (u b))
    (hz : ∀ z, u z = 0 ↔ z = 0) (ht : ∀ c : k, u (residue ξ (algebraMap k ξ c)) ≤ 1)
    (hU : ∀ x : ξ, IsUnitIn ξ (x : K) ↔ IsUnit x) : SeminormPoint k K where
  R := ξ
  v := fun x => if h : x ∈ ξ then u (residue ξ ⟨x, h⟩) else 0
  junk := fun _ hx => dif_neg hx
  nonneg := fun x => by
    by_cases h : x ∈ ξ
    · rw [dif_pos h]; exact h0 _
    · rw [dif_neg h]
  one := by
    rw [dif_pos ξ.one_mem]
    have : (⟨1, ξ.one_mem⟩ : ξ) = 1 := rfl
    rw [this, map_one, h1]
  mul := fun x hx y hy => by
    rw [dif_pos hx, dif_pos hy, dif_pos (ξ.mul_mem hx hy)]
    have : (⟨x * y, ξ.mul_mem hx hy⟩ : ξ) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul, hm]
  add := fun x hx y hy => by
    rw [dif_pos hx, dif_pos hy, dif_pos (ξ.add_mem hx hy)]
    have : (⟨x + y, ξ.add_mem hx hy⟩ : ξ) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add]
    exact ha _ _
  triv := fun c => by
    rw [dif_pos (ξ.algebraMap_mem c)]
    exact ht c
  supp := fun x hx => by
    rw [dif_pos hx, hz, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (hU ⟨x, hx⟩).symm

theorem ptOfResidueValuation_v (ξ : Subalgebra k K) [IsLocalRing ξ] (u : ResidueField ξ → ℝ) (h0 h1 hm ha hz ht hU) {x : K}
    (hx : x ∈ ξ) : (ptOfResidueValuation ξ u h0 h1 hm ha hz ht hU).v x = u (residue ξ ⟨x, hx⟩) := dif_pos hx

variable [Desingularization.PerfectBaseField k]

theorem exists_pt_centred_at_support {W : Model k K} (hW : IsNormalVariety W) {ξ : Subalgebra k K} (hξ : ξ ∈ W) :
    ∃ w : SeminormPoint k K, w.R = ξ ∧ w.HasCenter ξ := by
  classical
  have : IsLocalRing ξ := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 (FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW hξ)
  let u : ResidueField ξ → ℝ := fun z => if z = 0 then 0 else 1
  have h0 : ∀ z, 0 ≤ u z := fun z => by simp only [u]; split_ifs <;> norm_num
  have hle : ∀ z, u z ≤ 1 := fun z => by simp only [u]; split_ifs <;> norm_num
  have hz : ∀ z, u z = 0 ↔ z = 0 := fun z => by simp only [u]; split_ifs with h <;> simp [h]
  let w := ptOfResidueValuation ξ u h0 (by simp [u]) (fun a b => by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [u, ha, hb])
    (fun a b => by
      by_cases ha : a = 0
      · subst ha; simp only [zero_add]; exact le_max_right _ _
      · have : u a = 1 := by simp [u, ha]
        rw [this]; exact (hle _).trans (le_max_left _ _))
    hz (fun c => hle _) (fun x => (ChartProperties.subalgebraSpectrumProperties k).isU_iff x)
  refine ⟨w, rfl, le_rfl, fun f hf => ⟨?_, ?_⟩⟩
  · rw [ptOfResidueValuation_v ξ u _ _ _ _ _ _ _ hf]; exact hle _
  · rw [ptOfResidueValuation_v ξ u _ _ _ _ _ _ _ hf]
    constructor
    · intro hlt hU
      have hne : residue ξ ⟨f, hf⟩ ≠ 0 := by
        rw [Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]
        exact ((ChartProperties.subalgebraSpectrumProperties k).isU_iff ⟨f, hf⟩).1 hU
      have : u (residue ξ ⟨f, hf⟩) = 1 := by simp [u, hne]
      linarith
    · intro hn
      have h0' : residue ξ ⟨f, hf⟩ = 0 := by
        rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
        exact fun h => hn (((ChartProperties.subalgebraSpectrumProperties k).isU_iff ⟨f, hf⟩).2 h)
      have : u (residue ξ ⟨f, hf⟩) = 0 := by simp [u, h0']
      linarith

end

end Foliation.Curves.GlobalStep
