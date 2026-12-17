import Desingularization.SemistableReduction.LevelSubgroups.MonomialSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) (L : Subring P)

def combinationSubring : Subring P where
  carrier := {x | ∃ (ι : Type) (_ : Fintype ι) (c : ι → K') (g : ι → L), x = ∑ i, (c i : P) * g i}
  zero_mem' := ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp⟩
  one_mem' := ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨ι, _, c, g, rfl⟩ ⟨ι', _, c', g', rfl⟩
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim g g', by simp [Fintype.sum_sum_type]⟩
  neg_mem' := by
    rintro _ ⟨ι, _, c, g, rfl⟩
    exact ⟨ι, inferInstance, fun i => -c i, g, by simp [Finset.sum_neg_distrib, neg_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨ι, _, c, g, rfl⟩ ⟨ι', _, c', g', rfl⟩
    refine ⟨ι × ι', inferInstance, fun q => c q.1 * c' q.2, fun q => g q.1 * g' q.2, ?_⟩
    rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast; ring

lemma combinationSubring_eq_closure : combinationSubring K' L = Subring.closure ((K' : Set P) ∪ (L : Set P)) := by
  apply le_antisymm
  · rintro _ ⟨ι, _, c, g, rfl⟩
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _
      (Subring.subset_closure (Or.inl (c i).2)) (Subring.subset_closure (Or.inr (g i).2))
  · refine Subring.closure_le.2 fun x hx => ?_
    rcases hx with hx | hx
    · exact ⟨Unit, inferInstance, fun _ => ⟨x, hx⟩, fun _ => 1, by simp⟩
    · exact ⟨Unit, inferInstance, fun _ => 1, fun _ => ⟨x, hx⟩, by simp⟩

variable {K' L}
variable (d : K' →+* K')

def IsIsometricOnCombinations : Prop := ∀ (ι : Type) [Fintype ι] (c : ι → K') (g : ι → L),
  ‖∑ i, (d (c i) : P) * g i‖ = ‖∑ i, (c i : P) * g i‖

variable {d}

lemma sum_map_mul_eq_of_sum_mul_eq (hd : IsIsometricOnCombinations (L := L) d) {ι ι' : Type} [Fintype ι] [Fintype ι'] (c : ι → K') (g : ι → L)
    (c' : ι' → K') (g' : ι' → L) (h : ∑ i, (c i : P) * g i = ∑ i, (c' i : P) * g' i) :
    ∑ i, (d (c i) : P) * g i = ∑ i, (d (c' i) : P) * g' i := by
  have h0 := hd (ι ⊕ ι') (Sum.elim c (fun i => -c' i)) (Sum.elim g g')
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_neg, Subfield.coe_neg,
    neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, h, sub_self, norm_zero, norm_eq_zero] at h0
  exact sub_eq_zero.1 h0

open Classical in
noncomputable def mapCoeffsOnCombination (L : Subring P) (d : K' →+* K') (x : P) : P :=
  if h : ∃ y, ∃ (ι : Type) (_ : Fintype ι) (c : ι → K') (g : ι → L),
      x = ∑ i, (c i : P) * g i ∧ y = ∑ i, (d (c i) : P) * g i then h.choose else 0

lemma mapCoeffsOnCombination_sum_mul (hd : IsIsometricOnCombinations (L := L) d) {ι : Type} [Fintype ι] (c : ι → K') (g : ι → L) :
    mapCoeffsOnCombination L d (∑ i, (c i : P) * g i) = ∑ i, (d (c i) : P) * g i := by
  have h : ∃ y, ∃ (ι' : Type) (_ : Fintype ι') (c' : ι' → K') (g' : ι' → L),
      ∑ i, (c i : P) * g i = ∑ i, (c' i : P) * g' i ∧ y = ∑ i, (d (c' i) : P) * g' i :=
    ⟨_, ι, inferInstance, c, g, rfl, rfl⟩
  rw [mapCoeffsOnCombination, dif_pos h]
  obtain ⟨ι', _, c', g', h1, h2⟩ := h.choose_spec
  rw [h2]; exact (sum_map_mul_eq_of_sum_mul_eq hd c g c' g' h1).symm

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}
  {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d)
include hd

lemma mapCoeffsOnCombination_mem {x : P} (hx : x ∈ combinationSubring K' L) : mapCoeffsOnCombination L d x ∈ combinationSubring K' L := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  rw [mapCoeffsOnCombination_sum_mul hd]; exact ⟨ι, inferInstance, fun i => d (c i), g, rfl⟩

lemma mapCoeffsOnCombination_add {x y : P} (hx : x ∈ combinationSubring K' L) (hy : y ∈ combinationSubring K' L) :
    mapCoeffsOnCombination L d (x + y) = mapCoeffsOnCombination L d x + mapCoeffsOnCombination L d y := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  obtain ⟨ι', _, c', g', rfl⟩ := hy
  have e : ∑ i, (c i : P) * g i + ∑ i, (c' i : P) * g' i =
      ∑ i : ι ⊕ ι', ((Sum.elim c c' i : K') : P) * (Sum.elim g g' i : L) := by
    simp [Fintype.sum_sum_type]
  rw [e, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd]; simp [Fintype.sum_sum_type]

lemma mapCoeffsOnCombination_neg {x : P} (hx : x ∈ combinationSubring K' L) : mapCoeffsOnCombination L d (-x) = -mapCoeffsOnCombination L d x := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  have e : -∑ i, (c i : P) * g i = ∑ i, ((-c i : K') : P) * g i := by
    simp [Finset.sum_neg_distrib]
  rw [e, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd]; simp [Finset.sum_neg_distrib]

lemma mapCoeffsOnCombination_sub {x y : P} (hx : x ∈ combinationSubring K' L) (hy : y ∈ combinationSubring K' L) :
    mapCoeffsOnCombination L d (x - y) = mapCoeffsOnCombination L d x - mapCoeffsOnCombination L d y := by
  rw [sub_eq_add_neg, mapCoeffsOnCombination_add hd hx ((combinationSubring K' L).neg_mem hy), mapCoeffsOnCombination_neg hd hy, ← sub_eq_add_neg]

lemma mapCoeffsOnCombination_mul {x y : P} (hx : x ∈ combinationSubring K' L) (hy : y ∈ combinationSubring K' L) :
    mapCoeffsOnCombination L d (x * y) = mapCoeffsOnCombination L d x * mapCoeffsOnCombination L d y := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  obtain ⟨ι', _, c', g', rfl⟩ := hy
  have e : (∑ i, (c i : P) * g i) * ∑ i, (c' i : P) * g' i =
      ∑ q : ι × ι', ((c q.1 * c' q.2 : K') : P) * (g q.1 * g' q.2 : L) := by
    rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast; ring
  rw [e, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd, mapCoeffsOnCombination_sum_mul hd, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  simp only [map_mul]; push_cast; ring

lemma mapCoeffsOnCombination_coe_left (k : K') : mapCoeffsOnCombination L d (k : P) = d k := by
  have e : (k : P) = ∑ _i : Unit, (k : P) * ((1 : L) : P) := by simp
  rw [e, mapCoeffsOnCombination_sum_mul hd]; simp

lemma mapCoeffsOnCombination_coe_right (g : L) : mapCoeffsOnCombination L d (g : P) = g := by
  have e : (g : P) = ∑ _i : Unit, ((1 : K') : P) * (g : P) := by simp
  rw [e, mapCoeffsOnCombination_sum_mul hd]; simp

lemma mapCoeffsOnCombination_one : mapCoeffsOnCombination L d 1 = 1 := by simpa using mapCoeffsOnCombination_coe_left hd (1 : K')

lemma norm_mapCoeffsOnCombination {x : P} (hx : x ∈ combinationSubring K' L) : ‖mapCoeffsOnCombination L d x‖ = ‖x‖ := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  rw [mapCoeffsOnCombination_sum_mul hd]; exact hd ι c g

lemma mapCoeffsOnCombination_mapCoeffsOnCombination_of_inverse {d' : K' →+* K'} (hd' : IsIsometricOnCombinations (L := L) d') (hdd : ∀ k, d (d' k) = k) {x : P}
    (hx : x ∈ combinationSubring K' L) : mapCoeffsOnCombination L d (mapCoeffsOnCombination L d' x) = x := by
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  rw [mapCoeffsOnCombination_sum_mul hd', mapCoeffsOnCombination_sum_mul hd]; simp [hdd]

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
