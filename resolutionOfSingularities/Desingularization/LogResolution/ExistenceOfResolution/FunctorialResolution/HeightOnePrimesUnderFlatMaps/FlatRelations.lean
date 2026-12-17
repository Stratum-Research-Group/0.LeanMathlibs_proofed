import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.KrullAndNormalityConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.FlatRelations
universe u

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_algebraMap_iff_sum (I : Ideal A) (y : B) :
    y ∈ I.map (algebraMap A B) ↔ ∃ (n : ℕ) (c : Fin n → B) (a : Fin n → A), (∀ k, a k ∈ I) ∧
      ∑ k, c k * algebraMap A B (a k) = y := by
  constructor
  · intro hy
    obtain ⟨n, c, g, hg⟩ := (Submodule.mem_span_set' (R := B) (M := B)).mp hy
    refine ⟨n, c, fun k => (g k).2.choose, fun k => (g k).2.choose_spec.1, ?_⟩
    rw [← hg]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(g k).2.choose_spec.2, smul_eq_mul]
  · rintro ⟨n, c, a, ha, rfl⟩
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ha k))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_of_flat_of_relation [Module.Flat A B] (J : Ideal A) (s r : A)
    (hJ : ∀ a c : A, s * a = r * c → a ∈ J) (y z : B)
    (h : algebraMap A B s * y = algebraMap A B r * z) : y ∈ J.map (algebraMap A B) := by
  have hrel : ∑ i : Fin 2, (![s, -r] i) • (![y, z] i) = 0 := by
    simp [Fin.sum_univ_two, Algebra.smul_def, h]
  obtain ⟨k, a, w, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B)
    (f := ![s, -r]) (x := ![y, z]) hrel
  have h0 : y = ∑ j, a 0 j • w j := by simpa using hx 0
  rw [h0]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hJ (a 0 j) (a 1 j) ?_))
  have := hf j
  simp [Fin.sum_univ_two] at this
  linear_combination this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.map_inf_le_map_inf_of_flat [Module.Flat A B] (I J : Ideal A) :
    I.map (algebraMap A B) ⊓ J.map (algebraMap A B) ≤ (I ⊓ J).map (algebraMap A B) := by
  rintro y ⟨hI, hJ⟩
  obtain ⟨n, u, i, hi, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_algebraMap_iff_sum I y).mp hI
  obtain ⟨m, w, j, hj, hw⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_algebraMap_iff_sum J _).mp hJ
  have hrel : ∑ q : Fin n ⊕ Fin m, (Sum.elim i (fun l => -j l) q) • (Sum.elim u w q) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, map_neg, neg_mul, Finset.sum_neg_distrib]
    have hw' : ∑ x, algebraMap A B (j x) * w x = ∑ a, algebraMap A B (i a) * u a := by
      simpa [mul_comm] using hw
    rw [hw']
    ring
  obtain ⟨k, a, yv, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B)
    (f := Sum.elim i (fun l => -j l)) (x := Sum.elim u w) hrel
  have hf' : ∀ t, ∑ l, i l * a (Sum.inl l) t = ∑ l, j l * a (Sum.inr l) t := by
    intro t
    have := hf t
    rw [Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at this
    linear_combination this
  have key : ∑ l, u l * algebraMap A B (i l) =
      ∑ t, yv t * algebraMap A B (∑ l, i l * a (Sum.inl l) t) := by
    have hu : ∀ l, u l = ∑ t, a (Sum.inl l) t • yv t := fun l => by simpa using hx (Sum.inl l)
    simp_rw [hu, Finset.sum_mul, map_sum, Finset.mul_sum, Algebra.smul_def, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring
  rw [key]
  refine Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ⟨?_, ?_⟩)
  · exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hi l)
  · rw [hf' t]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hj l)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.FlatRelations
