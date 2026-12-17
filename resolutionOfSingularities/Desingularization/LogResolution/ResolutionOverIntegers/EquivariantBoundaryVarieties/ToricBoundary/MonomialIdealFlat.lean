import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace

theorem mem_map_of_algebraMap_mul_mem_map_of_flat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (I J : Ideal A) (a : A) (hJ : ∀ c, a * c ∈ I → c ∈ J) (b : B)
    (h : algebraMap A B a * b ∈ I.map (algebraMap A B)) : b ∈ J.map (algebraMap A B) := by
  classical
  rw [Ideal.map, Submodule.mem_span_set'] at h
  obtain ⟨n, c, g, hg⟩ := h
  have hgI : ∀ i, ∃ u ∈ I, algebraMap A B u = (g i : B) := fun i => (g i).2
  choose u hu hu' using hgI
  let f : Option (Fin n) → A := fun o => Option.elim o a (fun i => - u i)
  let x : Option (Fin n) → B := fun o => Option.elim o b (fun i => c i)
  have hrel : ∑ o, f o • x o = 0 := by
    rw [Fintype.sum_option]
    simp only [f, x, Option.elim, Algebra.smul_def, map_neg, neg_mul]
    rw [Finset.sum_neg_distrib, ← hg]
    simp only [smul_eq_mul, hu']
    rw [← sub_eq_add_neg, sub_eq_zero]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  obtain ⟨k, a', y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B) (f := f) (x := x) (by exact hrel)
  have hb : b = ∑ j, a' none j • y j := hx none
  rw [hb]
  refine Ideal.sum_mem _ (fun j _ => ?_)
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hJ _ ?_))
  have := hf j
  rw [Fintype.sum_option] at this
  simp only [f, Option.elim, neg_mul, Finset.sum_neg_distrib] at this
  have h2 : a * a' none j = ∑ i, u i * a' (some i) j := by linear_combination this
  rw [h2]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hu i))

theorem map_inf_map_of_flat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (I J : Ideal A) : I.map (algebraMap A B) ⊓ J.map (algebraMap A B) = (I ⊓ J).map (algebraMap A B) := by
  classical
  refine le_antisymm ?_ (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right))
  intro b hb
  obtain ⟨h1, h2⟩ := Ideal.mem_inf.mp hb
  rw [Ideal.map, Submodule.mem_span_set'] at h1 h2
  obtain ⟨n, c, g, hg⟩ := h1
  obtain ⟨m, d, g', hg'⟩ := h2
  have hgI : ∀ i, ∃ u ∈ I, algebraMap A B u = (g i : B) := fun i => (g i).2
  have hgJ : ∀ i, ∃ u ∈ J, algebraMap A B u = (g' i : B) := fun i => (g' i).2
  choose u hu hu' using hgI
  choose w hw hw' using hgJ
  let f : Fin n ⊕ Fin m → A := fun o => Sum.elim (fun i => u i) (fun l => - w l) o
  let x : Fin n ⊕ Fin m → B := fun o => Sum.elim (fun i => c i) (fun l => d l) o
  have hrel : ∑ o, f o • x o = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [f, x, Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, map_neg, neg_mul]
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
    have e1 : ∑ i, algebraMap A B (u i) * c i = b := by
      rw [← hg]; exact Finset.sum_congr rfl (fun i _ => by rw [hu', smul_eq_mul, mul_comm])
    have e2 : ∑ i, algebraMap A B (w i) * d i = b := by
      rw [← hg']; exact Finset.sum_congr rfl (fun i _ => by rw [hw', smul_eq_mul, mul_comm])
    rw [e1, e2]
  obtain ⟨k, a', y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B) (f := f) (x := x) (by exact hrel)
  have ht : ∀ j, ∑ i, u i * a' (Sum.inl i) j = ∑ l, w l * a' (Sum.inr l) j := by
    intro j
    have := hf j
    rw [Fintype.sum_sum_type] at this
    simp only [f, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at this
    linear_combination this
  have hb : b = ∑ j, algebraMap A B (∑ i, u i * a' (Sum.inl i) j) * y j := by
    have hc : ∀ i, c i = ∑ j, a' (Sum.inl i) j • y j := fun i => hx (Sum.inl i)
    rw [← hg]
    simp only [smul_eq_mul, ← hu', hc, Algebra.smul_def, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [hb]
  refine Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ⟨?_, ?_⟩))
  · exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hu i))
  · rw [ht j]; exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hw i))

section
universe u
variable (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))

theorem isMonoidIdeal_shift {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (q : Q) :
    IsMonoidIdeal Q {b | b ∈ Q ∧ (q : Fin r → ℤ) + b ∈ E} :=
  ⟨fun _ hb => hb.1, fun a ha b hb => ⟨Q.add_mem ha.1 hb, by rw [← add_assoc]; exact hE.2 _ ha.2 b hb⟩⟩

theorem isMonoidIdeal_inter {E E' : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (hE' : IsMonoidIdeal Q E') :
    IsMonoidIdeal Q (E ∩ E') :=
  ⟨fun _ h => hE.1 h.1, fun a ha b hb => ⟨hE.2 a ha.1 b hb, hE'.2 a ha.2 b hb⟩⟩

theorem isMonoidIdeal_union {E E' : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (hE' : IsMonoidIdeal Q E') :
    IsMonoidIdeal Q (E ∪ E') :=
  ⟨Set.union_subset hE.1 hE'.1, fun a ha b hb => ha.elim (fun h => Or.inl (hE.2 a h b hb))
    (fun h => Or.inr (hE'.2 a h b hb))⟩

theorem mem_monomialIdeal_iff_support {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (x : (AddMonoidAlgebra k Q)) :
    x ∈ monomialIdeal k Q (AddMonoidAlgebra k Q) E ↔ ∀ m ∈ x.coeff.support, (m : Fin r → ℤ) ∈ E := by
  have hs : monomialIdeal k Q (AddMonoidAlgebra k Q) E = Ideal.span (AddMonoidAlgebra.of' k Q '' {q : Q | (q : Fin r → ℤ) ∈ E}) := by
    unfold monomialIdeal; congr 1; ext t; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  rw [hs, AddMonoidAlgebra.mem_ideal_span_of'_image]
  constructor
  · intro h m hm
    obtain ⟨m', hm', d, rfl⟩ := h m hm
    have := hE.2 _ hm' d d.2
    simpa [add_comm] using this
  · intro h m hm
    exact ⟨m, h m hm, 0, by simp⟩

section
variable {T : Type u} [CommRing T] [Algebra (AddMonoidAlgebra k Q) T]

theorem monomialIdeal_eq_map (E : Set (Fin r → ℤ)) : monomialIdeal k Q T E = (monomialIdeal k Q (AddMonoidAlgebra k Q) E).map (algebraMap (AddMonoidAlgebra k Q) T) := by
  unfold monomialIdeal; rw [Ideal.map_span]; congr 1; ext t; constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩

theorem monomialIdeal_mono {E E' : Set (Fin r → ℤ)} (h : E ⊆ E') : monomialIdeal k Q T E ≤ monomialIdeal k Q T E' :=
  Ideal.span_mono (by rintro t ⟨q, hq, rfl⟩; exact ⟨q, h hq, rfl⟩)

theorem monomialIdeal_union (E E' : Set (Fin r → ℤ)) : monomialIdeal k Q T (E ∪ E') = monomialIdeal k Q T E ⊔ monomialIdeal k Q T E' := by
  unfold monomialIdeal; rw [← Ideal.span_union]; congr 1; ext t; constructor
  · rintro ⟨q, hq | hq, rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨q, Or.inl hq, rfl⟩
    · exact ⟨q, Or.inr hq, rfl⟩

theorem monomial_mem_monomialIdeal {E : Set (Fin r → ℤ)} (q : Q) (h : (q : Fin r → ℤ) ∈ E) : monomial k Q T q ∈ monomialIdeal k Q T E :=
  Ideal.subset_span ⟨q, h, rfl⟩

theorem monomial_mul (q q' : Q) : monomial k Q T q * monomial k Q T q' = monomial k Q T (q + q') := by
  unfold monomial; rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem monomial_zero : monomial k Q T 0 = 1 := by
  unfold monomial; rw [← AddMonoidAlgebra.one_def, map_one]

theorem mem_monomialIdeal_shift_of_monomial_mul_mem_addMonoidAlgebra {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (q : Q) (x : (AddMonoidAlgebra k Q))
    (h : monomial k Q (AddMonoidAlgebra k Q) q * x ∈ monomialIdeal k Q (AddMonoidAlgebra k Q) E) : x ∈ monomialIdeal k Q (AddMonoidAlgebra k Q) {b | b ∈ Q ∧ (q : Fin r → ℤ) + b ∈ E} := by
  rw [mem_monomialIdeal_iff_support k Q (isMonoidIdeal_shift Q hE q)]
  rw [mem_monomialIdeal_iff_support k Q hE] at h
  intro m hm
  refine ⟨m.2, ?_⟩
  have h1 : (monomial k Q (AddMonoidAlgebra k Q) q * x).coeff (q + m) = x.coeff m := by
    show (AddMonoidAlgebra.single q (1:k) * x).coeff (q + m) = _
    rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul]
  have := h (q + m) (by rw [Finsupp.mem_support_iff, h1]; exact Finsupp.mem_support_iff.mp hm)
  simpa using this

theorem monomialIdeal_inf_le_addMonoidAlgebra {E E' : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (hE' : IsMonoidIdeal Q E') :
    monomialIdeal k Q (AddMonoidAlgebra k Q) E ⊓ monomialIdeal k Q (AddMonoidAlgebra k Q) E' ≤ monomialIdeal k Q (AddMonoidAlgebra k Q) (E ∩ E') := by
  intro x hx
  obtain ⟨h1, h2⟩ := Ideal.mem_inf.mp hx
  rw [mem_monomialIdeal_iff_support k Q hE] at h1
  rw [mem_monomialIdeal_iff_support k Q hE'] at h2
  rw [mem_monomialIdeal_iff_support k Q (isMonoidIdeal_inter Q hE hE')]
  exact fun m hm => ⟨h1 m hm, h2 m hm⟩

theorem mem_monomialIdeal_shift_of_monomial_mul_mem_of_flat [Module.Flat (AddMonoidAlgebra k Q) T] {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) (q : Q) (x : T)
    (h : monomial k Q T q * x ∈ monomialIdeal k Q T E) : x ∈ monomialIdeal k Q T {b | b ∈ Q ∧ (q : Fin r → ℤ) + b ∈ E} := by
  rw [monomialIdeal_eq_map k Q (T := T)] at h ⊢
  exact mem_map_of_algebraMap_mul_mem_map_of_flat _ _ (monomial k Q (AddMonoidAlgebra k Q) q) (mem_monomialIdeal_shift_of_monomial_mul_mem_addMonoidAlgebra k Q hE q) x h

theorem monomialIdeal_inf [Module.Flat (AddMonoidAlgebra k Q) T] {E E' : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E)
    (hE' : IsMonoidIdeal Q E') : monomialIdeal k Q T E ⊓ monomialIdeal k Q T E' = monomialIdeal k Q T (E ∩ E') := by
  rw [monomialIdeal_eq_map k Q (T := T) E, monomialIdeal_eq_map k Q (T := T) E', monomialIdeal_eq_map k Q (T := T) (E ∩ E'), map_inf_map_of_flat]
  exact le_antisymm (Ideal.map_mono (monomialIdeal_inf_le_addMonoidAlgebra k Q hE hE'))
    (Ideal.map_mono (le_inf (monomialIdeal_mono k Q Set.inter_subset_left) (monomialIdeal_mono k Q Set.inter_subset_right)))

end
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
