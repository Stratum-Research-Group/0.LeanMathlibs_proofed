import Mathlib
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A : Type u} [CommRing A]

lemma mem_nonZeroDivisors_of_notMem_minimalPrimes [IsReduced A] (t : A) (ht : ∀ p ∈ minimalPrimes A, t ∉ p) : t ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right]
  intro s hs
  have hrad : s ∈ (⊥ : Ideal A).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.mpr fun p hp => ?_
    have hst : s * t ∈ p := by rw [hs]; exact p.zero_mem
    exact ((hp.1.1.mem_or_mem hst).resolve_right (ht p hp))
  exact (mem_nilradical.mp hrad).eq_zero

lemma exists_add_mul_mem_nonZeroDivisors [IsReduced A] [IsNoetherianRing A] (y x : A) (hx : x ∈ nonZeroDivisors A) :
    ∃ l : A, y + l * x ∈ nonZeroDivisors A := by
  classical
  have hxp : ∀ p ∈ minimalPrimes A, x ∉ p := fun p hp hxp =>
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hxp hx
  set P : Finset (Ideal A) := (minimalPrimes.finite_of_isNoetherianRing A).toFinset with hPdef
  have hmemP : ∀ p, p ∈ P ↔ p ∈ minimalPrimes A := fun p => Set.Finite.mem_toFinset _
  set S := P.filter (fun p => y ∈ p)
  set T := P.filter (fun p => y ∉ p)
  set J : Ideal A := T.inf id
  have hnot : ¬ ((J : Set A) ⊆ ⋃ p ∈ (S : Set (Ideal A)), ((id p : Ideal A) : Set A)) := by
    rw [Ideal.subset_union_prime (f := id) ⊥ ⊥ (fun p hp _ _ =>
      ((hmemP p).mp (Finset.mem_filter.mp hp).1).1.1)]
    rintro ⟨p, hpS, hJp⟩
    obtain ⟨hpP, hyp⟩ := Finset.mem_filter.mp hpS
    have hpmin := (hmemP p).mp hpP
    obtain ⟨q, hqT, hqp⟩ := (Ideal.IsPrime.inf_le' hpmin.1.1).mp hJp
    obtain ⟨hqP, hyq⟩ := Finset.mem_filter.mp hqT
    have hqmin := (hmemP q).mp hqP
    exact hyq (hpmin.2 ⟨hqmin.1.1, bot_le⟩ hqp hyp)
  obtain ⟨l, hlJ, hlS⟩ := Set.not_subset.mp hnot
  refine ⟨l, mem_nonZeroDivisors_of_notMem_minimalPrimes _ fun p hp hmem => ?_⟩
  have hpP : p ∈ P := (hmemP p).mpr hp
  by_cases hyp : y ∈ p
  · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpP, hyp⟩
    have hlx : l * x ∈ p := by
      have := p.sub_mem hmem hyp
      simpa using this
    rcases hp.1.1.mem_or_mem hlx with hl | hx'
    · exact hlS (Set.mem_biUnion (x := p) (by simpa using hpS) hl)
    · exact hxp p hp hx'
  · have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hpP, hyp⟩
    have hlp : l ∈ p := (Finset.inf_le (f := id) hpT) hlJ
    have := p.sub_mem hmem (p.mul_mem_right x hlp)
    exact hyp (by simpa using this)

theorem exists_nonZeroDivisor_generators [IsReduced A] [IsNoetherianRing A] (I : Ideal A) {x : A} (hxI : x ∈ I)
    (hx : x ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (g : Fin n → A), Ideal.span (Set.range g) = I ∧ ∀ i, g i ∈ nonZeroDivisors A := by
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  choose l hl using fun j => exists_add_mul_mem_nonZeroDivisors (s j) x hx
  have hsI : ∀ j, s j ∈ I := fun j => hs ▸ Submodule.subset_span (Set.mem_range_self j)
  refine ⟨m + 1, Fin.cons x (fun j => s j + l j * x), le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hxI
    · simpa using I.add_mem (hsI j) (I.mul_mem_left (l j) hxI)
  · have hxmem : x ∈ Ideal.span (Set.range (Fin.cons x (fun j => s j + l j * x) : Fin (m + 1) → A)) :=
      Ideal.subset_span ⟨0, by simp⟩
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hj : s j + l j * x ∈ Ideal.span (Set.range (Fin.cons x (fun j => s j + l j * x) : Fin (m + 1) → A)) :=
      Ideal.subset_span ⟨j.succ, by simp⟩
    have := Ideal.sub_mem _ hj (Ideal.mul_mem_left _ (l j) hxmem)
    simpa using this
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using hl j

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
