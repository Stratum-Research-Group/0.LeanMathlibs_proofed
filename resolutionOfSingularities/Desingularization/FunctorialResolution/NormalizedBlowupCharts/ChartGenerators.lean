import Desingularization.FunctorialResolution.NormalizedBlowupCharts.ProductGenerators
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

lemma isUnit_algebraMap_of_mem_nonZeroDivisors {x : A} (hx : x ∈ nonZeroDivisors A) : IsUnit (algebraMap A K x) := by
  exact IsLocalization.map_units K (⟨x, hx⟩ : nonZeroDivisors A)

theorem chart_data_of_product_generators {n r t M mc : ℕ} (𝔞 IS : Ideal A) (a : Fin r → A) (s : Fin t → A)
    (ha : Ideal.span (Set.range a) = 𝔞) (hs : Ideal.span (Set.range s) = IS)
    (han : ∀ k, a k ∈ nonZeroDivisors A) (hsn : ∀ k, s k ∈ nonZeroDivisors A)
    (e : ((Fin (n + 1) → Fin r) × (Fin M → Fin t)) ≃ Fin mc) (cc : Fin mc → A)
    (hcc : ∀ j, cc j = productGenerator a s (e.symm j)) (i : Fin mc) :
    ∃ (f : A) (z : K), f ∈ 𝔞 ∧ f ∈ nonZeroDivisors A ∧
      (∀ x ∈ 𝔞, ∃ y ∈ blowupChart K cc i, y * algebraMap A K f = algebraMap A K x) ∧
      z ∈ Algebra.adjoin A (ratioSet K 𝔞 f) ∧
      (∀ j, algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i)) * z ∈
        Algebra.adjoin A (ratioSet K 𝔞 f)) ∧
      ∀ x ∈ IS ^ M, ∃ y ∈ blowupChart K cc i, y * z = algebraMap A K x := by
  obtain ⟨α, β, hq⟩ : ∃ α β, e.symm i = (α, β) := ⟨(e.symm i).1, (e.symm i).2, rfl⟩
  have hcin : cc i ∈ nonZeroDivisors A := by
    rw [hcc]; exact productGenerator_mem_nonZeroDivisors a s han hsn _
  have hfu : IsUnit (algebraMap A K (a (α 0))) := isUnit_algebraMap_of_mem_nonZeroDivisors (han _)
  have hciu : IsUnit (algebraMap A K (cc i)) := isUnit_algebraMap_of_mem_nonZeroDivisors hcin
  obtain ⟨w, hw⟩ : ∃ w : K, w = Ring.inverse (algebraMap A K (a (α 0))) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : K, v = Ring.inverse (algebraMap A K (cc i)) := ⟨_, rfl⟩
  obtain ⟨Pk, hPk⟩ : ∃ x : K, x = ∏ k : Fin n, algebraMap A K (a (α k.succ)) := ⟨_, rfl⟩
  obtain ⟨Sk, hSk⟩ : ∃ x : K, x = ∏ k : Fin M, algebraMap A K (s (β k)) := ⟨_, rfl⟩
  have h1 : algebraMap A K (a (α 0)) * w = 1 := by rw [hw]; exact Ring.mul_inverse_cancel _ hfu
  have hval : ∀ q : (Fin (n + 1) → Fin r) × (Fin M → Fin t), algebraMap A K (cc (e q)) =
      (∏ k : Fin (n + 1), algebraMap A K (a (q.1 k))) * ∏ k : Fin M, algebraMap A K (s (q.2 k)) := by
    intro q
    rw [hcc, Equiv.symm_apply_apply]
    unfold productGenerator
    rw [map_mul, map_prod, map_prod]
  have hcci : algebraMap A K (cc i) = algebraMap A K (a (α 0)) * Pk * Sk := by
    have hi := hval (e.symm i)
    rw [Equiv.apply_symm_apply, hq] at hi
    rw [hi]
    simp only [hPk, hSk, Fin.prod_univ_succ, mul_assoc]
  have hv1 : algebraMap A K (a (α 0)) * Pk * Sk * v = 1 := by
    rw [← hcci, hv]; exact Ring.mul_inverse_cancel _ hciu
  have hkey : v * Pk * Sk = w := by
    linear_combination (-(v * Pk * Sk)) * h1 + w * hv1
  refine ⟨a (α 0), Pk * w ^ n * Sk, ?_, han _, ?_, ?_, ?_, ?_⟩
  · rw [← ha]; exact Ideal.subset_span ⟨_, rfl⟩
  · have hle : 𝔞 ≤ denominatorIdeal (blowupChart K cc i) (algebraMap A K (a (α 0))) := by
      rw [← ha, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, mem_denominatorIdeal]
      refine ⟨algebraMap A K (cc (e ((Fin.cons k (fun m => α m.succ) : Fin (n + 1) → Fin r), β))) *
        Ring.inverse (algebraMap A K (cc i)), ratio_mem_blowupChart cc i _, ?_⟩
      rw [← hv, hval]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← hPk, ← hSk]
      linear_combination (algebraMap A K (a k) * algebraMap A K (a (α 0))) * hkey + algebraMap A K (a k) * h1
    intro x hx
    exact mem_denominatorIdeal.mp (hle hx)
  · have hz : Pk * w ^ n * Sk = (∏ k : Fin n, (algebraMap A K (a (α k.succ)) * w)) * Sk := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hPk]
    rw [hz]
    refine Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun k _ => ?_) ?_
    · apply Algebra.subset_adjoin
      simp only [ratioSet, Set.mem_ofPred_eq]
      exact ⟨a (α k.succ), by rw [← ha]; exact Ideal.subset_span ⟨_, rfl⟩,
        by linear_combination algebraMap A K (a (α k.succ)) * h1⟩
    · rw [hSk]; exact Subalgebra.prod_mem _ fun k _ => Subalgebra.algebraMap_mem _ _
  · intro j
    obtain ⟨α', β', hq'⟩ : ∃ α' β', e.symm j = (α', β') := ⟨(e.symm j).1, (e.symm j).2, rfl⟩
    have hj := hval (e.symm j)
    rw [Equiv.apply_symm_apply, hq'] at hj
    have heq : algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i)) * (Pk * w ^ n * Sk) =
        (∏ k : Fin (n + 1), (algebraMap A K (a (α' k)) * w)) * ∏ k : Fin M, algebraMap A K (s (β' k)) := by
      rw [← hv, hj, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      linear_combination ((∏ k : Fin (n + 1), algebraMap A K (a (α' k))) *
        (∏ k : Fin M, algebraMap A K (s (β' k))) * w ^ n) * hkey
    rw [heq]
    refine Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun k _ => ?_)
      (Subalgebra.prod_mem _ fun k _ => Subalgebra.algebraMap_mem _ _)
    apply Algebra.subset_adjoin
    simp only [ratioSet, Set.mem_ofPred_eq]
    exact ⟨a (α' k), by rw [← ha]; exact Ideal.subset_span ⟨_, rfl⟩,
      by linear_combination algebraMap A K (a (α' k)) * h1⟩
  · have hle : IS ^ M ≤ denominatorIdeal (blowupChart K cc i) (Pk * w ^ n * Sk) := by
      rw [← hs, ← span_range_prod_eq_pow, Ideal.span_le]
      rintro _ ⟨β', rfl⟩
      rw [SetLike.mem_coe, mem_denominatorIdeal]
      refine ⟨algebraMap A K (cc (e ((fun _ => α 0), β'))) * Ring.inverse (algebraMap A K (cc i)),
        ratio_mem_blowupChart cc i _, ?_⟩
      rw [← hv, hval]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_prod]
      have hpow : algebraMap A K (a (α 0)) ^ (n + 1) * w ^ (n + 1) = 1 := by
        rw [← mul_pow, h1, one_pow]
      linear_combination (algebraMap A K (a (α 0)) ^ (n + 1) * (∏ k : Fin M, algebraMap A K (s (β' k))) *
        w ^ n) * hkey + (∏ k : Fin M, algebraMap A K (s (β' k))) * hpow
    intro x hx
    exact mem_denominatorIdeal.mp (hle hx)

end

theorem exists_chart_generators : ExistsChartGenerators := by
  unfold ExistsChartGenerators
  intro A K _ _ _ _ _ _ 𝔞 IS ea eb hea heb h𝔞 hIS
  obtain ⟨x, hx𝔞, hxn⟩ := h𝔞
  obtain ⟨y, hyI, hyn⟩ := hIS
  obtain ⟨r, a, ha, han⟩ := exists_nonZeroDivisor_generators 𝔞 hx𝔞 hxn
  obtain ⟨t, s, hs, hsn⟩ := exists_nonZeroDivisor_generators IS hyI hyn
  obtain ⟨n, hn⟩ : ∃ n, 2 * ea = n + 1 := ⟨2 * ea - 1, by omega⟩
  let e := Fintype.equivFin ((Fin (n + 1) → Fin r) × (Fin (2 * eb + 1) → Fin t))
  refine ⟨_, fun j => productGenerator a s (e.symm j), ?_,
    fun j => productGenerator_mem_nonZeroDivisors a s han hsn _, fun i => ?_⟩
  · have hr : Set.range (fun j => productGenerator a s (e.symm j)) = Set.range (productGenerator a s) :=
      e.symm.surjective.range_comp (productGenerator a s)
    rw [hr, span_range_productGenerator, ha, hs, ← hn]
    ring
  · obtain ⟨f, z, hf, hfn, h3, h4, h5, h6⟩ :=
      chart_data_of_product_generators (K := K) 𝔞 IS a s ha hs han hsn e _ (fun j => rfl) i
    refine ⟨f, z, hf, hfn, h3, h4, h5, 2 * eb + 1, by omega, fun x hx => ?_⟩
    obtain ⟨y, hy, hyz⟩ := h6 (x ^ (2 * eb + 1)) (Ideal.pow_mem_pow hx _)
    exact ⟨y, hy, by rw [hyz, map_pow]⟩

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
