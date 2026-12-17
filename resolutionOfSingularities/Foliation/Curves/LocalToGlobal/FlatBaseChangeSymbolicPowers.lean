import Mathlib

namespace Foliation.Curves.LocalToGlobal

open Module

def symbolicPower {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] (j : ℕ) : Ideal R :=
  Ideal.comap (algebraMap R (Localization.AtPrime p))
    (Ideal.map (algebraMap R (Localization.AtPrime p)) (p ^ j))

theorem mem_symbolicPower_iff {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] (j : ℕ) (x : R) :
    x ∈ symbolicPower p j ↔ ∃ s ∉ p, s * x ∈ p ^ j := by
  unfold symbolicPower
  rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff p.primeCompl]
  constructor
  · rintro ⟨⟨⟨i, hi⟩, ⟨s, hs⟩⟩, h⟩
    simp only at h
    rw [← map_mul] at h
    obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp h
    simp only at hc'
    refine ⟨c * s, ?_, ?_⟩
    · intro hcs
      rcases Ideal.IsPrime.mem_or_mem ‹_› hcs with h1 | h1
      · exact hc h1
      · exact hs h1
    · have e : c * s * x = c * i := by rw [← hc']; ring_nf
      rw [e]; exact Ideal.mul_mem_left _ _ hi
  · rintro ⟨s, hs, h⟩
    refine ⟨⟨⟨s * x, h⟩, ⟨s, hs⟩⟩, ?_⟩
    simp only [map_mul]
    ring_nf

section flat

variable {C C' : Type*} [CommRing C] [CommRing C'] [Algebra C C']

theorem exists_sum_of_mem_ideal_map (I : Ideal C) {y : C'} (hy : y ∈ I.map (algebraMap C C')) :
    ∃ (n : ℕ) (a : Fin n → C) (b : Fin n → C'), (∀ k, a k ∈ I) ∧
      y = ∑ k, algebraMap C C' (a k) * b k := by
  rw [Ideal.map, Submodule.mem_span_set'] at hy
  obtain ⟨n, c, g, hsum⟩ := hy
  choose a ha hga using fun k => (g k).2
  refine ⟨n, a, c, ha, ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hga k, smul_eq_mul, mul_comm]

theorem sum_mem_ideal_map (I : Ideal C) {n : ℕ} (a : Fin n → C) (b : Fin n → C') (ha : ∀ k, a k ∈ I) :
    ∑ k, algebraMap C C' (a k) * b k ∈ I.map (algebraMap C C') :=
  Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ha k))

variable [Module.Flat C C']

theorem mem_map_of_colon_of_flat (I J : Ideal C) (x : C) (hJ : ∀ c, x * c ∈ I → c ∈ J) (y : C')
    (h : algebraMap C C' x * y ∈ I.map (algebraMap C C')) : y ∈ J.map (algebraMap C C') := by
  obtain ⟨n, a, b, ha, hs⟩ := exists_sum_of_mem_ideal_map I h
  let F : Option (Fin n) → C := fun o => o.elim x (fun k => - a k)
  let X : Option (Fin n) → C' := fun o => o.elim y (fun k => b k)
  have hrel : ∑ o, F o • X o = 0 := by
    rw [Fintype.sum_option]
    simp only [F, X, Option.elim, Algebra.smul_def, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← hs]; ring_nf
  obtain ⟨k, al, z, hx, hal⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := C) (M := C') hrel
  rw [show y = X none from rfl, hx none]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hJ _ ?_))
  have h0 := hal j
  rw [Fintype.sum_option] at h0
  simp only [F, Option.elim, neg_mul, Finset.sum_neg_distrib] at h0
  have e : x * al none j = ∑ i, a i * al (some i) j := by linear_combination h0
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (ha i)

theorem comap_map_eq_of_flat_of_isPrime (p : Ideal C) [hp : p.IsPrime]
    (hP : p.map (algebraMap C C') ≠ ⊤) :
    (p.map (algebraMap C C')).comap (algebraMap C C') = p := by
  refine le_antisymm (fun s hs => ?_) Ideal.le_comap_map
  by_contra hsp
  apply hP
  rw [Ideal.eq_top_iff_one]
  have h1 : algebraMap C C' s * 1 ∈ p.map (algebraMap C C') := by
    rw [mul_one]; exact hs
  exact mem_map_of_colon_of_flat p p s (fun c hc => (hp.mem_or_mem hc).resolve_left hsp) 1 h1

theorem saturation_step_map_prime_mul (p N : Ideal C) [p.IsPrime] (hP : (p.map (algebraMap C C')).IsPrime)
    (t : C') (ht : t ∉ p.map (algebraMap C C')) :
    ∀ (n : ℕ) (a : Fin n → C) (b : Fin n → C'), (∀ k, a k ∈ N) →
      t * ∑ k, algebraMap C C' (a k) * b k ∈ (p * N).map (algebraMap C C') →
      ∃ s ∉ p, algebraMap C C' s * ∑ k, algebraMap C C' (a k) * b k ∈
        (p * N).map (algebraMap C C') := by
  have hp1 : (1 : C) ∉ p := fun h => (‹p.IsPrime›).ne_top ((Ideal.eq_top_iff_one _).mpr h)
  intro n
  induction n with
  | zero =>
    intro a b _ _
    exact ⟨1, hp1, by simp⟩
  | succ n ih =>
    intro a b ha h
    obtain ⟨m, e, c, he, hs⟩ := exists_sum_of_mem_ideal_map (p * N) h
    let F : Fin (n + 1) ⊕ Fin m → C := Sum.elim a (fun l => - e l)
    let X : Fin (n + 1) ⊕ Fin m → C' := Sum.elim (fun k => t * b k) c
    have hrel : ∑ o, F o • X o = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [F, X, Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, map_neg, neg_mul,
        Finset.sum_neg_distrib]
      rw [← hs, Finset.mul_sum, add_neg_eq_zero]
      exact Finset.sum_congr rfl fun k _ => by ring_nf
    obtain ⟨kk, al, z, hx, hal⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := C) (M := C') hrel

    have hrow : ∀ j, ∑ k, a k * al (Sum.inl k) j ∈ p * N := by
      intro j
      have h0 := hal j
      rw [Fintype.sum_sum_type] at h0
      simp only [F, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at h0
      have e0 : ∑ k, a k * al (Sum.inl k) j = ∑ l, e l * al (Sum.inr l) j := by
        linear_combination h0
      rw [e0]
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (he l)
    by_cases hall : ∀ k j, al (Sum.inl k) j ∈ p
    ·
      refine ⟨1, hp1, ?_⟩
      rw [map_one, one_mul]
      have hb : ∀ k, b k ∈ p.map (algebraMap C C') := by
        intro k
        have htb : t * b k ∈ p.map (algebraMap C C') := by
          rw [show t * b k = X (Sum.inl k) from rfl, hx (Sum.inl k)]
          refine Ideal.sum_mem _ fun j _ => ?_
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hall k j))
        exact (hP.mem_or_mem htb).resolve_left ht
      rw [mul_comm p N, Ideal.map_mul]
      exact Ideal.sum_mem _ fun k _ =>
        Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (ha k)) (hb k)
    ·
      push Not at hall
      obtain ⟨k0, j0, hk0⟩ := hall
      set α0 := al (Sum.inl k0) j0
      set d : Fin (n + 1) → C := fun k => al (Sum.inl k) j0
      set r := ∑ k, a k * d k with hr
      have hrmem : r ∈ p * N := hrow j0
      let a' : Fin n → C := fun i => a (k0.succAbove i)
      let b' : Fin n → C' := fun i =>
        algebraMap C C' α0 * b (k0.succAbove i) - algebraMap C C' (d (k0.succAbove i)) * b k0
      have key : algebraMap C C' α0 * ∑ k, algebraMap C C' (a k) * b k =
          ∑ i, algebraMap C C' (a' i) * b' i + algebraMap C C' r * b k0 := by
        rw [hr, Fin.sum_univ_succAbove _ k0, Fin.sum_univ_succAbove _ k0]
        simp only [a', b', map_add, map_sum, map_mul, Finset.mul_sum, mul_add, add_mul,
          Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
        have hd : d k0 = α0 := rfl
        rw [hd]
        ring_nf
      have hmem' : t * ∑ i, algebraMap C C' (a' i) * b' i ∈ (p * N).map (algebraMap C C') := by
        have e2 : t * ∑ i, algebraMap C C' (a' i) * b' i =
            algebraMap C C' α0 * (t * ∑ k, algebraMap C C' (a k) * b k) -
              algebraMap C C' r * (t * b k0) := by
          rw [mul_left_comm, key]; ring_nf
        rw [e2]
        exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h)
          (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hrmem))
      obtain ⟨s', hs', hs'm⟩ := ih a' b' (fun i => ha _) hmem'
      refine ⟨s' * α0, ?_, ?_⟩
      · intro hm
        rcases (‹p.IsPrime›).mem_or_mem hm with h1 | h1
        · exact hs' h1
        · exact hk0 h1
      · rw [map_mul, mul_assoc, key, mul_add]
        exact Ideal.add_mem _ hs'm
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hrmem)))

theorem saturation_map_pow (p : Ideal C) [p.IsPrime] (hP : (p.map (algebraMap C C')).IsPrime)
    (t : C') (ht : t ∉ p.map (algebraMap C C')) :
    ∀ (j : ℕ) (y : C'), t * y ∈ (p ^ j).map (algebraMap C C') →
      ∃ s ∉ p, algebraMap C C' s * y ∈ (p ^ j).map (algebraMap C C') := by
  have hp1 : (1 : C) ∉ p := fun h => (‹p.IsPrime›).ne_top ((Ideal.eq_top_iff_one _).mpr h)
  intro j
  induction j with
  | zero =>
    intro y _
    refine ⟨1, hp1, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]; exact Submodule.mem_top
  | succ j ih =>
    intro y h
    have h' : t * y ∈ (p ^ j).map (algebraMap C C') :=
      Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ j)) h
    obtain ⟨s1, hs1, hy1⟩ := ih y h'
    obtain ⟨n, a, b, ha, hsum⟩ := exists_sum_of_mem_ideal_map (p ^ j) hy1
    have ht1 : t * ∑ k, algebraMap C C' (a k) * b k ∈ (p * p ^ j).map (algebraMap C C') := by
      rw [← hsum, ← pow_succ', mul_left_comm]
      exact Ideal.mul_mem_left _ _ h
    obtain ⟨s2, hs2, hm⟩ := saturation_step_map_prime_mul p (p ^ j) hP t ht n a b ha ht1
    refine ⟨s2 * s1, ?_, ?_⟩
    · intro hm'
      rcases (‹p.IsPrime›).mem_or_mem hm' with h1 | h1
      · exact hs2 h1
      · exact hs1 h1
    · rw [← hsum, ← pow_succ'] at hm
      rw [map_mul, mul_assoc]; exact hm

theorem symbolicPower_map_of_flat (p : Ideal C) [p.IsPrime] [hP : (p.map (algebraMap C C')).IsPrime]
    (j : ℕ) : (symbolicPower p j).map (algebraMap C C') = symbolicPower (p.map (algebraMap C C')) j := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [mem_symbolicPower_iff] at hx
    obtain ⟨s, hs, hsx⟩ := hx
    rw [Ideal.mem_comap, mem_symbolicPower_iff]
    refine ⟨algebraMap C C' s, ?_, ?_⟩
    · intro hm
      have : s ∈ (p.map (algebraMap C C')).comap (algebraMap C C') := hm
      rw [comap_map_eq_of_flat_of_isPrime p hP.ne_top] at this
      exact hs this
    · rw [← map_mul, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hsx
  · intro y hy
    rw [mem_symbolicPower_iff] at hy
    obtain ⟨t, ht, hty⟩ := hy
    rw [← Ideal.map_pow] at hty
    obtain ⟨s, hs, hsy⟩ := saturation_map_pow p hP t ht j y hty
    refine mem_map_of_colon_of_flat (p ^ j) (symbolicPower p j) s (fun c hc => ?_) y hsy
    rw [mem_symbolicPower_iff]; exact ⟨s, hs, hc⟩

theorem map_inf_of_flat (I J : Ideal C) :
    (I ⊓ J).map (algebraMap C C') = I.map (algebraMap C C') ⊓ J.map (algebraMap C C') := by
  refine le_antisymm (Ideal.map_inf_le _) (fun y ⟨hI, hJ⟩ => ?_)
  obtain ⟨n, a, b, ha, hsa⟩ := exists_sum_of_mem_ideal_map I hI
  obtain ⟨m, e, c, he, hse⟩ := exists_sum_of_mem_ideal_map J hJ
  let F : Fin n ⊕ Fin m → C := Sum.elim a (fun l => - e l)
  let X : Fin n ⊕ Fin m → C' := Sum.elim b c
  have hrel : ∑ o, F o • X o = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [F, X, Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, map_neg, neg_mul,
      Finset.sum_neg_distrib]
    rw [← hsa, ← hse]; ring_nf
  obtain ⟨kk, al, z, hx, hal⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := C) (M := C') hrel
  have hw : ∀ j, ∑ k, a k * al (Sum.inl k) j = ∑ l, e l * al (Sum.inr l) j := by
    intro j
    have h0 := hal j
    rw [Fintype.sum_sum_type] at h0
    simp only [F, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at h0
    linear_combination h0
  have ey : y = ∑ j, algebraMap C C' (∑ k, a k * al (Sum.inl k) j) * z j := by
    rw [hsa]
    simp only [show ∀ k, b k = X (Sum.inl k) from fun k => rfl, hx, Finset.mul_sum,
      Algebra.smul_def, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  rw [ey]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ⟨?_, ?_⟩)
  · exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (ha k)
  · rw [hw j]; exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (he l)

theorem map_finset_inf_of_flat {ι : Type*} (s : Finset ι) (I : ι → Ideal C) :
    (s.inf I).map (algebraMap C C') = s.inf (fun i => (I i).map (algebraMap C C')) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.map_top]
  | insert i s hi ih => rw [Finset.inf_insert, Finset.inf_insert, map_inf_of_flat, ih]

end flat

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Module TensorProduct

theorem nonempty_linearEquiv_of_faithfullyFlat_baseChange {A B M : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : Nonempty (B ⊗[A] M ≃ₗ[B] B)) : Nonempty (M ≃ₗ[A] A) := by
  obtain ⟨e⟩ := h
  have : Module.Free B (B ⊗[A] M) := Module.Free.of_equiv e.symm
  have : Module.Flat B (B ⊗[A] M) := inferInstance
  have : Module.Flat A M := Module.Flat.of_flat_tensorProduct A M B
  have : Module.Free A M := Module.free_of_flat_of_isLocalRing
  have : Nontrivial (A ⊗[A] B) := Module.FaithfullyFlat.rTensor_nontrivial A B A
  have : Nontrivial B := (TensorProduct.lid A B).symm.toEquiv.nontrivial
  have h1 : Module.finrank A M = 1 := by
    rw [← Module.finrank_baseChange (R := B), e.finrank_eq, Module.finrank_self]
  exact ⟨(Module.finBasisOfFinrankEq A M h1).equivFun.trans (LinearEquiv.funUnique (Fin 1) A A)⟩

end Foliation.Curves.LocalToGlobal
