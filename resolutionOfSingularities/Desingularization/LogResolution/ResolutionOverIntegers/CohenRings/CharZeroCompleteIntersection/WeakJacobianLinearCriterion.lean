import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianCondition
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {R : Type u} [CommRing R]

theorem one_not_mem_of_isPrime (q : Ideal R) [hq : q.IsPrime] : (1 : R) ∉ q :=
  fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)

theorem mem_of_neg_one_pow_mul_mem {q : Ideal R} (k : ℕ) {x : R} (h : (-1 : R) ^ k * x ∈ q) : x ∈ q := by
  have := q.mul_mem_left ((-1 : R) ^ k) h
  rwa [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at this

theorem exists_det_not_mem_or_exists_relation_mem (q : Ideal R) [q.IsPrime] {ι : Type} : ∀ (n : ℕ) (A : Fin n → ι → R),
    (∃ s : Fin n → ι, (Matrix.of fun i j => A i (s j)).det ∉ q) ∨
    (∃ a : Fin n → R, (∃ j, a j ∉ q) ∧ ∀ k, ∑ i, a i * A i k ∈ q)
  | 0, A => Or.inl ⟨Fin.elim0, by rw [Matrix.det_isEmpty]; exact one_not_mem_of_isPrime q⟩
  | n + 1, A => by
    rcases exists_det_not_mem_or_exists_relation_mem q n (fun i => A (Fin.castSucc i)) with ⟨s, hs⟩ | ⟨a, ⟨j, hj⟩, ha⟩
    · by_cases h : ∃ k, (Matrix.of fun i j => A i ((Fin.snoc (α := fun _ => ι) s k : Fin (n+1) → ι) j)).det ∉ q
      · obtain ⟨k, hk⟩ := h
        exact Or.inl ⟨_, hk⟩
      · push Not at h
        right
        refine ⟨fun i => (-1) ^ (i + Fin.last n : ℕ) *
          (Matrix.of fun (i' j' : Fin n) => A (i.succAbove i') (s j')).det, ⟨Fin.last n, ?_⟩, fun k => ?_⟩
        · intro hm
          apply hs
          have := mem_of_neg_one_pow_mul_mem _ hm
          simpa [Fin.succAbove_last] using this
        · have hk := h k
          rw [Matrix.det_succ_column _ (Fin.last n)] at hk
          convert hk using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.of_apply, Fin.snoc_last, Matrix.submatrix, Fin.succAbove_last, Fin.snoc_castSucc]
          ring
    · right
      refine ⟨Fin.snoc (α := fun _ => R) a 0, ⟨Fin.castSucc j, by simpa using hj⟩, fun k => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simpa using ha k

theorem map_mem_sq_of_comap_eq {R' : Type u} [CommRing R'] (φ : R →+* R') {q : Ideal R} {Q : Ideal R'} (hQ : Q.comap φ = q)
    {x : R} (hx : x ∈ q ^ 2) : φ x ∈ Q ^ 2 := by
  have h1 : q ≤ Q.comap φ := hQ.ge
  have h2 : q ^ 2 ≤ (Q ^ 2).comap φ := by
    rw [pow_two, pow_two]
    exact le_trans (Ideal.mul_mono h1 h1) (Ideal.le_comap_mul φ)
  exact h2 hx

theorem exists_not_mem_mul_sum_mem_sq_of_weakJacobianConditionAt {R' : Type u} [CommRing R'] (φ : R →+* R') {ι : Type} (d : ι → IntDerivation R) (q : Ideal R) [q.IsPrime]
    (hq : WeakJacobianConditionAt d q) (Q : Ideal R') [hQp : Q.IsPrime] (hQ : Q.comap φ = q) :
    ∀ (n : ℕ) (e : Fin n → R) (P : Fin n → R'), (∀ i, e i ∈ q) →
      (∀ k, ∑ i, φ ((d k).1 (e i)) * P i ∈ Q) → ∃ t ∉ Q, t * ∑ i, φ (e i) * P i ∈ Q ^ 2
  | 0, e, P, _, _ => ⟨1, one_not_mem_of_isPrime Q, by simp⟩
  | n + 1, e, P, he, hP => by
    have hφ : ∀ r, φ r ∈ Q ↔ r ∈ q := fun r => by rw [← hQ, Ideal.mem_comap]
    rcases exists_det_not_mem_or_exists_relation_mem q (n + 1) (fun i k => (d k).1 (e i)) with ⟨s, hs⟩ | ⟨a, ⟨j, hj⟩, ha⟩
    · refine ⟨1, one_not_mem_of_isPrime Q, ?_⟩
      let N : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => (d (s j)).1 (e i)
      let M : Matrix (Fin (n+1)) (Fin (n+1)) R' := φ.mapMatrix N
      have h1 : ∀ l, Matrix.vecMul P M l ∈ Q := fun l => by
        have := hP (s l)
        simp only [Matrix.vecMul, dotProduct, M, N, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        simpa [mul_comm] using this
      have h2 : Matrix.vecMul (Matrix.vecMul P M) M.adjugate = M.det • P := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate]; ext l; simp [Matrix.vecMul_smul]
      have h3 : M.det ∉ Q := by
        rw [show M.det = φ N.det from (RingHom.map_det φ N).symm, hφ]; exact hs
      have h4 : ∀ i, P i ∈ Q := fun i => by
        have : (M.det • P) i ∈ Q := by
          rw [← h2]
          simp only [Matrix.vecMul, dotProduct]
          exact Q.sum_mem fun l _ => Q.mul_mem_right _ (h1 l)
        exact (hQp.mem_or_mem this).resolve_left h3
      rw [one_mul, pow_two]
      exact Ideal.sum_mem (Q * Q) fun i _ => Ideal.mul_mem_mul ((hφ _).2 (he i)) (h4 i)
    · set y := ∑ i, a i * e i with hy
      have hyq : y ∈ q := q.sum_mem fun i _ => q.mul_mem_left _ (he i)
      have hdy : ∀ k, (d k).1 y ∈ q := fun k => by
        rw [hy, map_sum]
        have : ∑ i, (d k).1 (a i * e i) = ∑ i, a i * (d k).1 (e i) + ∑ i, e i * (d k).1 (a i) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (d k).2 _ _
        rw [this]
        exact q.add_mem (ha k) (q.sum_mem fun i _ => q.mul_mem_right _ (he i))
      obtain ⟨t₀, ht₀, ht₀y⟩ := hq y hyq hdy
      let e' : Fin n → R := fun i => e (j.succAbove i)
      let P' : Fin n → R' := fun i => φ (a j) * P (j.succAbove i) - φ (a (j.succAbove i)) * P j
      have key : ∀ g : Fin (n+1) → R, ∑ i, φ (g (j.succAbove i)) * P' i =
          φ (a j) * ∑ i, φ (g i) * P i - P j * φ (∑ i, a i * g i) := by
        intro g
        rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove (fun i => a i * g i) j, map_add, map_sum]
        simp only [P', map_mul, mul_add, Finset.mul_sum]
        calc _ = ∑ i, (φ (a j) * (φ (g (j.succAbove i)) * P (j.succAbove i)) -
              P j * (φ (a (j.succAbove i)) * φ (g (j.succAbove i)))) := Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [Finset.sum_sub_distrib]; ring
      obtain ⟨t₁, ht₁, ht₁'⟩ := exists_not_mem_mul_sum_mem_sq_of_weakJacobianConditionAt φ d q hq Q hQ n e' P' (fun i => he _) (fun k => by
        rw [key fun i => (d k).1 (e i)]
        exact Q.sub_mem (Q.mul_mem_left _ (hP k)) (Q.mul_mem_left _ ((hφ _).2 (ha k))))
      refine ⟨t₁ * φ (t₀ * a j), fun hm => ?_, ?_⟩
      · rcases hQp.mem_or_mem hm with h | h
        · exact ht₁ h
        · rw [hφ] at h
          rcases (inferInstance : q.IsPrime).mem_or_mem h with h | h
          · exact ht₀ h
          · exact hj h
      · rw [key e] at ht₁'
        have h5 : φ (t₀ * y) ∈ Q ^ 2 := map_mem_sq_of_comap_eq φ hQ ht₀y
        have : t₁ * φ (t₀ * a j) * ∑ i, φ (e i) * P i =
            φ t₀ * (t₁ * (φ (a j) * ∑ i, φ (e i) * P i - P j * φ y)) + t₁ * P j * φ (t₀ * y) := by
          rw [map_mul, map_mul]; ring
        rw [this]
        exact (Q ^ 2).add_mem ((Q ^ 2).mul_mem_left _ ht₁') ((Q ^ 2).mul_mem_left _ h5)

theorem weakJacobianConditionAt_of_leftInverse {R' : Type u} [CommRing R'] {ι ι' : Type} [Fintype ι] (d : ι → IntDerivation R) (d' : ι' → IntDerivation R')
    (α : R →+* R') (β : R' →+* R) (hβα : ∀ x, β (α x) = x)
    (hc : ∀ l, ∃ c : ι → R', ∀ x, (d' l).1 (α x) = ∑ k, c k * α ((d k).1 x))
    (P : Ideal R) (h : WeakJacobianConditionAt d' (P.comap β)) : WeakJacobianConditionAt d P := by
  intro x hx hdx
  have h1 : α x ∈ P.comap β := by rw [Ideal.mem_comap, hβα]; exact hx
  have h2 : ∀ l, (d' l).1 (α x) ∈ P.comap β := fun l => by
    obtain ⟨c, hc⟩ := hc l
    rw [hc, Ideal.mem_comap, map_sum]
    exact P.sum_mem fun k _ => by rw [map_mul, hβα]; exact P.mul_mem_left _ (hdx k)
  obtain ⟨s, hs, hsx⟩ := h _ h1 h2
  refine ⟨β s, hs, ?_⟩
  have h3 : (P.comap β) ^ 2 ≤ (P ^ 2).comap β := Ideal.le_comap_pow β 2
  have := h3 hsx
  rwa [Ideal.mem_comap, map_mul, hβα] at this

theorem weakJacobianConditionAt_of_ringEquiv {R' : Type u} [CommRing R'] {ι ι' : Type} [Fintype ι] [DecidableEq ι] (d : ι → IntDerivation R)
    (d' : ι' → IntDerivation R') (e : R ≃+* R') (τ : ι' → ι) (hτ : ∀ l x, (d' l).1 (e x) = e ((d (τ l)).1 x))
    (P : Ideal R) (h : WeakJacobianConditionAt d' (P.comap (e.symm : R' →+* R))) : WeakJacobianConditionAt d P :=
  weakJacobianConditionAt_of_leftInverse d d' e e.symm (fun x => e.symm_apply_apply x)
    (fun l => ⟨Pi.single (τ l) 1, fun x => by
      rw [Finset.sum_eq_single (τ l) (fun b _ hb => by simp [hb]) (by simp)]
      simp [hτ]⟩) P h

theorem weakJacobianConditionAt_bot {ι : Type} (d : ι → IntDerivation R) [h : (⊥ : Ideal R).IsPrime] : WeakJacobianConditionAt d ⊥ := fun x hx _ =>
  ⟨1, one_not_mem_of_isPrime ⊥, by rw [Ideal.mem_bot.1 hx, mul_zero]; exact Ideal.zero_mem _⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
