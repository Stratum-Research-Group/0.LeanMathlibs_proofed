import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

section
variable {T : Type u} [CommRing T] [IsDomain T]

theorem exists_isUnit_mul_multiset_prod_of_dvd {r : ℕ} (x : Fin r → T) (hx : ∀ i, Prime (x i)) :
    ∀ (m : Multiset (Fin r)) (u d q : T), IsUnit u → d * q = u * (m.map x).prod →
      ∃ (v : T) (m' : Multiset (Fin r)), IsUnit v ∧ d = v * (m'.map x).prod := by
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    intro u d q hu h
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at h
    exact ⟨d, 0, isUnit_of_mul_isUnit_left (by rw [h]; exact hu), by simp⟩
  | cons i m ih =>
    intro u d q hu h
    simp only [Multiset.map_cons, Multiset.prod_cons] at h
    have hdiv : x i ∣ d * q := ⟨u * (m.map x).prod, by rw [h]; ring⟩
    rcases (hx i).dvd_or_dvd hdiv with ⟨d', rfl⟩ | ⟨q', rfl⟩
    · have h' : d' * q = u * (m.map x).prod := by
        apply mul_left_cancel₀ (hx i).ne_zero
        linear_combination h
      obtain ⟨v, m', hv, rfl⟩ := ih u d' q hu h'
      exact ⟨v, i ::ₘ m', hv, by simp only [Multiset.map_cons, Multiset.prod_cons]; ring⟩
    · have h' : d * q' = u * (m.map x).prod := by
        apply mul_left_cancel₀ (hx i).ne_zero
        linear_combination h
      exact ih u d q' hu h'

theorem prod_map_bind_replicate_eq_prod_pow {r : ℕ} (x : Fin r → T) (a : Fin r → ℕ) :
    ((Finset.univ.val.bind fun i => Multiset.replicate (a i) i).map x).prod = ∏ i, x i ^ a i := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem multiset_map_prod_eq_prod_pow_count {r : ℕ} (x : Fin r → T) (m : Multiset (Fin r)) :
    (m.map x).prod = ∏ i, x i ^ m.count i := by
  classical
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Multiset.mem_toFinset] at hi
  rw [Multiset.count_eq_zero_of_notMem hi, pow_zero]

theorem exists_isUnit_mul_prod_pow_of_dvd {r : ℕ} (x : Fin r → T) (hx : ∀ i, Prime (x i)) (u d : T) (hu : IsUnit u)
    (a : Fin r → ℕ) (hd : d ∣ u * ∏ i, x i ^ a i) : ∃ v : T, IsUnit v ∧ ∃ b : Fin r → ℕ, d = v * ∏ i, x i ^ b i := by
  obtain ⟨q, hq⟩ := hd
  rw [← prod_map_bind_replicate_eq_prod_pow] at hq
  obtain ⟨v, m', hv, rfl⟩ := exists_isUnit_mul_multiset_prod_of_dvd x hx _ u d q hu hq.symm
  exact ⟨v, hv, fun i => m'.count i, by rw [multiset_map_prod_eq_prod_pow_count]⟩

end

variable (p : ℕ) [Fact p.Prime]

theorem detIsUnitMulMonomial : DetIsUnitMulMonomial.{u} p := by
  intro T _ _ _ r n x t τ h hx ht hmon hh C hC
  classical
  obtain ⟨g, hg, a, hga⟩ := hmon
  choose c hc using fun J : Fin n → Fin p => hh (pMonomial p t J)
  let M : Matrix (Fin n → Fin p) (Fin n → Fin p) T := Matrix.of fun J I => c J I
  have key : M * C = Matrix.diagonal (fun _ => h) := by
    ext J K
    obtain ⟨b, -, huniq⟩ := ht (h ^ p * pMonomial p t J)
    have e1 : h ^ p * pMonomial p t J = ∑ K, pMonomial p t K * ((M * C) J K) ^ p := by
      rw [hc J]
      simp_rw [hC, Finset.sum_mul, Matrix.mul_apply, sum_pow_char]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      simp only [M, Matrix.of_apply]
      ring
    have e2 : h ^ p * pMonomial p t J = ∑ K, pMonomial p t K * (Matrix.diagonal (fun _ => h) J K) ^ p := by
      rw [Finset.sum_eq_single J]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro K _ hK
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hK), zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
      · intro hJ; exact absurd (Finset.mem_univ J) hJ
    have := (huniq _ e1).trans (huniq _ e2).symm
    exact congrFun this K
  have hdet : C.det ∣ h ^ Fintype.card (Fin n → Fin p) := by
    refine ⟨M.det, ?_⟩
    rw [mul_comm, ← Matrix.det_mul, key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  rw [hga, mul_pow, ← Finset.prod_pow] at hdet
  simp_rw [← pow_mul] at hdet
  exact exists_isUnit_mul_prod_pow_of_dvd x hx _ _ (hg.pow _) _ hdet

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
