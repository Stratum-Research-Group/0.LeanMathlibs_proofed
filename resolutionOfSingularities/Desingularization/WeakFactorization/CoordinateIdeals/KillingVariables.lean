import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
namespace Desingularization.WeakFactorization.CoordinateIdeals
universe u
open MvPolynomial

section
variable {R : Type u} [CommRing R] {n : ℕ}

noncomputable def killVariables (W : Finset (Fin n)) : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (fun i => if i ∈ W then X i else 0)

lemma killVariables_X (W : Finset (Fin n)) (i : Fin n) :
    killVariables (R := R) W (X i) = if i ∈ W then X i else 0 := by
  simp [killVariables]

lemma killVariables_monomial_of {W : Finset (Fin n)} {γ : Fin n →₀ ℕ} (h : ∀ i ∉ W, γ i = 0) (c : R) :
    killVariables W (monomial γ c) = monomial γ c := by
  rw [killVariables, aeval_monomial, monomial_eq, MvPolynomial.algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun i hi => ?_
  have hiW : i ∈ W := by
    by_contra hiW
    exact (Finsupp.mem_support_iff.1 hi) (h i hiW)
  simp [hiW]

lemma killVariables_monomial_of_not {W : Finset (Fin n)} {γ : Fin n →₀ ℕ} (h : ¬ ∀ i ∉ W, γ i = 0) (c : R) :
    killVariables W (monomial γ c) = 0 := by
  push_neg at h
  obtain ⟨i, hiW, hi⟩ := h
  rw [killVariables, aeval_monomial, Finsupp.prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hi) ?_)
  simp [hiW, hi]

lemma coeff_killVariables_of {W : Finset (Fin n)} {β : Fin n →₀ ℕ} (h : ∀ i ∉ W, β i = 0)
    (f : MvPolynomial (Fin n) R) : coeff β (killVariables W f) = coeff β f := by
  refine MvPolynomial.induction_on' f (fun γ c => ?_) (fun p q hp hq => ?_)
  · by_cases hγ : ∀ i ∉ W, γ i = 0
    · rw [killVariables_monomial_of hγ]
    · rw [killVariables_monomial_of_not hγ, MvPolynomial.coeff_zero_apply, coeff_monomial, if_neg]
      rintro rfl
      exact hγ h
  · rw [map_add, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, hp, hq]

lemma coeff_killVariables_of_not {W : Finset (Fin n)} {β : Fin n →₀ ℕ} (h : ¬ ∀ i ∉ W, β i = 0)
    (f : MvPolynomial (Fin n) R) : coeff β (killVariables W f) = 0 := by
  refine MvPolynomial.induction_on' f (fun γ c => ?_) (fun p q hp hq => ?_)
  · by_cases hγ : ∀ i ∉ W, γ i = 0
    · rw [killVariables_monomial_of hγ, coeff_monomial, if_neg]
      rintro rfl
      exact h hγ
    · rw [killVariables_monomial_of_not hγ, MvPolynomial.coeff_zero_apply]
  · rw [map_add, MvPolynomial.coeff_add_apply, hp, hq, add_zero]

end

lemma chart_coefficient_key {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {n : ℕ} (z : Fin n → R)
    (T : Finset (Fin n)) (j : Fin n) (hj : j ∈ T) (τ' : Fin n → B)
    (hτ : ∀ t ∈ T.erase j, algebraMap R B (z t) = algebraMap R B (z j) * τ' t)
    (hinj : Function.Injective (algebraMap R B))
    (hqr : ∀ (N : ℕ) (F : MvPolynomial (Fin n) R), F.IsHomogeneous N →
      (∀ β ∈ F.support, ∀ i ∉ T, β i = 0) → MvPolynomial.eval z F = 0 →
      ∀ β, F.coeff β ∈ Ideal.span (z '' (T : Set (Fin n))))
    (f : MvPolynomial (Fin n) R) (hsupp : ∀ γ ∈ f.support, ∀ i ∉ T.erase j, γ i = 0)
    (hf : aeval τ' f = 0) (β : Fin n →₀ ℕ) : coeff β f ∈ Ideal.span (z '' (T : Set (Fin n))) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = f.totalDegree := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : (Fin n →₀ ℕ) → (Fin n →₀ ℕ),
      ∀ γ, e γ = γ + Finsupp.single j (N - Finsupp.degree γ) := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial (Fin n) R,
      F = ∑ γ ∈ f.support, monomial (e γ) (coeff γ f) := ⟨_, rfl⟩
  have hj0 : ∀ γ ∈ f.support, γ j = 0 := fun γ hγ => hsupp γ hγ j (by simp)
  have hdeg : ∀ γ ∈ f.support, Finsupp.degree γ ≤ N := by
    intro γ hγ
    rw [hN]
    exact le_totalDegree hγ
  have hFhom : F.IsHomogeneous N := by
    rw [hF]
    refine IsHomogeneous.sum _ _ _ (fun γ hγ => isHomogeneous_monomial _ ?_)
    rw [he, map_add, Finsupp.degree_single, Nat.add_sub_of_le (hdeg γ hγ)]
  have hFsupp : ∀ β ∈ F.support, ∀ i ∉ T, β i = 0 := by
    intro β hβ i hi
    rw [hF] at hβ
    obtain ⟨γ, hγ, hβγ⟩ := Finset.mem_biUnion.1 (support_sum hβ)
    have hβe : β = e γ := Finset.mem_singleton.1 (support_monomial_subset hβγ)
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [hβe, he, Finsupp.add_apply, Finsupp.single_apply, if_neg hji, add_zero]
    exact hsupp γ hγ i (fun h => hi (Finset.mem_of_mem_erase h))
  have key : ∀ γ ∈ f.support, algebraMap R B (MvPolynomial.eval z (monomial (e γ) (coeff γ f))) =
      algebraMap R B (z j) ^ N * aeval τ' (monomial γ (coeff γ f)) := by
    intro γ hγ
    have h1 : algebraMap R B (MvPolynomial.eval z (monomial (e γ) (coeff γ f))) =
        algebraMap R B (coeff γ f) * (e γ).prod (fun i k => algebraMap R B (z i) ^ k) := by
      rw [eval_monomial, map_mul]
      simp only [Finsupp.prod, map_prod, map_pow]
    have h2 : (e γ).prod (fun i k => algebraMap R B (z i) ^ k) =
        γ.prod (fun i k => algebraMap R B (z i) ^ k) * algebraMap R B (z j) ^ (N - Finsupp.degree γ) := by
      rw [he, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero _)
    have h3 : γ.prod (fun i k => algebraMap R B (z i) ^ k) =
        algebraMap R B (z j) ^ Finsupp.degree γ * γ.prod (fun i k => τ' i ^ k) := by
      rw [show Finsupp.degree γ = ∑ i ∈ γ.support, γ i from rfl]
      simp only [Finsupp.prod]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hiT : i ∈ T.erase j := by
        by_contra h
        exact (Finsupp.mem_support_iff.1 hi) (hsupp γ hγ i h)
      rw [hτ i hiT, mul_pow]
    have hpow : algebraMap R B (z j) ^ Finsupp.degree γ * algebraMap R B (z j) ^ (N - Finsupp.degree γ) =
        algebraMap R B (z j) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le (hdeg γ hγ)]
    rw [h1, h2, h3, aeval_monomial]
    linear_combination (algebraMap R B (coeff γ f) * γ.prod (fun i k => τ' i ^ k)) * hpow
  have hFz : MvPolynomial.eval z F = 0 := by
    apply hinj
    rw [map_zero, hF, map_sum, map_sum, Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum (aeval τ'),
      ← f.as_sum, hf, mul_zero]
  have hcoeff : ∀ β ∈ f.support, coeff (e β) F = coeff β f := by
    intro β hβ
    rw [hF, coeff_sum, Finset.sum_eq_single β]
    · rw [coeff_monomial, if_pos rfl]
    · intro γ hγ hne
      rw [coeff_monomial, if_neg]
      intro heq
      apply hne
      ext i
      by_cases hij : i = j
      · rw [hij, hj0 γ hγ, hj0 β hβ]
      · have := congrArg (fun d => d i) heq
        have hji : j ≠ i := fun h => hij h.symm
        simpa only [he, Finsupp.add_apply, Finsupp.single_apply, if_neg hji, add_zero] using this
    · intro h
      exact absurd hβ h
  by_cases hβ : β ∈ f.support
  · rw [← hcoeff β hβ]
    exact hqr N F hFhom hFsupp hFz (e β)
  · have : coeff β f = 0 := by
      by_contra h
      exact hβ (mem_support_iff.2 h)
    rw [this]
    exact zero_mem _

theorem fiber_coordinate_ideal {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {n : ℕ} (z : Fin n → R)
    (T : Finset (Fin n)) (j : Fin n) (hj : j ∈ T) (T₁ : Finset (Fin n)) (hT₁ : T₁ ⊆ T.erase j)
    (P : Ideal R) [P.IsPrime] (hP : ∀ t ∈ T, z t ∈ P) (τ : Fin n → B)
    (hτ : ∀ t ∈ T.erase j, algebraMap R B (z t) = algebraMap R B (z j) * τ t)
    (hgen : Algebra.adjoin R (τ '' ((T.erase j : Finset (Fin n)) : Set (Fin n))) = ⊤)
    (hinj : Function.Injective (algebraMap R B))
    (hqr : ∀ (N : ℕ) (F : MvPolynomial (Fin n) R), F.IsHomogeneous N →
      (∀ β ∈ F.support, ∀ i ∉ T, β i = 0) → MvPolynomial.eval z F = 0 →
      ∀ β, F.coeff β ∈ Ideal.span (z '' (T : Set (Fin n)))) :
    (Ideal.span ((algebraMap R B '' (P : Set R)) ∪ τ '' (T₁ : Set (Fin n)))).IsPrime ∧
      (Ideal.span ((algebraMap R B '' (P : Set R)) ∪ τ '' (T₁ : Set (Fin n)))).comap
        (algebraMap R B) = P := by
  classical
  set T' := T.erase j with hT'
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin n), W = T' \ T₁ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial (Fin n) R →ₐ[R] B, ψ = (aeval τ).comp (killVariables T') :=
    ⟨_, rfl⟩
  have hψa : ∀ g, ψ g = aeval τ (killVariables T' g) := by
    intro g
    rw [hψ]
    rfl
  have hψX : ∀ t ∈ T', ψ (X t) = τ t := by
    intro t ht
    rw [hψa, killVariables_X, if_pos ht, aeval_X]
  have hsurj : Function.Surjective ψ := by
    intro b
    have hb : b ∈ Algebra.adjoin R (τ '' (T' : Set (Fin n))) := by
      rw [hgen]
      exact Algebra.mem_top
    have hle : Algebra.adjoin R (τ '' (T' : Set (Fin n))) ≤ ψ.range := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨t, ht, rfl⟩
      exact (AlgHom.mem_range ψ).2 ⟨X t, hψX t ht⟩
    obtain ⟨g, hg⟩ := (AlgHom.mem_range ψ).1 (hle hb)
    exact ⟨g, hg⟩
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  obtain ⟨θ, hθ⟩ : ∃ θ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) (R ⧸ P),
      θ = (MvPolynomial.map (Ideal.Quotient.mk P)).comp (killVariables W).toRingHom := ⟨_, rfl⟩
  have hθa : ∀ g, θ g = MvPolynomial.map (Ideal.Quotient.mk P) (killVariables W g) := by
    intro g
    rw [hθ]
    rfl
  have hJ : ∀ g, g ∈ RingHom.ker θ ↔ ∀ β : Fin n →₀ ℕ, (∀ i ∉ W, β i = 0) → coeff β g ∈ P := by
    intro g
    rw [RingHom.mem_ker, hθa]
    constructor
    · intro h β hβ
      have := congrArg (coeff β) h
      rw [MvPolynomial.coeff_zero_apply, coeff_map, coeff_killVariables_of hβ] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    · intro h
      ext β
      rw [MvPolynomial.coeff_zero_apply, coeff_map]
      by_cases hβ : ∀ i ∉ W, β i = 0
      · rw [coeff_killVariables_of hβ]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (h β hβ)
      · rw [coeff_killVariables_of_not hβ, map_zero]
  have hJprime : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
  have hzP : Ideal.span (z '' (T : Set (Fin n))) ≤ P := by
    rw [Ideal.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact hP t ht
  have hker : RingHom.ker ψ ≤ RingHom.ker θ := by
    intro g hg
    rw [RingHom.mem_ker] at hg
    rw [hJ]
    intro β hβ
    have hβ' : ∀ i ∉ T', β i = 0 := by
      intro i hi
      refine hβ i (fun h => hi ?_)
      rw [hW] at h
      exact (Finset.mem_sdiff.1 h).1
    rw [← coeff_killVariables_of (W := T') hβ' g]
    apply hzP
    refine chart_coefficient_key z T j hj τ hτ hinj hqr (killVariables T' g) ?_ ?_ β
    · intro γ hγ i hi
      by_contra hne
      exact (mem_support_iff.1 hγ) (coeff_killVariables_of_not (fun h => hne (h i hi)) g)
    · rw [← hψa]
      exact hg
  have hQ : Ideal.span ((algebraMap R B '' (P : Set R)) ∪ τ '' (T₁ : Set (Fin n))) =
      (RingHom.ker θ).map ψ := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨p, hp, rfl⟩ | ⟨t, ht, rfl⟩)
      · have hC : C p ∈ RingHom.ker θ := by
          rw [hJ]
          intro β _
          rw [coeff_C]
          split_ifs
          · exact hp
          · exact zero_mem _
        rw [← ψ.commutes p, MvPolynomial.algebraMap_eq]
        exact Ideal.mem_map_of_mem ψ hC
      · have htT' : t ∈ T' := hT₁ ht
        have hX : (X t : MvPolynomial (Fin n) R) ∈ RingHom.ker θ := by
          rw [hJ]
          intro β hβ
          rw [coeff_X']
          split_ifs with h
          · exfalso
            have htW : t ∉ W := by
              rw [hW]
              intro h'
              exact (Finset.mem_sdiff.1 h').2 ht
            have := hβ t htW
            rw [← h] at this
            simp at this
          · exact zero_mem _
        rw [← hψX t htT']
        exact Ideal.mem_map_of_mem ψ hX
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap]
      rw [hJ] at hg
      rw [g.as_sum, map_sum]
      refine sum_mem (fun β _ => ?_)
      by_cases hβT : ∀ i ∉ T', β i = 0
      · rw [hψa, killVariables_monomial_of hβT, aeval_monomial]
        by_cases hβW : ∀ i ∉ W, β i = 0
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ⟨_, hg β hβW, rfl⟩))
        · push_neg at hβW
          obtain ⟨i, hiW, hi⟩ := hβW
          have hiT' : i ∈ T' := by
            by_contra h
            exact hi (hβT i h)
          have hiT₁ : i ∈ T₁ := by
            by_contra h
            apply hiW
            rw [hW]
            exact Finset.mem_sdiff.2 ⟨hiT', h⟩
          apply Ideal.mul_mem_left
          rw [Finsupp.prod]
          refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.2 hi)) ?_
          show τ i ^ β i ∈ _
          refine Ideal.pow_mem_of_mem _ ?_ _ (Nat.pos_of_ne_zero hi)
          exact Ideal.subset_span (Or.inr ⟨i, hiT₁, rfl⟩)
      · rw [hψa, killVariables_monomial_of_not hβT, map_zero]
        exact zero_mem _
  have hcm : Ideal.comap ψ ((RingHom.ker θ).map ψ) = RingHom.ker θ := by
    rw [Ideal.comap_map_of_surjective _ hsurj]
    refine sup_eq_left.2 (fun g hg => hker ?_)
    rw [RingHom.mem_ker]
    exact Ideal.mem_bot.1 (Ideal.mem_comap.1 hg)
  rw [hQ]
  refine ⟨Ideal.map_isPrime_of_surjective hsurj hker, ?_⟩
  ext r
  rw [Ideal.mem_comap, ← ψ.commutes r, MvPolynomial.algebraMap_eq, ← Ideal.mem_comap, hcm, hJ]
  constructor
  · intro h
    simpa using h 0 (fun _ _ => rfl)
  · intro hr β _
    rw [coeff_C]
    split_ifs
    · exact hr
    · exact zero_mem _

end Desingularization.WeakFactorization.CoordinateIdeals
