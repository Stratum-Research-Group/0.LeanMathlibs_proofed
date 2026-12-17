import Desingularization.NoetherNormalization.WeightedDegreeBound

open Polynomial

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ σ : Type*} [Field κ]

def IsWeightedIntegral {L : Type*} [CommRing L] [Algebra (MvPolynomial σ κ) L] (N : ℕ) (a : L) : Prop :=
  ∃ (s : ℕ) (f : Fin s → MvPolynomial σ κ), (∀ i : Fin s, (f i).totalDegree ≤ (s - i) * N) ∧
    a ^ s + ∑ i, algebraMap _ L (f i) * a ^ (i : ℕ) = 0

noncomputable def homogenization : MvPolynomial (Option σ) κ →ₐ[κ] (MvPolynomial σ κ)[X] :=
  MvPolynomial.aeval (fun o => o.elim Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X))

lemma totalDegree_coeff_homogenization_le (P : MvPolynomial (Option σ) κ) (D : ℕ) :
    ((homogenization P).coeff D).totalDegree ≤ D := by
  induction P using MvPolynomial.induction_on generalizing D with
  | C a =>
    rw [homogenization, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs
    · exact (MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)
    · simp
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hP D) (hQ D))
  | mul_X P o hP =>
    rw [map_mul]
    rcases o with _ | i
    · have : homogenization (MvPolynomial.X (none : Option σ) : MvPolynomial (Option σ) κ) = Polynomial.X := by
        simp [homogenization]
      rw [this]
      rcases D with _ | D
      · simp
      · rw [Polynomial.coeff_mul_X]; exact (hP D).trans (Nat.le_succ D)
    · have : homogenization (MvPolynomial.X (some i) : MvPolynomial (Option σ) κ) =
          Polynomial.C (MvPolynomial.X i) * Polynomial.X := by simp [homogenization]
      rw [this, ← mul_assoc, mul_comm (homogenization P), mul_assoc]
      rcases D with _ | D
      · simp
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]; have := hP D; omega

lemma C_mul_X_pow_mem_range_homogenization (f : MvPolynomial σ κ) (D : ℕ) (hf : f.totalDegree ≤ D) :
    Polynomial.C f * Polynomial.X ^ D ∈ (homogenization (σ := σ) (κ := κ)).range := by
  classical
  nth_rewrite 1 [f.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun α hα => ?_
  have hdeg : (α.sum fun _ e => e) ≤ D := (MvPolynomial.le_totalDegree hα).trans hf
  have hmon : MvPolynomial.monomial α (f.coeff α) =
      MvPolynomial.C (f.coeff α) * ∏ i ∈ α.support, MvPolynomial.X i ^ α i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  have key : Polynomial.C (MvPolynomial.monomial α (f.coeff α)) * (Polynomial.X : (MvPolynomial σ κ)[X]) ^ D =
      homogenization (MvPolynomial.C (f.coeff α) * (∏ i ∈ α.support, MvPolynomial.X (some i) ^ α i) *
        MvPolynomial.X none ^ (D - α.sum fun _ e => e)) := by
    simp only [homogenization, map_mul, map_prod, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Option.elim, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hmon, map_mul, map_prod, Polynomial.algebraMap_apply]
    simp only [map_pow, MvPolynomial.algebraMap_eq]
    have hD : (Polynomial.X : (MvPolynomial σ κ)[X]) ^ D =
        Polynomial.X ^ (∑ i ∈ α.support, α i) * Polynomial.X ^ (D - α.sum fun _ e => e) := by
      rw [← pow_add, Finsupp.sum, Nat.add_sub_cancel' (by simpa [Finsupp.sum] using hdeg)]
    rw [hD]; ring
  rw [key]; exact ⟨_, rfl⟩

section
variable {L : Type*} [CommRing L] [Algebra (MvPolynomial σ κ) L]

variable (σ κ L) in
noncomputable def homogenizationRingHom : MvPolynomial (Option σ) κ →+* L[X] :=
  (Polynomial.mapRingHom (algebraMap (MvPolynomial σ κ) L)).comp (homogenization (σ := σ) (κ := κ)).toRingHom

lemma homogenizationRingHom_apply (P : MvPolynomial (Option σ) κ) :
    homogenizationRingHom κ σ L P = (homogenization P).map (algebraMap (MvPolynomial σ κ) L) := rfl

lemma isIntegral_of_isWeightedIntegral {N : ℕ} {a : L} (h : IsWeightedIntegral (κ := κ) (σ := σ) N a) :
    IsIntegral (homogenizationRingHom κ σ L).range (Polynomial.C a * Polynomial.X ^ N) := by
  obtain ⟨s, f, hf, heq⟩ := h
  have hmem : ∀ i : Fin s, Polynomial.C (algebraMap _ L (f i)) * Polynomial.X ^ ((s - i) * N) ∈
      (homogenizationRingHom κ σ L).range := by
    intro i
    obtain ⟨P, hP⟩ := C_mul_X_pow_mem_range_homogenization (f i) _ (hf i)
    refine ⟨P, ?_⟩
    rw [homogenizationRingHom_apply]
    change Polynomial.map _ (homogenization P) = _
    have hP' : homogenization P = _ := hP
    rw [hP']; simp
  let c : Fin s → (homogenizationRingHom κ σ L).range := fun i => ⟨_, hmem i⟩
  refine ⟨Polynomial.X ^ s + ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hterm : ∀ i : Fin s, algebraMap (homogenizationRingHom κ σ L).range L[X] (c i) *
      (Polynomial.C a * Polynomial.X ^ N) ^ (i : ℕ) =
      Polynomial.C (algebraMap _ L (f i) * a ^ (i : ℕ)) * Polynomial.X ^ (s * N) := by
    intro i
    change (Polynomial.C (algebraMap _ L (f i)) * Polynomial.X ^ ((s - i) * N)) * _ = _
    have hi : (s - i) * N + i * N = s * N := by
      rw [← add_mul, Nat.sub_add_cancel i.2.le]
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, map_mul, ← hi, pow_add]; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← map_sum, mul_pow,
    ← Polynomial.C_pow, ← pow_mul, mul_comm N s, ← add_mul, ← map_add, heq, map_zero, zero_mul]

lemma isWeightedIntegral_of_isIntegral {N : ℕ} {a : L}
    (h : IsIntegral (homogenizationRingHom κ σ L).range (Polynomial.C a * Polynomial.X ^ N)) : IsWeightedIntegral (κ := κ) (σ := σ) N a := by
  classical
  obtain ⟨p, hp, hev⟩ := h
  set s := p.natDegree
  have hP : ∀ i, ∃ P, homogenizationRingHom κ σ L P = (p.coeff i : L[X]) := fun i => (p.coeff i).2
  choose P hP using hP
  refine ⟨s, fun i => (homogenization (P i)).coeff ((s - i) * N), fun i => totalDegree_coeff_homogenization_le _ _, ?_⟩
  rw [Polynomial.eval₂_eq_sum_range] at hev
  have hc := congrArg (fun q : L[X] => q.coeff (s * N)) hev
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
  have hterm : ∀ i ∈ Finset.range (s + 1), (algebraMap (homogenizationRingHom κ σ L).range L[X] (p.coeff i) *
      (Polynomial.C a * Polynomial.X ^ N) ^ i).coeff (s * N) =
      algebraMap _ L ((homogenization (P i)).coeff ((s - i) * N)) * a ^ i := by
    intro i hi
    have hi' : i ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    change ((p.coeff i : L[X]) * _).coeff _ = _
    rw [← hP i, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      if_pos (by rw [mul_comm N i]; exact Nat.mul_le_mul_right N hi'), Polynomial.coeff_mul_C, homogenizationRingHom_apply,
      Polynomial.coeff_map, mul_comm N i, ← Nat.sub_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ] at hc
  have hs : algebraMap _ L ((homogenization (P s)).coeff ((s - s) * N)) = 1 := by
    have h1 : (p.coeff s : L[X]) = 1 := by
      rw [show p.coeff s = 1 from hp]; rfl
    rw [Nat.sub_self, zero_mul, ← Polynomial.coeff_map, ← homogenizationRingHom_apply, hP s, h1, Polynomial.coeff_one_zero]
  rw [hs, one_mul, add_comm] at hc
  rw [← hc, Fin.sum_univ_eq_sum_range (fun i => algebraMap _ L ((homogenization (P i)).coeff ((s - i) * N)) * a ^ i)]

lemma isWeightedIntegral_mul {N M : ℕ} {a b : L} (ha : IsWeightedIntegral (σ := σ) (κ := κ) N a) (hb : IsWeightedIntegral (σ := σ) (κ := κ) M b) :
    IsWeightedIntegral (σ := σ) (κ := κ) (N + M) (a * b) := by
  apply isWeightedIntegral_of_isIntegral
  have := (isIntegral_of_isWeightedIntegral ha).mul (isIntegral_of_isWeightedIntegral hb)
  rwa [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add] at this

end

end Desingularization.FiniteGeneration.WeightedIntegrality
