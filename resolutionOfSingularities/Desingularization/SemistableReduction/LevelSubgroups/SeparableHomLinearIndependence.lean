import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.EchelonBasesAndCanonicalSubgroups
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization
open Polynomial

lemma exists_linearIndependent_fin_eq_sum_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]
    (w : ι → V) : ∃ (r : ℕ) (e : Fin r → V) (a : ι → Fin r → K),
      LinearIndependent K e ∧ ∀ i, w i = ∑ k, a i k • e k := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range w)
  have hfin : b.Finite := (Set.finite_range w).subset hb
  letI := hfin.fintype
  let eq := Fintype.equivFin b
  have hw : ∀ i, w i ∈ Submodule.span K (Set.range fun k => (eq.symm k : V)) := by
      intro i
      have : Set.range (fun k => (eq.symm k : V)) = b := by
        ext x; constructor
        · rintro ⟨k, rfl⟩; exact (eq.symm k).2
        · intro hx; exact ⟨eq ⟨x, hx⟩, by simp⟩
      rw [this, hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun K).1 (hw i)
  exact ⟨Fintype.card b, fun k => (eq.symm k : V), a, hli.comp _ eq.symm.injective,
    fun i => (ha i).symm⟩

variable (p : ℕ) [Fact p.Prime]

lemma eq_zero_of_linearIndependent_sum_mul_pow_char {K : Type*} [Field K] [CharP K p] {t : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin t → ι → K) (ha : LinearIndependent K a) (c : Fin t → K)
    (hc : ∀ m, ∑ i, c i * a i m ^ p = 0) : c = 0 := by
  classical
  funext j
  have hj : a j ∉ Submodule.span K (a '' {i | i ≠ j}) :=
    ha.notMem_span_image (s := {i | i ≠ j}) (by simp)
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have hzero : ∀ i, i ≠ j → f (a i) = 0 := by
    intro i hi
    have : f (a i) ∈ (Submodule.span K (a '' {i | i ≠ j})).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, hi, rfl⟩)
    simp only [hf2, Submodule.mem_bot] at this; exact this
  set w : ι → K := fun m => f (fun j => if m = j then 1 else 0)
  have hfx : ∀ x : ι → K, f x = ∑ m, w m * x m := by
    intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp only [smul_eq_mul, w, mul_comm]
  have key : ∀ i, (f (a i)) ^ p = ∑ m, w m ^ p * a i m ^ p := by
    intro i; rw [hfx, sum_pow_char]; simp [mul_pow]
  have h0 : ∑ i, c i * (f (a i)) ^ p = 0 := by
    simp_rw [key, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have := hc m
    calc ∑ i, c i * (w m ^ p * a i m ^ p) = w m ^ p * ∑ i, c i * a i m ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hzero i hi, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
    (by simp)] at h0
  have : (f (a j)) ^ p ≠ 0 := pow_ne_zero _ hf1
  simpa [this] using h0

lemma eq_zero_of_isSeparableHom_sum_mul_vector_pow {κ E : Type u} [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (hφ : IsSeparableHom p φ)
    {t : ℕ} {ι : Type*} [Fintype ι] (v : Fin t → ι → E)
    (hv : ∀ d : Fin t → κ, (∀ m, ∑ i, φ (d i) * v i m = 0) → d = 0) (c : Fin t → κ)
    (hc : ∀ m, ∑ i, φ (c i) * v i m ^ p = 0) : c = 0 := by
  classical
  haveI : CharP E p := charP_of_injective_ringHom φ.injective p
  letI : Algebra κ E := φ.toAlgebra
  obtain ⟨r, e, a, he, ha⟩ := exists_linearIndependent_fin_eq_sum_smul (K := κ) (fun im : Fin t × ι => v im.1 im.2)
  have hsm : ∀ (k : κ) (x : E), k • x = φ k * x := fun k x => rfl
  have he' : ∀ c' : Fin r → κ, ∑ k, φ (c' k) * e k = 0 → c' = 0 := by
    intro c' h; funext k
    exact Fintype.linearIndependent_iff.1 he c' (by simpa only [hsm] using h) k
  have hv' : ∀ i m, v i m = ∑ k, φ (a (i, m) k) * e k := fun i m => by
    simpa only [hsm] using ha (i, m)
  have hvp : ∀ i m, v i m ^ p = ∑ k, φ (a (i, m) k ^ p) * e k ^ p := by
    intro i m; rw [hv' i m, sum_pow_char]; simp only [mul_pow, map_pow]
  have h2 : ∀ m k, ∑ i, c i * a (i, m) k ^ p = 0 := by
    intro m
    have h1 := hc m
    have h3 : ∑ k, φ (∑ i, c i * a (i, m) k ^ p) * e k ^ p = 0 := by
      rw [← h1]; simp_rw [hvp, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]; ring
    have := hφ r e he' _ h3
    intro k; exact congrFun this k
  let A : Fin t → ι × Fin r → κ := fun i mk => a (i, mk.1) mk.2
  have hA : LinearIndependent κ A := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g = 0 := hv g (fun m => by
      have hmk : ∀ k, ∑ i, g i * a (i, m) k = 0 := fun k => by
        have := congrFun hg (m, k); simpa [A, Finset.sum_apply] using this
      calc ∑ i, φ (g i) * v i m = ∑ k, φ (∑ i, g i * a (i, m) k) * e k := by
            simp_rw [hv', Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul]; ring
        _ = 0 := by simp [hmk])
    intro i; simp [hg0]
  exact eq_zero_of_linearIndependent_sum_mul_pow_char p A hA c (fun mk => h2 mk.1 mk.2)

lemma eq_zero_of_isSeparableHom_sum_C_mul_polynomial_pow {κ E : Type u} [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (hφ : IsSeparableHom p φ)
    {t : ℕ} (P : Fin t → E[X]) (hP : ∀ d : Fin t → κ, ∑ i, C (φ (d i)) * P i = 0 → d = 0)
    (c : Fin t → κ) (hc : ∑ i, C (φ (c i)) * P i ^ p = 0) : c = 0 := by
  classical
  haveI : CharP E p := charP_of_injective_ringHom φ.injective p
  set N := ∑ i, (P i).natDegree + 1
  have hdeg : ∀ i n, N ≤ n → (P i).coeff n = 0 := fun i n hn =>
    coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (by
      have := Finset.single_le_sum (f := fun i => (P i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega) hn)
  refine eq_zero_of_isSeparableHom_sum_mul_vector_pow p φ hφ (fun i (m : Fin N) => (P i).coeff m) ?_ c ?_
  · intro d hd; apply hP; ext n
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero]
    by_cases hn : n < N
    · exact hd ⟨n, hn⟩
    · exact Finset.sum_eq_zero fun i _ => by rw [hdeg i n (not_lt.1 hn), mul_zero]
  · intro m
    have := congrArg (fun f => AddMonoidAlgebra.coeff f ((m : ℕ) * p)) hc
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at this
    have hpow : ∀ i, (P i ^ p).coeff ((m : ℕ) * p) = (P i).coeff m ^ p := fun i => by
      rw [← map_frobenius_expand, coeff_map, coeff_expand_mul (Fact.out : p.Prime).pos,
        frobenius_def]
    simpa only [hpow] using this

theorem isSeparableHom_algebraMap_ratFunc_comp {κ E : Type u} [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (hφ : IsSeparableHom p φ) :
    IsSeparableHom p ((algebraMap E (RatFunc E)).comp φ) := by
  classical
  intro t x hx c hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors E[X]) Finset.univ x
  choose P hP using fun i => hb i (Finset.mem_univ i)
  set B := algebraMap E[X] (RatFunc E) b
  have hB : B ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hPx : ∀ i, algebraMap E[X] (RatFunc E) (P i) = B * x i := fun i => by
    rw [hP i, Algebra.smul_def]
  have hC : ∀ k : κ, algebraMap E[X] (RatFunc E) (C (φ k)) =
      (algebraMap E (RatFunc E)).comp φ k := fun k => by
    rw [RingHom.comp_apply]; exact RatFunc.algebraMap_C (φ k)
  apply eq_zero_of_isSeparableHom_sum_C_mul_polynomial_pow p φ hφ P ?_ c ?_
  · intro d hd
    apply hx d
    have h1 := congrArg (algebraMap E[X] (RatFunc E)) hd
    simp only [map_sum, map_mul, hC, hPx, map_zero] at h1
    have h2 : B * ∑ i, ((algebraMap E (RatFunc E)).comp φ (d i)) * x i = 0 := by
      rw [Finset.mul_sum, ← h1]; exact Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.1 h2).resolve_left hB
  · apply IsFractionRing.injective E[X] (RatFunc E)
    simp only [map_sum, map_mul, map_pow, hC, hPx, map_zero]
    calc ∑ i, (algebraMap E (RatFunc E)).comp φ (c i) * (B * x i) ^ p
        = B ^ p * ∑ i, (algebraMap E (RatFunc E)).comp φ (c i) * x i ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hc, mul_zero]

end Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization
