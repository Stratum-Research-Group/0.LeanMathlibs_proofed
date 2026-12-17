import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
universe u

namespace Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras

open Desingularization.FunctorialResolution.FormalTubes Polynomial

variable {P : Type u} [CommRing P] [IsDomain P]

theorem exists_coeff_eq_pow_mul {δ : P} {c : ℕ → P} (hc : ∀ i, c i ∈ Ideal.span {δ} ^ i) :
    ∃ d : ℕ → P, ∀ i, c i = δ ^ i * d i := by
  have h : ∀ i, ∃ d, c i = δ ^ i * d := fun i => by
    have hi := hc i
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hi
    exact hi
  choose d hd using h
  exact ⟨d, hd⟩

theorem mem_span_of_mem_integralClosure_span [IsIntegrallyClosed P] {δ : P} (hδ : δ ≠ 0) {f : P}
    (hf : f ∈ integralClosureOfIdeal (Ideal.span {δ})) : f ∈ Ideal.span {δ} := by
  obtain ⟨n, c, hn, hc, heq⟩ := hf
  obtain ⟨d, hd⟩ := exists_coeff_eq_pow_mul hc
  let K := FractionRing P
  have hδK : algebraMap P K δ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P K)).mpr hδ
  obtain ⟨x, hx⟩ : ∃ x : K, x * algebraMap P K δ = algebraMap P K f :=
    ⟨_, div_mul_cancel₀ _ hδK⟩
  let p : P[X] := X ^ n + ∑ i ∈ Finset.range n, C (d (n - i)) * X ^ i
  have hdeg : (∑ i ∈ Finset.range n, C (d (n - i)) * X ^ i).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi =>
      (Polynomial.degree_C_mul_X_pow_le i _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  have hmonic : p.Monic := Polynomial.monic_X_pow_add hdeg
  have key : (algebraMap P K δ) ^ n *
      (x ^ n + ∑ i ∈ Finset.range n, algebraMap P K (d (n - i)) * x ^ i) = 0 := by
    have h2 : algebraMap P K (f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i) = 0 := by
      rw [heq, map_zero]
    rw [← h2]
    simp only [map_add, map_pow, map_sum, map_mul, hd, ← hx]
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := (Finset.mem_range.mp hi).le
      have e : algebraMap P K δ ^ n = algebraMap P K δ ^ (n - i) * algebraMap P K δ ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi']
      rw [e, mul_pow]
      ring
  have hroot : Polynomial.eval₂ (algebraMap P K) x p = 0 := by
    have h3 := (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hδK)
    simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    exact h3
  have hint : IsIntegral P x := ⟨p, hmonic, hroot⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hfy : f = y * δ := by
    apply IsFractionRing.injective P K
    rw [map_mul, hy, hx]
  exact Ideal.mem_span_singleton'.mpr ⟨y, hfy.symm⟩

theorem mem_of_mem_integralClosure_of_le_span {aa : Ideal P} {δ : P} (hδ : δ ≠ 0) (hle : aa ≤ Ideal.span {δ})
    (hi : δ ∈ integralClosureOfIdeal aa) : δ ∈ aa := by
  obtain ⟨n, c, hn, hc, heq⟩ := hi
  have hterm : ∀ i ∈ Finset.range n, c (n - i) * δ ^ i ∈ aa * Ideal.span {δ} ^ (n - 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
    have h1 : c (n - i) * δ ^ i ∈ aa ^ (m + 1) * Ideal.span {δ} ^ i := by
      rw [← hm]
      exact Ideal.mul_mem_mul (hc _) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self δ) i)
    have h2 : aa ^ (m + 1) * Ideal.span {δ} ^ i ≤ aa * Ideal.span {δ} ^ (n - 1) := by
      have e : n - 1 = m + i := by omega
      rw [e, pow_succ', pow_add, ← mul_assoc]
      exact Ideal.mul_mono_left (Ideal.mul_mono_right (Ideal.pow_right_mono hle m))
    exact h2 h1
  have hpow : δ ^ n ∈ aa * Ideal.span {δ} ^ (n - 1) := by
    rw [eq_neg_of_add_eq_zero_left heq]
    exact neg_mem (Ideal.sum_mem _ hterm)
  rw [Ideal.span_singleton_pow, Ideal.mem_mul_span_singleton] at hpow
  obtain ⟨z, hz, hz'⟩ := hpow
  have hδz : δ = z := by
    apply mul_right_cancel₀ (pow_ne_zero (n - 1) hδ)
    rw [hz', ← pow_succ', Nat.sub_add_cancel hn]
  rw [hδz]
  exact hz

theorem eq_span_of_supNorm_eq {k : Type u} [Field k] [Algebra k P] [IsNoetherianRing P]
    [IsIntegrallyClosed P]
    (hft : Algebra.FiniteType k P) (T : P) (hT : T ∈ nonZeroDivisors P) (aa : Ideal P) (δ : P)
    (haT : ∃ m : ℕ, T ^ m ∈ aa) (hδT : ∃ m : ℕ, T ^ m ∈ Ideal.span {δ})
    (hval : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ P T, _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (aa : Set P) = _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (Ideal.span {δ} : Set P)) :
    aa = Ideal.span {δ} := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hδT
    rw [Ideal.mem_span_singleton, zero_dvd_iff] at hm
    exact nonZeroDivisors.ne_zero (pow_mem hT m) hm
  have crit := valuative_criterion_integralClosure k P T
  have h1 : (aa : Set P) ⊆ integralClosureOfIdeal (Ideal.span {δ}) := by
    refine (crit aa (Ideal.span {δ}) ‹_› ‹_› hft hT haT hδT).mp ?_
    intro κ _ _ hκ y
    exact (hval κ hκ y).le
  have h2 : ((Ideal.span {δ} : Ideal P) : Set P) ⊆ integralClosureOfIdeal aa := by
    refine (crit (Ideal.span {δ}) aa ‹_› ‹_› hft hT hδT haT).mp ?_
    intro κ _ _ hκ y
    exact (hval κ hκ y).ge
  have hle : aa ≤ Ideal.span {δ} := fun x hx => mem_span_of_mem_integralClosure_span hδ (h1 hx)
  apply le_antisymm hle
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact mem_of_mem_integralClosure_of_le_span hδ hle (h2 (Ideal.mem_span_singleton_self δ))

theorem exists_factor_of_span_eq_span_singleton {ι : Type} [Fintype ι] {g : ι → P} {δ : P} (hδ : δ ≠ 0)
    (h : Ideal.span (Set.range g) = Ideal.span {δ}) :
    ∃ β : ι → P, (∀ j, g j = δ * β j) ∧ Ideal.span (Set.range β) = ⊤ := by
  have hmem : ∀ j, ∃ b, g j = δ * b := fun j => by
    have hj : g j ∈ Ideal.span {δ} := by
      rw [← h]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact Ideal.mem_span_singleton.mp hj
  choose β hβ using hmem
  refine ⟨β, hβ, ?_⟩
  have hδmem : δ ∈ Ideal.span (Set.range g) := by
    rw [h]
    exact Ideal.mem_span_singleton_self δ
  obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hδmem
  have hone : ∑ j, r j * β j = 1 := by
    apply mul_left_cancel₀ hδ
    rw [mul_one, Finset.mul_sum]
    conv_rhs => rw [← hr]
    simp only [hβ]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Ideal.eq_top_iff_one, ← hone]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem span_range_mul_eq_top {ι ι' : Type} {β : ι → P} {ν : ι' → P}
    (hβ : Ideal.span (Set.range β) = ⊤)
    (hν : Ideal.span (Set.range ν) = ⊤) :
    Ideal.span (Set.range fun x : ι × ι' => β x.1 * ν x.2) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : P) ∈ Ideal.span (Set.range β) * Ideal.span (Set.range ν) := by
    rw [hβ, hν, Ideal.top_mul]
    exact Submodule.mem_top
  refine (?_ : Ideal.span (Set.range β) * Ideal.span (Set.range ν) ≤ _) h1
  rw [Ideal.span_mul_span']
  apply Ideal.span_mono
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨(i, j), rfl⟩

end Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras
