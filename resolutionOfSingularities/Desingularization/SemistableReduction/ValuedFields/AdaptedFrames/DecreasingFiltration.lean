import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IdempotentEvaluation
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

section
variable (p : ℕ) [Fact p.Prime] {κ R : Type u} [Field κ] [CharP κ p] [CommRing R] [Algebra κ R]

lemma truncatedExp_mul_add (x : R) (hx : x ^ p = 0) (u u' : R) :
    expTruncated p (κ := κ) (u * x) * expTruncated p (κ := κ) (u' * x) = expTruncated p (κ := κ) ((u + u') * x) := by
  have hz : ∀ n, p ≤ n → x ^ n = 0 := fun n hn => by
    rw [← Nat.add_sub_cancel' hn, pow_add, hx, zero_mul]
  let g : ℕ → ℕ → R := fun i j => (((i.factorial : κ))⁻¹ * ((j.factorial : κ))⁻¹) • (u ^ i * u' ^ j * x ^ (i + j))
  unfold expTruncated
  rw [Finset.sum_mul_sum]
  have lhs : ∀ i j, (((i.factorial : κ))⁻¹ • (u * x) ^ i) * (((j.factorial : κ))⁻¹ • (u' * x) ^ j) = g i j := by
    intro i j; simp only [g]; rw [mul_pow, mul_pow, smul_mul_smul, pow_add]; congr 1; ring
  simp_rw [lhs]
  have rhs : ∑ k ∈ Finset.range p, ((k.factorial : κ))⁻¹ • ((u + u') * x) ^ k =
      ∑ k ∈ Finset.range p, ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)), g ij.1 ij.2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < p := Finset.mem_range.mp hk
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ g, mul_pow, add_pow, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [g]
    rw [Nat.add_sub_cancel' hi', ← choose_eq_factorial_div p (κ := κ) k i hi' hk']
    simp only [Algebra.smul_def, map_mul, map_natCast]; ring
  rw [rhs, Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ _ => (⟨ij.2.1, ij.2.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ij hij _
    obtain ⟨k, a, b⟩ := ij
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · intro ij hij _ ij' hij' _ e
    obtain ⟨k, a, b⟩ := ij
    obtain ⟨k', a', b'⟩ := ij'
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hij hij'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    have : k = k' := by omega
    subst this; rfl
  · intro ab hab hne
    obtain ⟨a, b⟩ := ab
    have hlt : a + b < p := by
      by_contra h
      exact hne (by simp only [g]; rw [hz (a + b) (by omega), mul_zero, smul_zero])
    refine ⟨⟨a + b, a, b⟩, by simp [hlt], ?_, rfl⟩
    simpa using hne
  · intro ij _ _
    rfl

end

section
variable {p : ℕ} [Fact p.Prime] {κ B R : Type u} [Field κ] [CharP κ p] [CommRing B] [Algebra κ B]
  [CommRing R] [Algebra κ R] [Algebra B R] [IsScalarTower κ B R]

structure DecreasingFiltration (p : ℕ) (L : ℕ → Submodule B R) (K : ℕ) (ι : Fin K → Type) [∀ k, Fintype (ι k)]
    (b : ∀ k : Fin K, ι k → R) : Prop where
  top : L 0 = ⊤
  anti : ∀ k, L (k + 1) ≤ L k
  mul : ∀ i j x y, x ∈ L i → y ∈ L j → x * y ∈ L (i + j)
  bot : L K = ⊥
  mem : ∀ (k : Fin K) j, b k j ∈ L ((k : ℕ) + 1)
  pz : ∀ k j, b k j ^ p = 0
  ex : ∀ k : Fin K, ∀ x ∈ L ((k : ℕ) + 1), ∃ c : ι k → B, x - ∑ j, c j • b k j ∈ L ((k : ℕ) + 2)
  ind : ∀ k : Fin K, ∀ c : ι k → B, ∑ j, c j • b k j ∈ L ((k : ℕ) + 2) → c = 0

variable {L : ℕ → Submodule B R} {K : ℕ} {ι : Fin K → Type} [∀ k, Fintype (ι k)] {b : ∀ k : Fin K, ι k → R}

lemma DecreasingFiltration.mem_filtration_zero (h : DecreasingFiltration p L K ι b) : AntitoneMulFiltration (κ := κ) (fun k => (L k).restrictScalars κ) K :=
  ⟨by simp [h.top], fun k => by simpa using h.anti k, fun i j x y hx hy => h.mul i j x y hx hy,
    by simp [h.bot]⟩

variable (p κ) in
noncomputable def elementaryMatrixRow (b : ∀ k : Fin K, ι k → R) (t : (Σ k, ι k) → B) : R :=
  ∏ i, expTruncated p (κ := κ) (algebraMap B R (t i) * b i.1 i.2)

lemma expEquivRestrict_add (h : DecreasingFiltration p L K ι b) (t t' : (Σ k, ι k) → B) :
    elementaryMatrixRow p κ b (t + t') = elementaryMatrixRow p κ b t * elementaryMatrixRow p κ b t' := by
  unfold elementaryMatrixRow
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [truncatedExp_mul_add p _ (h.pz _ _), Pi.add_apply, map_add]

lemma expEquivRestrict_zero : elementaryMatrixRow p κ b (0 : (Σ k, ι k) → B) = 1 := by
  unfold elementaryMatrixRow; simp [truncatedExp_zero]

lemma expEquivRestrict_neg (h : DecreasingFiltration p L K ι b) (t : (Σ k, ι k) → B) : elementaryMatrixRow p κ b (-t) * elementaryMatrixRow p κ b t = 1 := by
  rw [← expEquivRestrict_add h, neg_add_cancel, expEquivRestrict_zero]

lemma expEquivRestrict_mem (h : DecreasingFiltration p L K ι b) (k : Fin K) (t : (Σ k, ι k) → B)
    (ht : ∀ i : (Σ k, ι k), (i.1 : ℕ) < k → t i = 0) :
    elementaryMatrixRow p κ b t - 1 - ∑ j, t ⟨k, j⟩ • b k j ∈ L (k + 2) := by
  classical
  have hL := h.mem_filtration_zero (κ := κ)
  have hsum : ∑ j, t ⟨k, j⟩ • b k j = ∑ i : (Σ k, ι k), (if i.1 = k then algebraMap B R (t i) * b i.1 i.2 else 0) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Algebra.smul_def]
    · intro c _ hc
      exact Finset.sum_eq_zero fun j _ => by simp [hc]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  unfold elementaryMatrixRow
  have hmem : ∀ i : (Σ k, ι k), algebraMap B R (t i) * b i.1 i.2 ∈ (L ((i.1 : ℕ) + 1)).restrictScalars κ := by
    intro i; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (h.mem _ _)
  have := hL.prod_congr (k : ℕ) Finset.univ (fun i => expTruncated p (κ := κ) (algebraMap B R (t i) * b i.1 i.2))
    (fun i => if i.1 = k then algebraMap B R (t i) * b i.1 i.2 else 0) ?_ ?_
  · exact this
  · intro i _
    split_ifs with hik
    · subst hik; exact hmem i
    · exact Submodule.zero_mem _
  · intro i _
    split_ifs with hik
    · have := hL.truncatedExp_sub (κ := κ) (hmem i)
      have hik' : ((i.1 : Fin K) : ℕ) = k := by rw [hik]
      rw [hik'] at this
      exact hL.le (by omega) this
    · rcases lt_or_gt_of_ne hik with h' | h'
      · rw [ht i h', map_zero, zero_mul, truncatedExp_zero]; simp
      · have := hL.truncatedExp_sub_one (κ := κ) (hmem i)
        rw [sub_zero]
        exact hL.le (by have : (k : ℕ) < i.1 := h'; omega) this

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
