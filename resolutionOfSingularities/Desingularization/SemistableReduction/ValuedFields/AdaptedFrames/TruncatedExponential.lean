import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LevelSubgroup
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

section
variable (p : ℕ) [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]

noncomputable def expTruncated (x : A) : A := ∑ n ∈ Finset.range p, ((n.factorial : κ))⁻¹ • x ^ n

lemma factorial_ne_zero {n : ℕ} (hn : n < p) : ((n.factorial : κ)) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff κ p]
  exact fun h => by have := (Nat.Prime.dvd_factorial (Fact.out)).mp h; omega

lemma truncatedExp_zero : expTruncated p (κ := κ) (0 : A) = 1 := by
  unfold expTruncated
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [zero_pow hn]
  · intro h; exact absurd (Finset.mem_range.mpr hp) h

lemma choose_eq_factorial_div (k i : ℕ) (hi : i ≤ k) (hk : k < p) :
    ((k.factorial : κ))⁻¹ * (k.choose i : κ) = ((i.factorial : κ))⁻¹ * (((k - i).factorial : κ))⁻¹ := by
  have h1 := factorial_ne_zero p (κ := κ) (n := i) (by omega)
  have h2 := factorial_ne_zero p (κ := κ) (n := k - i) (by omega)
  have h3 := factorial_ne_zero p (κ := κ) (n := k) hk
  have e : (k.choose i : κ) * (i.factorial : κ) * ((k - i).factorial : κ) = (k.factorial : κ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hi]
  have hC : (k.choose i : κ) ≠ 0 := fun h => h3 (by rw [← e, h]; ring)
  rw [← e]; field_simp

lemma truncatedExp_add (x : A) (hx : x ^ p = 0) (s s' : κ) :
    expTruncated p (κ := κ) (s • x) * expTruncated p (κ := κ) (s' • x) = expTruncated p (κ := κ) ((s + s') • x) := by
  have hz : ∀ n, p ≤ n → x ^ n = 0 := fun n hn => by
    rw [← Nat.add_sub_cancel' hn, pow_add, hx, zero_mul]
  unfold expTruncated
  rw [Finset.sum_mul_sum]
  simp_rw [smul_pow, smul_mul_smul, ← pow_add, smul_smul]
  have rhs : ∑ k ∈ Finset.range p, (((k.factorial : κ))⁻¹ * (s + s') ^ k) • x ^ k =
      ∑ k ∈ Finset.range p, ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
        (((ij.1.factorial : κ))⁻¹ * ((ij.2.factorial : κ))⁻¹ * (s ^ ij.1 * s' ^ ij.2)) • x ^ (ij.1 + ij.2) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < p := Finset.mem_range.mp hk
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (((i.factorial : κ))⁻¹ * ((j.factorial : κ))⁻¹ * (s ^ i * s' ^ j)) • x ^ (i + j)),
      Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel' hi']
    congr 1
    have := choose_eq_factorial_div p (κ := κ) k i hi' hk'
    calc ((k.factorial : κ))⁻¹ * (s ^ i * s' ^ (k - i) * (k.choose i : κ))
        = (((k.factorial : κ))⁻¹ * (k.choose i : κ)) * (s ^ i * s' ^ (k - i)) := by ring
      _ = _ := by rw [this]; try ring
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
      exact hne (by rw [hz (a + b) (by omega), smul_zero])
    refine ⟨⟨a + b, a, b⟩, by simp [hlt], ?_, rfl⟩
    simpa using hne
  · intro ij _ _
    rfl

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
