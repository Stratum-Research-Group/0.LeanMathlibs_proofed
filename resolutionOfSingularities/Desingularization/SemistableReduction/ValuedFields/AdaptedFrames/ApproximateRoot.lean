import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftedDerivationCoefficients
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

lemma pow_approxRoot {P₀ : Subfield P} (h : scalar p P₀) : ∀ e : ℕ, ∀ z ∈ P₀, ∃ w ∈ P₀, w ^ p ^ e = z := by
  intro e
  induction e with
  | zero => intro z hz; exact ⟨z, hz, by simp⟩
  | succ e ih =>
    intro z hz
    obtain ⟨w, hw, rfl⟩ := ih z hz
    obtain ⟨v, hv, rfl⟩ := h.1 w hw
    exact ⟨v, hv, by rw [← pow_mul, pow_succ', mul_comm]⟩

lemma basePolynomial_le_ambient {z : P} (hz : z ∈ U.P₀) : z ∈ U.AA := U.aff.2.2.1 (U.le₁ hz)

lemma derivation_basePolynomial (z : U.AA) (hz : (z : P) ∈ U.P₀) (n : ℕ) (hn : 0 < n) : PowerSeries.coeff n (B.ψ z) = 0 := by
  obtain ⟨w, hw, hwz⟩ := pow_approxRoot U.scal n _ hz
  have : z = (⟨w, basePolynomial_le_ambient hw⟩ : U.AA) ^ p ^ n := Subtype.ext (by simp [hwz])
  rw [this, map_pow]
  exact coeff_pow_ringChar _ n n hn (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)

noncomputable def algebraProjection (N : ℕ) (y : U.AA) : U.AA :=
  ∑ n ∈ Finset.range (p ^ N), algebraDerivation B n y * (-B.b) ^ n

lemma projection_coe (N : ℕ) (y : U.AA) :
    (algebraProjection B N y : P) = ∑ n ∈ Finset.range (p ^ N), PowerSeries.coeff n (B.ψ y) * (-(B.b : P)) ^ n := by
  simp [algebraProjection]

lemma projection_mem_coeffSubring (N : ℕ) (y : U.AA) : IsInCoefficientSeries B N (algebraProjection B N y) := by
  classical
  intro r hr0 hrq
  set a : ℕ → P := fun k => PowerSeries.coeff k (B.ψ y)
  set β : Polynomial P := -(Polynomial.C (B.b : P) + Polynomial.X)
  set cβ : ℕ → ℕ → P := fun n i => (β ^ n).coeff i
  have hpsib : B.ψ (-B.b) = ((β : Polynomial P) : PowerSeries P) := by
    rw [map_neg, B.b_mov]; simp [β]
  have hterm : ∀ n, PowerSeries.coeff r (B.ψ (algebraDerivation B n y * (-B.b) ^ n)) =
      ∑ l ∈ Finset.range (r + 1), ((n + l).choose n : P) * a (n + l) * cβ n (r - ((n + l) - n)) := by
    intro n
    rw [map_mul, map_pow, hpsib, ← Polynomial.coe_pow, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_shiftMap_liftedDerivation, Polynomial.coeff_coe, Nat.add_sub_cancel_left, add_comm l n,
      Nat.choose_symm_add]
  have hre : ∀ n ∈ Finset.range (p ^ N), ∀ f : ℕ → P, ∑ l ∈ Finset.range (r + 1), f (n + l) =
      ∑ k ∈ Finset.range ((p ^ N) + r), if n ≤ k ∧ k - n ≤ r then f k else 0 := by
    intro n hn f
    rw [← Finset.sum_filter]
    have : (Finset.range ((p ^ N) + r)).filter (fun k => n ≤ k ∧ k - n ≤ r) =
        (Finset.range (r + 1)).map (addLeftEmbedding n) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
      have := Finset.mem_range.1 hn
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨k - n, by omega, by omega⟩
      · rintro ⟨l, hl, rfl⟩; omega
    rw [this, Finset.sum_map]; rfl
  have hT : ∀ k, ∑ n ∈ (Finset.range (p ^ N)).filter (· ≤ k),
      ((k.choose n : ℕ) : P) * (Polynomial.X ^ (k - n) * β ^ n).coeff r = 0 := by
    intro k
    have h := congrArg (fun F : Polynomial P => F.coeff r) (trunc_taylor p N (B.b : P) k)
    simp only [Polynomial.finsetSum_coeff, mul_assoc, Polynomial.coeff_C_mul] at h
    rw [h, mul_comm, Polynomial.coeff_C_mul_X_pow]
    rw [if_neg]
    intro he
    rcases Nat.eq_zero_or_pos (k / (p ^ N)) with h0 | h0
    · rw [h0, mul_zero] at he; omega
    · have : (p ^ N) ≤ (p ^ N) * (k / (p ^ N)) := Nat.le_mul_of_pos_right (p ^ N) h0
      omega
  rw [algebraProjection, map_sum, map_sum, Finset.sum_congr rfl fun n _ => hterm n]
  have hre' : ∑ n ∈ Finset.range (p ^ N), ∑ l ∈ Finset.range (r + 1),
      ((n + l).choose n : P) * a (n + l) * cβ n (r - ((n + l) - n)) =
      ∑ n ∈ Finset.range (p ^ N), ∑ k ∈ Finset.range (p ^ N + r),
        if n ≤ k ∧ k - n ≤ r then ((k.choose n : ℕ) : P) * a k * cβ n (r - (k - n)) else 0 :=
    Finset.sum_congr rfl fun n hn => hre n hn (fun k => ((k.choose n : ℕ) : P) * a k * cβ n (r - (k - n)))
  rw [hre', Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := hT k
  rw [Finset.sum_filter] at hk
  refine Eq.trans ?_ ((congrArg (a k * ·) hk).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h1 : n ≤ k
  · by_cases h2 : k - n ≤ r
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; simp only [cβ]; ring
    · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, mul_zero, mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero]

lemma projection_mem (N : ℕ) (y : U.AA) : (algebraProjection B N y : P) ∈ coefficientSeries B N := (mem_coeffClosure B).2 (projection_mem_coeffSubring B N y)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
