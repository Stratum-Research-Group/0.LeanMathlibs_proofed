import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Closeness
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

omit [IsUltrametricDist M] in
lemma polynomial_sub {N c : ℕ} (α : Fin N → ℕ → Fin c → M) (d : ℕ) (x y : Fin N → M) (b : Fin c) :
    ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * (x l - y l) ^ p ^ i =
      ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * x l ^ p ^ i -
        ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * y l ^ p ^ i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_pow_char_pow, mul_sub]

omit [CharP M p] in
lemma norm_polynomial {N c : ℕ} (α : Fin N → ℕ → Fin c → M) (hα : ∀ l i b, ‖α l i b‖ ≤ 1) (d : ℕ)
    (x : Fin N → M) {A : ℝ} (hA : 1 ≤ A) (hx : ∀ l, ‖x l‖ ≤ A) (b : Fin c) :
    ‖∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * x l ^ p ^ i‖ ≤ A ^ p ^ d := by
  have h0 : 0 ≤ A ^ p ^ d := by positivity
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0
  intro l _
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0
  intro i hi
  rw [norm_mul, norm_pow]
  have hp : p ^ i ≤ p ^ d :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by simpa [Nat.lt_succ_iff] using hi)
  calc ‖α l i b‖ * ‖x l‖ ^ p ^ i ≤ 1 * A ^ p ^ i :=
        mul_le_mul (hα l i b) (pow_le_pow_left₀ (norm_nonneg _) (hx l) _) (by positivity) zero_le_one
    _ ≤ A ^ p ^ d := by rw [one_mul]; exact pow_le_pow_right₀ hA hp

lemma GeneratorSystem.isRepresentative_monomial (H : GeneratorSystem K' s) (hβ : BasisData K' K1 s β) {h : MvPolynomial (Fin e) K'}
    (hh : ‖aeval s h‖ = 1) {δ k v : ℕ} {x : M} {B : ℝ} (hB : 1 ≤ B) (hxB : ‖x‖ ≤ B)
    (ϖ : K') (hϖ : ‖(ϖ : M)‖ = B) (hnear : NearFiber K' s β h δ k v x) :
    ∃ z : Fin r → MvPolynomial (Fin e) (localField K'), (∀ j, (z j).totalDegree ≤ k * δ + v) ∧
      representative K' s β (x / ϖ) (fun j => fractionalPart K' e (z j) / fractionalPart K' e (reduction K' h) ^ k) := by
  obtain ⟨Y, hY, hn⟩ := hnear
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB
  have hsum : ‖∑ j, β j * Y j‖ ≤ B := by
    rw [show ∑ j, β j * Y j = x - (x - ∑ j, β j * Y j) by ring]
    exact (norm_sub_le _ _).trans (max_le hxB (hn.le.trans hB))
  choose Z hdeg hZ using hY
  have hhk : ‖aeval s (h ^ k)‖ = 1 := by rw [map_pow, norm_pow, hh, one_pow]
  have hYj : ∀ j, ‖Y j‖ ≤ B := fun j =>
    (orthonormal_residueLift hβ H Y (fun j => ⟨Z j, h ^ k, hhk, by rw [hZ j, map_pow]⟩) j).trans hsum
  have hϖ0 : (ϖ : M) ≠ 0 := by intro h0; rw [h0, norm_zero] at hϖ; linarith
  set Z' : Fin r → MvPolynomial (Fin e) K' := fun j => C ϖ⁻¹ * Z j with hZ'd
  have hev : ∀ j, aeval s (Z' j) = (ϖ : M)⁻¹ * aeval s (Z j) := fun j => by
    rw [hZ'd, map_mul, aeval_C]; rfl
  have hYn : ∀ j, ‖aeval s (Z j)‖ = ‖Y j‖ := fun j => by
    rw [hZ j, norm_div, norm_pow, hh, one_pow, div_one]
  have hI : ∀ j, IntegralPart K' (Z' j) := fun j => H.isIntegralPolynomial_of_mem_unitBall _ (by
    rw [hev, norm_mul, norm_inv, hϖ, hYn, inv_mul_le_iff₀ hB0, mul_one]; exact hYj j)
  have hIh : IntegralPart K' h := ((H.norm_eq_one_iff h).1 hh).1
  set σ : Fin r → M := fun j => aeval s (Z' j) / aeval s (h ^ k) with hσd
  have hσ : ∀ j, MemScalars K' s (σ j) := fun j => ⟨Z' j, h ^ k, hI j, hhk, rfl⟩
  have hρ : ∀ j, radius K' s (σ j) = fractionalPart K' e (reduction K' (Z' j)) / fractionalPart K' e (reduction K' h) ^ k := fun j => by
    rw [H.residueProj_spec (hI j) hhk rfl, reduction_pow K' hIh, map_pow]
  refine ⟨fun j => reduction K' (Z' j), fun j => ?_, ?_⟩
  · refine (totalDegree_reduction_le K' _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]; exact hdeg j
  · have base := isRepresentative_exact (β := β) hσ
    have hf : (fun j => radius K' s (σ j)) = fun j => fractionalPart K' e (reduction K' (Z' j)) / fractionalPart K' e (reduction K' h) ^ k :=
      funext hρ
    rw [hf] at base
    refine isRepresentative_of_isClose base ?_
    have hσY : ∀ j, σ j = Y j / ϖ := fun j => by
      rw [hσd]; simp only; rw [hev, hZ j, map_pow]; field_simp
    have : x / ϖ - ∑ j, β j * σ j = (x - ∑ j, β j * Y j) / ϖ := by
      rw [sub_div, Finset.sum_div]; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [hσY, mul_div_assoc]
    rw [this, norm_div, hϖ, div_lt_one hB0]; exact lt_of_lt_of_le hn hB

lemma GeneratorSystem.isRepresentative_polynomial (H : GeneratorSystem K' s) {N c d : ℕ} (α : Fin N → ℕ → Fin c → M)
    (hα : ∀ l i b, ‖α l i b‖ ≤ 1) (γd : Fin c → Fin N → Fin r → Fin r → M)
    (hγd : ∀ b l i' j, MemScalars K' s (γd b l i' j))
    (hγda : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γd b l i' j‖ < 1)
    (X : Fin N → M) {A : ℝ} (hA : 1 < A) (hX : ∀ l, ‖X l‖ ≤ A) (ϖ : M) (hϖ : ‖ϖ‖ = A)
    (y : Fin N → Fin r → FunctionField K' e) (hy : ∀ l, representative K' s β (X l / ϖ) (y l)) (b : Fin c) :
    representative K' s β ((∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * X l ^ p ^ i) / ϖ ^ p ^ d)
      (fun j => ∑ l, ∑ i', radius K' s (γd b l i' j) * y l i' ^ p ^ d) := by
  have top := H.isRepresentative_top d (fun l => α l d b) (fun l => hα l d b) (γd b) (hγd b) (hγda b)
    (fun l => X l / ϖ) y hy
  refine isRepresentative_of_isClose top ?_
  have hA0 : 0 < A := lt_trans one_pos hA
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, norm_zero] at hϖ; linarith
  have : (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * X l ^ p ^ i) / ϖ ^ p ^ d -
      ∑ l, α l d b * (X l / ϖ) ^ p ^ d =
      ∑ l, ∑ i ∈ Finset.range d, α l i b * X l ^ p ^ i / ϖ ^ p ^ d := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l _
    rw [Finset.sum_range_succ, div_pow, add_div, Finset.sum_div]
    have : α l d b * X l ^ p ^ d / ϖ ^ p ^ d = α l d b * (X l ^ p ^ d / ϖ ^ p ^ d) := by ring
    rw [this]; ring
  rw [this]
  apply norm_sum_lt_one; intro l _; apply norm_sum_lt_one; intro i hi
  rw [Finset.mem_range] at hi
  have hp : p ^ i < p ^ d := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hi
  rw [norm_div, norm_mul, norm_pow, norm_pow, hϖ, div_lt_one (by positivity)]
  calc ‖α l i b‖ * ‖X l‖ ^ p ^ i ≤ 1 * A ^ p ^ i :=
        mul_le_mul (hα l i b) (pow_le_pow_left₀ (norm_nonneg _) (hX l) _) (by positivity) zero_le_one
    _ < A ^ p ^ d := by rw [one_mul]; exact pow_lt_pow_right₀ hA hp

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers
