import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AffineApproximation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [Fact p.Prime] [CharP P p]

lemma approx_coeff (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) (haff : AffineChart K' C a)
    {j : ℕ} (u : Fin j → K') (hopb : IsOrthogonalBasis p u) (A : Subring P) (hCA : ∀ x ∈ C, x ∈ A)
    {s : ℕ} (z : Fin s → P) {ε : ℝ} (hε : 0 ≤ ε)
    (hgen : ∀ (I : Fin j → Fin p) (J : Fin r → Fin p),
      approximation p A z ε (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a J))
    (cK : P) (hcK : cK ∈ K') (hcK1 : ‖cK‖ ≤ 1) (K : Fin r →₀ ℕ) :
    approximation p A z ε (cK * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨b, hb⟩ := hopb.1 ⟨cK, hcK⟩
  have hb1 : ∀ I, ‖(b I : P)‖ ≤ 1 := fun I => by
    have h := (hopb.2 b I).1
    rw [← hb] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp (h.trans hcK1)
  have hcP : cK = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * (b I : P) ^ p := by
    have := congrArg (fun x : K' => (x : P)) hb
    simpa [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial] using this
  have hKC : ∀ x ∈ K', x ∈ C := fun x hx => haff.2.2.1 hx
  rw [hcP, Finset.sum_mul]
  refine approx_sum hε _ _ fun I _ => ?_
  rw [monomial_split hp a K]
  set W := ∏ ν, a ν ^ (K ν / p)
  have hW : W ∈ C := C.prod_mem fun ν _ => C.pow_mem (haff.1 ν).1 _
  have hW1 : ‖W‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun ν _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (haff.1 ν).2)
  rw [show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * (b I : P) ^ p *
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a (fun ν => (⟨K ν % p, Nat.mod_lt _ hp⟩ : Fin p)) * W ^ p) =
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a (fun ν => (⟨K ν % p, Nat.mod_lt _ hp⟩ : Fin p))) *
        ((b I : P) * W) ^ p by ring]
  refine approx_mul_p hε (hgen I _) _ (hCA _ (C.mul_mem (hKC _ (b I).2) hW)) ?_
  rw [norm_mul]; exact mul_le_one₀ (hb1 I) (norm_nonneg _) hW1

lemma approx_C (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) (haff : AffineChart K' C a)
    {j : ℕ} (u : Fin j → K') (hopb : IsOrthogonalBasis p u) (A : Subring P) (hCA : ∀ x ∈ C, x ∈ A)
    {s : ℕ} (z : Fin s → P) {ε : ℝ} (hε : 0 < ε)
    (hgen : ∀ (I : Fin j → Fin p) (J : Fin r → Fin p),
      approximation p A z ε (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a J))
    (x : P) (hx : x ∈ C) (hx1 : ‖x‖ ≤ 1) : approximation p A z ε x := by
  obtain ⟨F, c, hc, hxF⟩ := affine_approx K' C a haff x hx ε hε
  rw [show x = (x - ∑ K ∈ F, c K * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K) + ∑ K ∈ F, c K * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K by ring]
  exact approx_add (approx_small hxF) (approx_sum hε.le _ _ fun K _ =>
    approx_coeff K' C a haff u hopb A hCA z hε.le hgen (c K) (hc K).1 ((hc K).2.trans hx1) K)

lemma approx_A (C : Subring P) (f : C) (hf1 : ‖(f : P)‖ = 1) (hf : (f : P) ≠ 0) {s : ℕ}
    (z : Fin s → P) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (happ : ∀ x ∈ C, ‖x‖ ≤ 1 → approximation p (localAlgebra C f hf) z ε x)
    (y : P) (hy : y ∈ localAlgebra C f hf) (hy1 : ‖y‖ ≤ 1) : approximation p (localAlgebra C f hf) z ε y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h := hy
  rw [← SetLike.mem_coe, coe_localSubalgebra, Metric.mem_closure_iff] at h
  obtain ⟨b, ⟨x, e, rfl⟩, hb⟩ := h ε hε
  rw [dist_eq_norm] at hb
  have hfE : ∀ n : ℕ, ‖(f : P) ^ n‖ = 1 := fun n => by rw [norm_pow, hf1, one_pow]
  have hx1 : ‖(x : P)‖ ≤ 1 := by
    have h2 := norm_sub y (y - (x : P) / (f : P) ^ e)
    rw [sub_sub_cancel, norm_div, hfE, div_one] at h2
    exact h2.trans (max_le hy1 (hb.le.trans hε1))
  have hpe : (p - 1) * e + e = e * p := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hid : (x : P) / (f : P) ^ e = ((x : P) * (f : P) ^ ((p - 1) * e)) * (((f : P) ^ e)⁻¹) ^ p := by
    rw [inv_pow, ← pow_mul, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← hpe, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf), one_mul]
  have hxx : (x : P) * (f : P) ^ ((p - 1) * e) ∈ C := C.mul_mem x.2 (C.pow_mem f.2 _)
  have key := approx_mul_p hε.le (happ _ hxx (by rw [norm_mul, hfE, mul_one]; exact hx1))
    (((f : P) ^ e)⁻¹) (inv_mem_localSubalgebra C f hf e) (by rw [norm_inv, hfE, inv_one])
  rw [← hid] at key
  rw [show y = (y - (x : P) / (f : P) ^ e) + (x : P) / (f : P) ^ e by ring]
  exact approx_add (approx_small hb.le) key
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
