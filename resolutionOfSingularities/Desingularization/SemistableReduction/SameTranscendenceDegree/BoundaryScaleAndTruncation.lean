import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangeAndTaylorPrinciples
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.BoundaryScaling
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem aeval_le_one_and_aeval_sub_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {s : ℕ} {W W1 : Fin s → Ω}
    (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1) (P : MvPolynomial (Fin s) k) :
    w (MvPolynomial.aeval W P) ≤ 1 ∧ w (MvPolynomial.aeval W1 P - MvPolynomial.aeval W P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, sub_self, map_zero, zero_lt_one, and_true]
    by_cases h : c = 0
    · simp [h]
    · exact (hw c h).le
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add]; exact (w.map_add _ _).trans (max_le hp.1 hq.1)
    · rw [map_add, map_add, add_sub_add_comm]
      exact (w.map_add _ _).trans_lt (max_lt hp.2 hq.2)
  | mul_X p n hp =>
    have h1 : w (W1 n) ≤ 1 := by
      have : W1 n = (W1 n - W n) + W n := by ring
      rw [this]; exact (w.map_add _ _).trans (max_le (hc n).le (hW n))
    refine ⟨?_, ?_⟩
    · rw [map_mul, MvPolynomial.aeval_X, map_mul]; exact mul_le_one' hp.1 (hW n)
    · rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      have : MvPolynomial.aeval W1 p * W1 n - MvPolynomial.aeval W p * W n =
          (MvPolynomial.aeval W1 p - MvPolynomial.aeval W p) * W1 n +
            MvPolynomial.aeval W p * (W1 n - W n) := by ring
      rw [this]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hp.2 h1
      · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hp.1 zero_le (hc n)

theorem algebraicIndependentResidues_of_sub_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {s : ℕ} {W W1 : Fin s → Ω}
    (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1) (h : Desingularization.AlgebraicIndependentResidues k w W) :
    Desingularization.AlgebraicIndependentResidues k w W1 := by
  intro P hP
  have h0 := h P hP
  obtain ⟨-, h2⟩ := aeval_le_one_and_aeval_sub_lt_one hw hW hc P
  have : MvPolynomial.aeval W1 P =
      MvPolynomial.aeval W P + (MvPolynomial.aeval W1 P - MvPolynomial.aeval W P) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left, h0]
  rwa [h0]

theorem multiplicativelyIndependentValues_of_valuation_eq {m : ℕ} {x x' : Fin m → Ω} (h : ∀ i, w (x' i) = w (x i)) (hx : Desingularization.MultiplicativelyIndependentValues w x) :
    Desingularization.MultiplicativelyIndependentValues w x' := by
  refine ⟨fun i hi => hx.1 i ?_, fun a ha => hx.2 a ?_⟩
  · have := h i; rw [hi, map_zero] at this; exact (w.zero_iff).1 this.symm
  · simpa only [h] using ha

theorem isAlgebraic_of_eval_eq_zero {F : IntermediateField k Ω} {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ F)
    (h0 : f ≠ 0) {c : Ω} (hc : f.eval c = 0) : IsAlgebraic F c := by
  obtain ⟨g, hg⟩ := (mem_lifts f).1 ((lifts_iff_coeff_lifts (f := algebraMap F Ω) f).2
    fun n => ⟨⟨_, hf n⟩, rfl⟩)
  refine ⟨g, ?_, ?_⟩
  · rintro rfl; simp at hg; exact h0 hg.symm
  · rw [aeval_def, eval₂_eq_eval_map, hg, hc]

noncomputable def algebraicClosureRestrictScalars (F : IntermediateField k Ω) : IntermediateField k Ω :=
  (algebraicClosure F Ω).restrictScalars k

theorem mem_algebraicClosureRestrictScalars_iff {F : IntermediateField k Ω} {x : Ω} : x ∈ algebraicClosureRestrictScalars F ↔ IsIntegral F x := Iff.rfl

theorem le_algebraicClosureRestrictScalars (F : IntermediateField k Ω) : F ≤ algebraicClosureRestrictScalars F := fun x hx =>
  mem_algebraicClosureRestrictScalars_iff.2 (isIntegral_algebraMap (R := F) (A := Ω) (x := ⟨x, hx⟩))

theorem mem_algebraicClosureRestrictScalars_of_eval_eq_zero {F : IntermediateField k Ω} {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ F)
    (h0 : f ≠ 0) {c : Ω} (hc : f.eval c = 0) : c ∈ algebraicClosureRestrictScalars F :=
  mem_algebraicClosureRestrictScalars_iff.2 (isAlgebraic_of_eval_eq_zero hf h0 hc).isIntegral

theorem eval_mem_of_coeff_mem {B : Subalgebra k Ω} {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ B) {x : Ω} (hx : x ∈ B) :
    f.eval x ∈ B := by
  rw [eval_eq_sum_range]; exact sum_mem fun n _ => mul_mem (hf n) (pow_mem hx n)

theorem exists_eval_eq_trunc_eval_add_pow_mul (R : Subalgebra k Ω) (Θ : R →ₐ[k] PowerSeries Ω) (T U : Ω) (N : ℕ)
    (Rp : Subalgebra k Ω) (hT : T ∈ Rp)
    (hrem : ∀ g : R, ∃ r ∈ Rp, (g : Ω) = (PowerSeries.trunc N (Θ g)).eval U + U ^ N * r)
    (φ : Polynomial R) : ∃ s ∈ Rp, (φ.map R.val.toRingHom).eval T =
      (PowerSeries.trunc N (φ.eval₂ Θ.toRingHom (PowerSeries.C T))).eval U + U ^ N * s := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨s1, hs1, e1⟩ := hp
    obtain ⟨s2, hs2, e2⟩ := hq
    refine ⟨s1 + s2, add_mem hs1 hs2, ?_⟩
    rw [Polynomial.map_add, eval_add, eval₂_add, map_add, eval_add, e1, e2]; ring
  | monomial n c =>
    obtain ⟨s, hs, e⟩ := hrem c
    refine ⟨s * T ^ n, mul_mem hs (pow_mem hT n), ?_⟩
    have h1 : ((monomial n c).map R.val.toRingHom).eval T = (c : Ω) * T ^ n := by simp
    rw [h1, eval₂_monomial, ← map_pow, PowerSeries.trunc_mul_C, eval_mul, eval_C, e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

theorem coeff_eval₂_C_mem (R : Subalgebra k Ω) (Θ : R →ₐ[k] PowerSeries Ω) (T : Ω) (B : Subalgebra k Ω)
    (hT : T ∈ B) (hΘ : ∀ g n, PowerSeries.coeff n (Θ g) ∈ B) (φ : Polynomial R) (m : ℕ) :
    PowerSeries.coeff m (φ.eval₂ Θ.toRingHom (PowerSeries.C T)) ∈ B := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [eval₂_monomial, ← map_pow, PowerSeries.coeff_mul_C]
    exact mul_mem (hΘ c m) (pow_mem hT n)

theorem coeff_trunc_mem {B : Subalgebra k Ω} {F : PowerSeries Ω} (hF : ∀ m, PowerSeries.coeff m F ∈ B)
    (N m : ℕ) : (PowerSeries.trunc N F).coeff m ∈ B := by
  rw [PowerSeries.coeff_trunc]; split_ifs
  · exact hF m
  · exact B.zero_mem

theorem eval_trunc_two (F : PowerSeries Ω) (U : Ω) :
    (PowerSeries.trunc 2 F).eval U = PowerSeries.coeff 0 F + PowerSeries.coeff 1 F * U := by
  have : PowerSeries.trunc 2 F =
      Polynomial.C (PowerSeries.coeff 0 F) + Polynomial.C (PowerSeries.coeff 1 F) * X := by
    ext m; rw [PowerSeries.coeff_trunc]
    rcases m with _ | _ | m <;> simp [coeff_C, coeff_X]
  rw [this]; simp

theorem potential_le_rootCount {l : IntermediateField k Ω} {U : Ω} {ψ : Polynomial Ω} :
    potential w l U ψ ≤ rootCount ψ (fun τ => w τ ≤ w U) := by
  classical
  unfold potential rootCount
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun τ hτ => ?_)
  have h0 := hτ 0 l.zero_mem
  rw [sub_zero] at h0
  have : τ = U - (U - τ) := by ring
  rw [this]; exact (w.map_sub _ _).trans (max_le le_rfl h0.le)

theorem aeval_mem_of_forall_mem {ι : Type} {B : Subalgebra k Ω} {t : ι → Ω} (ht : ∀ j, t j ∈ B)
    (P : MvPolynomial ι k) : MvPolynomial.aeval t P ∈ B := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact B.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p n hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (ht n)

theorem le_one_of_sub_le_one {x y : Ω} (hx : w x ≤ 1) (h : w (y - x) ≤ 1) : w y ≤ 1 := by
  have : y = (y - x) + x := by ring
  rw [this]; exact (w.map_add _ _).trans (max_le h hx)

section
variable {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.CoordinateIndex)

theorem updateCoord_self (z : Ω) : updateCoord S i z i = z := by simp [updateCoord]

theorem updateCoord_of_ne (z : Ω) {j : S.CoordinateIndex} (h : j ≠ i) : updateCoord S i z j = S.coordinates j := by simp [updateCoord, h]

theorem updateCoord_of_forall_ne {P : Ω → Prop} (z : Ω) (hz : P z) (ht : ∀ j, j ≠ i → P (S.coordinates j)) (j : S.CoordinateIndex) :
    P (updateCoord S i z j) := by
  rcases eq_or_ne j i with rfl | h
  · rw [updateCoord_self]; exact hz
  · rw [updateCoord_of_ne S i z h]; exact ht j h

theorem valuation_boundaryScaleAt_eq_and_pos_and_le_one (w₀ : Ω) (δ : ℝ≥0) (hδ : δ ≤ 1) (h : w (S.coordinates i - w₀) < w (S.logNormalizer i) * δ) :
    w (boundaryScaleAt S i w₀) = w (S.logNormalizer i) ∧ 0 < w (S.logNormalizer i) ∧ w (S.logNormalizer i) ≤ 1 := by
  rcases i with j0 | j0
  · have hx := S.x_mem j0
    have hx0 : 0 < w (S.x j0) := (w.pos_iff).2 (S.monomialCoordinates_ne_zero j0)
    have h' : w (S.x j0 - w₀) < w (S.x j0) * δ := h
    have h1 : w (w₀ - S.x j0) < w (S.x j0) := by
      rw [w.map_sub_swap]; exact h'.trans_le (mul_le_of_le_one_right zero_le hδ)
    exact ⟨w.map_eq_of_sub_lt h1, hx0, hx.2.le⟩
  · simp [boundaryScaleAt, MonomialChart.logNormalizer]

theorem boundaryScaleAt_of_eq_inl (w₀ : Ω) (j0 : Fin S.r) (h : i = Sum.inl j0) : boundaryScaleAt S i w₀ = w₀ ∧ S.logNormalizer i = S.x j0 := by
  subst h; exact ⟨rfl, rfl⟩

end

end Desingularization.SemistableReduction.GoodCharts.BoundaryScaling
