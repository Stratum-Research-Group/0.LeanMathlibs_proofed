import Mathlib

namespace Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox

open MvPolynomial

theorem finite_setOf_eq_eval_sum_C_mul_pow_char {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] {ι : Type} [Finite ι] {J : Type*} [Fintype J]
    (τ : J → Ω) (G : ι → J → MvPolynomial ι Ω) :
    {y : ι → Ω | ∀ i, y i = eval y (∑ I, C (τ I) * G i I ^ p)}.Finite := by
  classical
  let 𝔞 : Ideal (MvPolynomial ι Ω) := Ideal.span (Set.range fun i => X i - ∑ I, C (τ I) * G i I ^ p)
  let B := MvPolynomial ι Ω ⧸ 𝔞
  let π : MvPolynomial ι Ω →ₐ[Ω] B := Ideal.Quotient.mkₐ Ω 𝔞
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective Ω 𝔞
  have hp0 : (p : B) = 0 := by
    rw [← map_natCast (algebraMap Ω B), CharP.cast_eq_zero, map_zero]
  have hX : ∀ i, KaehlerDifferential.D Ω B (π (X i)) = 0 := by
    intro i
    have : π (X i) = π (∑ I, C (τ I) * G i I ^ p) :=
      Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
    rw [this, map_sum, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [map_mul, map_pow, algHom_C, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap, smul_zero,
      add_zero, ← Nat.cast_smul_eq_nsmul B, hp0, zero_smul, smul_zero]
  have hD : ∀ b : B, KaehlerDifferential.D Ω B b = 0 := by
    intro b
    obtain ⟨F, rfl⟩ := hπ b
    induction F using MvPolynomial.induction_on with
    | C a => rw [algHom_C, Derivation.map_algebraMap]
    | add F G hF hG => rw [map_add, map_add, hF, hG, add_zero]
    | mul_X F i hF => rw [map_mul, Derivation.leibniz, hF, hX, smul_zero, smul_zero, add_zero]
  have hsub : Subsingleton (KaehlerDifferential Ω B) := by
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D Ω B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    have : Submodule.span B (Set.range (KaehlerDifferential.D Ω B)) ≤ ⊥ := by
      rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact hD b
    exact this hω
  haveI : Algebra.FormallyUnramified Ω B := ⟨hsub⟩
  haveI : Algebra.FiniteType Ω B := Algebra.FiniteType.of_surjective π hπ
  haveI : Module.Finite Ω B := Algebra.FormallyUnramified.finite_of_free Ω B
  haveI : Finite (B →ₐ[Ω] Ω) := Finite.of_fintype _
  refine (Set.finite_range fun φ : B →ₐ[Ω] Ω => fun i => φ (π (X i))).subset fun y hy => ?_
  have hk : ∀ a ∈ 𝔞, aeval y a = 0 := by
    intro a ha
    have : 𝔞 ≤ RingHom.ker (aeval y : MvPolynomial ι Ω →ₐ[Ω] Ω).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      change aeval y (X i - ∑ I, C (τ I) * G i I ^ p) = 0
      rw [map_sub, aeval_X, sub_eq_zero, aeval_eq_eval]
      exact hy i
    exact this ha
  refine ⟨Ideal.Quotient.liftₐ 𝔞 (aeval y) hk, funext fun i => ?_⟩
  change Ideal.Quotient.liftₐ 𝔞 (aeval y) hk (Ideal.Quotient.mk 𝔞 (X i)) = y i
  simp

theorem exists_mem_closedBall_apply_eq_self_of_half_contraction {E : Type*} [MetricSpace E] [CompleteSpace E] (f : E → E) (x : E) {r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ y ∈ Metric.closedBall x r, ∀ y' ∈ Metric.closedBall x r, dist (f y) (f y') ≤ dist y y' / 2)
    (h2 : dist (f x) x ≤ r / 2) : ∃ y ∈ Metric.closedBall x r, f y = y := by
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr
  have hm : Set.MapsTo f (Metric.closedBall x r) (Metric.closedBall x r) := fun y hy => by
    have := h1 y hy x hx
    have h3 : dist y x ≤ r := hy
    have := dist_triangle (f y) (f x) x
    exact Metric.mem_closedBall.2 (by linarith)
  have hc : ContractingWith (1 / 2 : NNReal) (hm.restrict f _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    have := h1 y y.2 y' y'.2
    change dist (f y) (f y') ≤ _ * dist (y : E) y'
    push_cast
    linarith
  obtain ⟨y, hy, hfix, -⟩ :=
    ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm hc hx (edist_ne_top _ _)
  exact ⟨y, hy, hfix⟩

end Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox
