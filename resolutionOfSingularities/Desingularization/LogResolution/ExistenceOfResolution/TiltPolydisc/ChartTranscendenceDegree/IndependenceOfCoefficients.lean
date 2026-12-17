import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.DegreeBound
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.MvPolynomial.Ideal
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.IndependenceOfCoefficients
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_ringHom_zmod_ker_le_span_p (Λ : Type*) [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] (p : ℕ) [hp : Fact p.Prime]
    (hM : ∀ m ∈ M, ¬ (p : ℤ) ∣ m) : ∃ φ : Λ →+* ZMod p, ∀ x, φ x = 0 → x ∈ Ideal.span {(p : Λ)} := by
  have hu : ∀ y : M, IsUnit ((Int.castRingHom (ZMod p)) y) := by
    intro y
    apply Ne.isUnit
    rw [eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hM y.1 y.2
  refine ⟨IsLocalization.lift (M := M) hu, fun x hx => ?_⟩
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  have h1 := IsLocalization.mk'_spec Λ a m
  have h2 : (Int.castRingHom (ZMod p)) a = 0 := by
    rw [← IsLocalization.lift_eq (M := M) (S := Λ) hu a, ← h1, map_mul, hx, zero_mul]
  rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨b, rfl⟩ := h2
  rw [Ideal.mem_span_singleton']
  refine ⟨IsLocalization.mk' Λ b m, ?_⟩
  show IsLocalization.mk' Λ b m * (p : Λ) = IsLocalization.mk' Λ ((p : ℤ) * b) m
  rw [mul_comm, ← IsLocalization.mul_mk'_eq_mk'_of_mul]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.algebraicIndependent_of_coeff_mem_span {Λ D ι : Type*} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CommRing D] [IsDomain D]
    [Algebra Λ D] (x : ι → D) (q : Λ) (hq : Ideal.span {q} ≠ ⊤) (hqD : algebraMap Λ D q ≠ 0)
    (hstep : ∀ R : MvPolynomial ι Λ, MvPolynomial.aeval x R = 0 → ∀ s, R.coeff s ∈ Ideal.span {q}) :
    AlgebraicIndependent Λ x := by
  have key : ∀ k : ℕ, ∀ R : MvPolynomial ι Λ, MvPolynomial.aeval x R = 0 →
      ∀ s, R.coeff s ∈ Ideal.span {q} ^ k := by
    intro k
    induction k with
    | zero => intro R _ s; simp
    | succ k ih =>
      intro R hR s
      have hmem : R ∈ Ideal.map (MvPolynomial.C : Λ →+* MvPolynomial ι Λ) (Ideal.span {q}) :=
        MvPolynomial.mem_map_C_iff.mpr (hstep R hR)
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hmem
      obtain ⟨R', hR'⟩ := hmem
      have hR'0 : MvPolynomial.aeval x R' = 0 := by
        rw [← hR', map_mul, MvPolynomial.aeval_C] at hR
        exact (mul_eq_zero.mp hR).resolve_right hqD
      rw [← hR', mul_comm, MvPolynomial.coeff_C_mul, mul_comm, pow_succ]
      exact Ideal.mul_mem_mul (ih R' hR'0 s) (Ideal.mem_span_singleton_self q)
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro R hR
  ext s
  have hm : R.coeff s ∈ ⨅ k : ℕ, Ideal.span {q} ^ k := Ideal.mem_iInf.mpr (fun k => key k R hR s)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ hq] at hm
  simpa using hm

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.IndependenceOfCoefficients
