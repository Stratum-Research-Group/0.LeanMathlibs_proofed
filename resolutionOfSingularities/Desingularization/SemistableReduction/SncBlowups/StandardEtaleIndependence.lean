import Mathlib
open Polynomial
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordIsNormal

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]
variable {B : Type*} [CommRing B] [Algebra (MvPolynomial ι k) B] [Algebra (MvPolynomial ι k) K]

theorem isAlgebraic_adjoin_of_isStandardEtale [Algebra.IsStandardEtale (MvPolynomial ι k) B] (t : ι → K)
    (hPK : ∀ q, algebraMap (MvPolynomial ι k) K q = MvPolynomial.aeval t q)
    (χ : B →ₐ[MvPolynomial ι k] K) (hgen : ∀ x : K, ∃ a b : B, χ b ≠ 0 ∧ x = χ a / χ b) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range t)) K := by
  classical
  set S₀ := Algebra.adjoin k (Set.range t)
  let M := Subalgebra.algebraicClosure S₀ K
  have hP : ∀ q : MvPolynomial ι k, algebraMap (MvPolynomial ι k) K q ∈ M := by
    intro q
    have hq : MvPolynomial.aeval t q ∈ S₀ := by
      simp only [S₀, Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩
    rw [hPK]
    exact isAlgebraic_algebraMap (⟨_, hq⟩ : S₀)
  let g : MvPolynomial ι k →+* S₀ :=
    (MvPolynomial.aeval (fun i => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : S₀))).toRingHom
  have hg : (algebraMap S₀ K).comp g = algebraMap (MvPolynomial ι k) K := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [g, hPK]
    · intro i; simp [g, hPK]
  let Pr := (Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := MvPolynomial ι k) (S := B)).some
  have hx : χ Pr.x ∈ M := by
    refine (IsIntegral.isAlgebraic ⟨Pr.f.map g, Pr.monic_f.map g, ?_⟩)
    rw [Polynomial.eval₂_map, hg, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
      Pr.hasMap.1, map_zero]
  have hpol : ∀ q : Polynomial (MvPolynomial ι k), Polynomial.aeval (χ Pr.x) q ∈ M := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C]; exact hP a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a _ =>
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact mul_mem (hP a) (pow_mem hx _)
  have hinv : ∀ y ∈ M, y⁻¹ ∈ M := fun y hy => IsAlgebraic.inv_iff.mpr hy
  have hB : ∀ b : B, χ b ∈ M := by
    intro b
    obtain ⟨p, n, hp⟩ := Pr.exists_mul_aeval_x_g_pow_eq_aeval_x b
    have h1 := congrArg χ hp
    rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h1
    have hne : Polynomial.aeval (χ Pr.x) Pr.g ≠ 0 := by
      rw [Polynomial.aeval_algHom_apply]
      exact (Pr.hasMap.2.map χ).ne_zero
    have : χ b = Polynomial.aeval (χ Pr.x) p * (Polynomial.aeval (χ Pr.x) Pr.g ^ n)⁻¹ := by
      rw [← h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), mul_one]
    rw [this]
    exact mul_mem (hpol p) (hinv _ (pow_mem (hpol _) _))
  constructor
  intro y
  obtain ⟨a, b, hb, rfl⟩ := hgen y
  rw [div_eq_mul_inv]
  exact mul_mem (hB a) (hinv _ (hB b))

theorem algebraicIndependent_of_isStandardEtale [Algebra.IsStandardEtale (MvPolynomial ι k) B] (t : ι → K)
    (hPK : ∀ q, algebraMap (MvPolynomial ι k) K q = MvPolynomial.aeval t q)
    (χ : B →ₐ[MvPolynomial ι k] K) (hgen : ∀ x : K, ∃ a b : B, χ b ≠ 0 ∧ x = χ a / χ b)
    (hdim : Algebra.trdeg k K = (Fintype.card ι : Cardinal)) : AlgebraicIndependent k t := by
  have := isAlgebraic_adjoin_of_isStandardEtale t hPK χ hgen
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k t
    (by simp [hdim])).1
end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordIsNormal
