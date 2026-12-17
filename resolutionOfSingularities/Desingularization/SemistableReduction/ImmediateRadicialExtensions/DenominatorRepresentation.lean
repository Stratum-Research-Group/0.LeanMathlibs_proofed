import Desingularization.CompleteValuedFields.IntegralBasisRepr
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialSolutionLattice

open Module

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.IntegralDegreeBound

theorem exists_denominator_repr_of_isIntegral_of_pBasis {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {j : ℕ} (u : Fin j → κ)
    (hsp : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, basisMonomial u I * c I ^ p)
    (hind : ∀ c : (Fin j → Fin p) → κ, ∑ I, basisMonomial u I * c I ^ p = 0 → c = 0)
    {e : ℕ} {F L : Type u} [Field F] [Field L] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] [Algebra F L] [Algebra (MvPolynomial (Fin e) κ) L]
    [IsScalarTower (MvPolynomial (Fin e) κ) F L] {f : ℕ} (b : Basis (Fin f) F L) :
    ∃ Δ : MvPolynomial (Fin e) κ, Δ ≠ 0 ∧ ∀ x : L, IsIntegral (MvPolynomial (Fin e) κ) x →
      ∃ c : Fin f → MvPolynomial (Fin e) κ, ∀ a,
        algebraMap _ F Δ * b.repr x a = algebraMap _ F (c a) := by
  classical
  have : CharP F p := charP_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin e) κ) F).comp MvPolynomial.C)
    ((IsFractionRing.injective (MvPolynomial (Fin e) κ) F).comp (MvPolynomial.C_injective (Fin e) κ)) p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have : FiniteDimensional F L := Module.Finite.of_basis b
  set Ls := separableClosure F L
  have : CharP Ls p := charP_of_injective_algebraMap (algebraMap F Ls).injective p
  have : FiniteDimensional Ls L := inferInstance
  have hq := IsPurelyInseparable.exponent_def' Ls p (L := L)
  set d := IsPurelyInseparable.exponent Ls L
  set R := MvPolynomial (Fin e) κ
  have : IsScalarTower R F Ls := inferInstance
  obtain ⟨β, D, hD0, hD⟩ := Desingularization.NonarchimedeanAnalysis.Homogenization.exists_basis_mul_repr_integral_of_isIntegral (R := R) (K := F) (E := Ls)
  have hbq : ∀ a, ∃ w : Ls, (w : L) = b a ^ p ^ d := fun a => by
    obtain ⟨w, hw⟩ := hq (b a); exact ⟨w, hw⟩
  choose bq hbq using hbq
  have hpow : ∀ yy : Fin f → F, ((∑ a, yy a • b a) ^ p ^ d : L) = ((∑ a, yy a ^ p ^ d • bq a : Ls) : L) := by
    intro yy
    rw [sum_pow_char_pow]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_pow, hbq]
  set A : Fin f → Fin (finrank F Ls) → F := fun a k => algebraMap R F D * β.repr (bq a) k
  have hA : ∀ (yy : Fin f → F) k, ∑ a, A a k * yy a ^ p ^ d =
      algebraMap R F D * β.repr (∑ a, yy a ^ p ^ d • bq a) k := by
    intro yy k
    simp only [A, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hD0' : algebraMap R F D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hD0
  have hanis : ∀ yy : Fin f → F, (∀ k, ∑ a, A a k * yy a ^ p ^ d = 0) → yy = 0 := by
    intro yy h
    have h1 : (∑ a, yy a ^ p ^ d • bq a : Ls) = 0 := by
      apply β.repr.injective
      ext k
      have := h k
      rw [hA, mul_eq_zero] at this
      simpa [hD0'] using this
    have h2 : (∑ a, yy a • b a : L) = 0 := by
      have := hpow yy
      rw [h1] at this
      exact (by simpa using this : _ ∧ _).1
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent yy h2)
  obtain ⟨Δ, C, t, lam, lev, π, hΔ0, -, -, h3⟩ :=
    polynomialSolutionLatticeFG (p := p) κ j u hsp hind e f (finrank F Ls) d F A hanis
  refine ⟨Δ, hΔ0, fun x hx => ?_⟩
  set yy := b.repr x
  obtain ⟨xq, hxq⟩ := hq x
  have hxq' : xq = ∑ a, yy a ^ p ^ d • bq a := by
    apply Subtype.ext
    rw [← hpow, b.sum_repr]
    exact hxq
  have hxi : IsIntegral R xq := by
    have h1 : IsIntegral R (x ^ p ^ d) := hx.pow _
    rw [← hxq] at h1
    exact (isIntegral_algHom_iff ((IsScalarTower.toAlgHom F Ls L).restrictScalars R)
      (algebraMap Ls L).injective).1 h1
  choose z hz using hD xq hxi
  have hz' : ∀ k, ∑ a, A a k * yy a ^ p ^ d = algebraMap R F (z k) := by
    intro k; rw [hA, ← hxq', hz]
  have hdeg : ∀ k, (z k).totalDegree ≤ p ^ d * ∑ k', (z k').totalDegree := fun k =>
    (Finset.single_le_sum (f := fun k' => (z k').totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans (Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos d))
  obtain ⟨g, -, hg⟩ := h3 _ yy z hz' hdeg
  have hΔ0' : algebraMap R F Δ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hΔ0
  refine ⟨fun a => ∑ i, g i * lam i a, fun a => ?_⟩
  rw [hg a, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hΔ0'' : algebraMap (MvPolynomial (Fin e) κ) F Δ ≠ 0 := hΔ0'
  rw [map_mul]
  field_simp

end Desingularization.SemistableReduction.AlgClosedValuedFields.IntegralDegreeBound
