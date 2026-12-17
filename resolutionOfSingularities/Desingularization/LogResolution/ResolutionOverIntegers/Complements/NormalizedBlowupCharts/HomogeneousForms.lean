import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Homogenization
open MvPolynomial

section
variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem aeval_mul_of_isHomogeneous {φ : MvPolynomial σ R} {e : ℕ} (hφ : φ.IsHomogeneous e) (t : S) (x : σ → S) :
    aeval (fun i => t * x i) φ = t ^ e * aeval x φ := by
  classical
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : (∑ i ∈ m.support, m i) = e := by
    have := hφ (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum] at this
    simpa using this
  rw [Finsupp.prod, Finsupp.prod]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hw]; ring

noncomputable def homogenize (a : σ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ j ∈ Finset.range (P.totalDegree + 1), X a ^ (P.totalDegree - j) * homogeneousComponent j P

theorem isHomogeneous_homogenize (a : σ) (P : MvPolynomial σ R) : (homogenize a P).IsHomogeneous P.totalDegree := by
  apply IsHomogeneous.sum; intro j hj
  have hj' : j ≤ P.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have := (isHomogeneous_X_pow (R := R) a (P.totalDegree - j)).mul (homogeneousComponent_isHomogeneous j P)
  rwa [Nat.sub_add_cancel hj'] at this

theorem aeval_homogenize (a : σ) (P : MvPolynomial σ R) (x : σ → S) (hx : x a = 1) :
    aeval x (homogenize a P) = aeval x P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [homogenize, map_sum, hx]
end

section
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem aeval_div_mem_projectiveChart {N : ℕ} (s : Fin (N + 1) → K) (b : Fin (N + 1)) (G : MvPolynomial (Fin (N + 1)) Λ) :
    aeval (fun i => s i / s b) G ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) s b := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart
  rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩

theorem exists_isHomogeneous_aeval_eq_of_mem_projectiveChart {N : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) {a : Fin (N + 1)} {x : K}
    (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) s a) :
    ∃ (H : MvPolynomial (Fin (N + 1)) Λ) (e : ℕ), H.IsHomogeneous e ∧
      ∀ b, aeval (fun i => s i / s b) H = (s a / s b) ^ e * x := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart at hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨P, rfl⟩ := hx
  refine ⟨homogenize a P, P.totalDegree, isHomogeneous_homogenize a P, fun b => ?_⟩
  have hf : (fun i => s i / s b) = fun i => (s a / s b) * (s i / s a) := by
    funext i; field_simp [hs a, hs b]
  rw [hf, aeval_mul_of_isHomogeneous (isHomogeneous_homogenize a P), aeval_homogenize a P _ (div_self (hs a))]
  rfl
end

end Homogenization

universe u
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization MvPolynomial

namespace Homogenization
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem isUnitIn_left_of_mul {R : Subalgebra Λ K} {x y : K} (h : IsUnitIn R (x * y)) (hx : x ∈ R) (hy : y ∈ R) : IsUnitIn R x := by
  obtain ⟨-, h0, hi⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
  rw [this]; exact R.mul_mem hy hi

theorem isUnitIn_one (R : Subalgebra Λ K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem le_of_mem_spec (hB : ChartAxioms Λ) [FaithfulSMul Λ K] {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem projectiveChart_le_of_div_mem [FaithfulSMul Λ K] {N : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) {R : Subalgebra Λ K} {a b : Fin (N + 1)}
    (hb : projectiveChart (k := Λ) s b ≤ R) (hab : s b / s a ∈ R) : projectiveChart (k := Λ) s a ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  have : s i / s a = s i / s b * (s b / s a) := by field_simp [hs a, hs b]
  show s i / s a ∈ R
  rw [this]; exact R.mul_mem (hb (ExistsClosedEmbeddingIntoAmbient.div_mem_projectiveChart s b i)) hab
end Homogenization

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
