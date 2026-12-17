import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LaurentChartCoordProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick MvPolynomial
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {r : ℕ}

def IsPolynomialWithCoeffsIn (I : Set K) (z : Fin r → K') (y : K') : Prop :=
  ∃ q : MvPolynomial (Fin r) K, (∀ m, q.coeff m ∈ I) ∧ aeval z q = y

structure IsSubmoduleCarrier (A : Subalgebra Λ K) (I : Set K) : Prop where
  zero : (0 : K) ∈ I
  add : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I
  mul : ∀ a ∈ A, ∀ x ∈ I, a * x ∈ I

theorem isSubmoduleCarrier_self (A : Subalgebra Λ K) : IsSubmoduleCarrier A (A : Set K) :=
  ⟨A.zero_mem, fun _ hx _ hy => A.add_mem hx hy, fun _ ha _ hx => A.mul_mem ha hx⟩

theorem isPolynomialWithCoeffsIn_algebraMap {I : Set K} (z : Fin r → K') (hI0 : (0 : K) ∈ I) {x : K} (hx : x ∈ I) :
    IsPolynomialWithCoeffsIn I z (algebraMap K K' x) :=
  ⟨C x, fun m => by rw [coeff_C]; split_ifs <;> assumption, by rw [aeval_C]⟩

theorem isPolynomialWithCoeffsIn_coord (A : Subalgebra Λ K) (z : Fin r → K') (i : Fin r) : IsPolynomialWithCoeffsIn (A : Set K) z (z i) :=
  ⟨X i, fun m => by rw [coeff_X']; split_ifs; exacts [A.one_mem, A.zero_mem], by rw [aeval_X]⟩

theorem isPolynomialWithCoeffsIn_add {I : Set K} {z : Fin r → K'} (hI : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) {y₁ y₂ : K'}
    (h₁ : IsPolynomialWithCoeffsIn I z y₁) (h₂ : IsPolynomialWithCoeffsIn I z y₂) : IsPolynomialWithCoeffsIn I z (y₁ + y₂) := by
  obtain ⟨q₁, hq₁, rfl⟩ := h₁
  obtain ⟨q₂, hq₂, rfl⟩ := h₂
  exact ⟨q₁ + q₂, fun m => by rw [MvPolynomial.coeff_add_apply]; exact hI _ (hq₁ m) _ (hq₂ m), by rw [map_add]⟩

theorem isPolynomialWithCoeffsIn_mul {A : Subalgebra Λ K} {I : Set K} {z : Fin r → K'} (hI : IsSubmoduleCarrier A I) {y₁ y₂ : K'}
    (h₁ : IsPolynomialWithCoeffsIn (A : Set K) z y₁) (h₂ : IsPolynomialWithCoeffsIn I z y₂) : IsPolynomialWithCoeffsIn I z (y₁ * y₂) := by
  obtain ⟨q₁, hq₁, rfl⟩ := h₁
  obtain ⟨q₂, hq₂, rfl⟩ := h₂
  refine ⟨q₁ * q₂, fun m => ?_, by rw [map_mul]⟩
  rw [coeff_mul]
  exact Finset.sum_induction _ (· ∈ I) (fun a b ha hb => hI.add a ha b hb) hI.zero
    fun x _ => hI.mul _ (hq₁ _) _ (hq₂ _)

theorem isPolynomialWithCoeffsIn_one (A : Subalgebra Λ K) (z : Fin r → K') : IsPolynomialWithCoeffsIn (A : Set K) z 1 := by
  have := isPolynomialWithCoeffsIn_algebraMap (I := (A : Set K)) z A.zero_mem A.one_mem
  rwa [map_one] at this

theorem isPolynomialWithCoeffsIn_prod_coord (A : Subalgebra Λ K) (z : Fin r → K') (s : Finset (Fin r)) :
    IsPolynomialWithCoeffsIn (A : Set K) z (∏ j ∈ s, z j) :=
  Finset.prod_induction _ (IsPolynomialWithCoeffsIn (A : Set K) z) (fun _ _ ha hb => isPolynomialWithCoeffsIn_mul (isSubmoduleCarrier_self A) ha hb)
    (isPolynomialWithCoeffsIn_one A z) fun j _ => isPolynomialWithCoeffsIn_coord A z j

theorem isPolynomialWithCoeffsIn_coordProd_pow (A : Subalgebra Λ K) (z : Fin r → K') (n : ℕ) : IsPolynomialWithCoeffsIn (A : Set K) z (coordProd z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isPolynomialWithCoeffsIn_one A z
  | succ n ih => rw [pow_succ]; exact isPolynomialWithCoeffsIn_mul (isSubmoduleCarrier_self A) ih (isPolynomialWithCoeffsIn_prod_coord A z _)

theorem isPolynomialWithCoeffsIn_mul_coordProd_pow {A : Subalgebra Λ K} {I : Set K} {z : Fin r → K'} (hI : IsSubmoduleCarrier A I) {y : K'}
    (h : IsPolynomialWithCoeffsIn I z y) (n : ℕ) : IsPolynomialWithCoeffsIn I z (y * coordProd z ^ n) := by
  rw [mul_comm]
  exact isPolynomialWithCoeffsIn_mul hI (isPolynomialWithCoeffsIn_coordProd_pow A z n) h

theorem exists_isPolynomialWithCoeffsIn_mul_coordProd_pow (A : Subalgebra Λ K) (z : Fin r → K') (hz : AlgebraicIndependent K z) {s : K'}
    (hs : s ∈ laurentChart A z) : ∃ N : ℕ, IsPolynomialWithCoeffsIn (A : Set K) z (s * coordProd z ^ N) := by
  unfold laurentChart at hs
  induction hs using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (hy | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := mem_mapToExtensionField.1 hy
      exact ⟨0, by rw [pow_zero, mul_one]; exact isPolynomialWithCoeffsIn_algebraMap z A.zero_mem hb⟩
    · exact ⟨0, by rw [pow_zero, mul_one]; exact isPolynomialWithCoeffsIn_coord A z i⟩
    · refine ⟨1, ?_⟩
      rw [coord_inv_eq z hz i, pow_one, mul_assoc, inv_mul_cancel₀ (coordProd_ne_zero z hz), mul_one]
      exact isPolynomialWithCoeffsIn_prod_coord A z _
  | algebraMap c =>
    refine ⟨0, ?_⟩
    rw [pow_zero, mul_one, IsScalarTower.algebraMap_apply Λ K K']
    exact isPolynomialWithCoeffsIn_algebraMap z A.zero_mem (A.algebraMap_mem c)
  | add x y _ _ hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, ?_⟩
    have e : (x + y) * coordProd z ^ (N₁ + N₂) = x * coordProd z ^ N₁ * coordProd z ^ N₂ + y * coordProd z ^ N₂ * coordProd z ^ N₁ := by ring
    rw [e]
    exact isPolynomialWithCoeffsIn_add (isSubmoduleCarrier_self A).add (isPolynomialWithCoeffsIn_mul_coordProd_pow (isSubmoduleCarrier_self A) h₁ N₂)
      (isPolynomialWithCoeffsIn_mul_coordProd_pow (isSubmoduleCarrier_self A) h₂ N₁)
  | mul x y _ _ hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, ?_⟩
    have e : (x * y) * coordProd z ^ (N₁ + N₂) = (x * coordProd z ^ N₁) * (y * coordProd z ^ N₂) := by ring
    rw [e]
    exact isPolynomialWithCoeffsIn_mul (isSubmoduleCarrier_self A) h₁ h₂

theorem exists_isPolynomialWithCoeffsIn_of_mem_spanIn (A : Subalgebra Λ K) {I : Set K} (hI : IsSubmoduleCarrier A I) (z : Fin r → K')
    (hz : AlgebraicIndependent K z) {s : K'} (hs : s ∈ spanIn (laurentChart A z) (algebraMap K K' '' I)) :
    ∃ N : ℕ, IsPolynomialWithCoeffsIn I z (s * coordProd z ^ N) := by
  unfold spanIn at hs
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨0, by rw [pow_zero, mul_one]; exact isPolynomialWithCoeffsIn_algebraMap z hI.zero hx⟩
  | zero =>
    exact ⟨0, by rw [zero_mul]; exact ⟨0, fun m => by rw [MvPolynomial.coeff_zero_apply]; exact hI.zero, by rw [map_zero]⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, ?_⟩
    have e : (x + y) * coordProd z ^ (N₁ + N₂) = x * coordProd z ^ N₁ * coordProd z ^ N₂ + y * coordProd z ^ N₂ * coordProd z ^ N₁ := by ring
    rw [e]
    exact isPolynomialWithCoeffsIn_add hI.add (isPolynomialWithCoeffsIn_mul_coordProd_pow hI h₁ N₂) (isPolynomialWithCoeffsIn_mul_coordProd_pow hI h₂ N₁)
  | smul a x _ hx =>
    obtain ⟨N₂, h₂⟩ := hx
    obtain ⟨N₁, h₁⟩ := exists_isPolynomialWithCoeffsIn_mul_coordProd_pow A z hz a.2
    refine ⟨N₁ + N₂, ?_⟩
    have e : (a • x) * coordProd z ^ (N₁ + N₂) = ((a : K') * coordProd z ^ N₁) * (x * coordProd z ^ N₂) := by
      rw [Subalgebra.smul_def]; ring
    rw [e]
    exact isPolynomialWithCoeffsIn_mul hI h₁ h₂

theorem aeval_mem_spanIn {S : Subalgebra Λ K'} {T : Set K'} (z : Fin r → K') (hzS : ∀ i, z i ∈ S)
    (q : MvPolynomial (Fin r) K) (hq : ∀ m, algebraMap K K' (q.coeff m) ∈ T) : aeval z q ∈ spanIn S T := by
  rw [aeval_def, eval₂_eq']
  refine Submodule.sum_mem _ fun d _ => ?_
  have hp : (∏ i, z i ^ d i) ∈ S := prod_mem fun i _ => pow_mem (hzS i) _
  have e : algebraMap K K' (q.coeff d) * ∏ i, z i ^ d i = (⟨_, hp⟩ : S) • algebraMap K K' (q.coeff d) := by
    rw [Subalgebra.smul_def]; exact mul_comm _ _
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hq d))

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
