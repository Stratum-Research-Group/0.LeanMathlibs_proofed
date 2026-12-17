import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}

def adjoinImage (φ : K →ₐ[k] K') (θ : Fin j → K') (R : Subalgebra k K) : Subalgebra k K' :=
  Algebra.adjoin k ((φ '' (R : Set K)) ∪ Set.range θ)

noncomputable def eval (φ : K →ₐ[k] K') (θ : Fin j → K') (R : Subalgebra k K) : MvPolynomial (Fin j) R →+* K' :=
  MvPolynomial.eval₂Hom ((φ : K →+* K').comp R.val.toRingHom) θ

theorem eval_C (φ : K →ₐ[k] K') (θ : Fin j → K') (R : Subalgebra k K) (a : R) :
    eval φ θ R (MvPolynomial.C a) = φ (a : K) := by
  simp [eval]

theorem eval_X (φ : K →ₐ[k] K') (θ : Fin j → K') (R : Subalgebra k K) (i : Fin j) :
    eval φ θ R (MvPolynomial.X i) = θ i := by
  simp [eval]

theorem eval_mem_adjoinImage (φ : K →ₐ[k] K') (θ : Fin j → K') (R : Subalgebra k K) (q : MvPolynomial (Fin j) R) :
    eval φ θ R q ∈ adjoinImage φ θ R := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [eval_C]
    exact Algebra.subset_adjoin (Or.inl ⟨(a : K), a.2, rfl⟩)
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, eval_X]
    exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_eval_eq (φ : K →ₐ[k] K') (θ : Fin j → K') (R : Subalgebra k K) {x : K'} (hx : x ∈ adjoinImage φ θ R) :
    ∃ q, eval φ θ R q = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C ⟨a, ha⟩, eval_C φ θ R _⟩
    · exact ⟨MvPolynomial.X i, eval_X φ θ R i⟩
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap k R c), ?_⟩
    rw [eval_C, Subalgebra.coe_algebraMap, AlgHom.commutes]
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

theorem eval_injective {φ : K →ₐ[k] K'} {θ : Fin j → K'} (hL : IsRationalFunctionExtension φ θ) (R : Subalgebra k K) :
    Function.Injective (eval φ θ R) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h : (MvPolynomial.map R.val.toRingHom q).eval₂ (φ : K →+* K') θ = 0 := by
    rw [MvPolynomial.eval₂_map]
    exact hq
  have h2 := hL.2.1 _ h
  exact MvPolynomial.map_injective _ (fun a b h => Subtype.ext h) (by rw [h2, map_zero])

noncomputable def evalEquiv {φ : K →ₐ[k] K'} {θ : Fin j → K'} (hL : IsRationalFunctionExtension φ θ) (R : Subalgebra k K) :
    MvPolynomial (Fin j) R ≃+* adjoinImage φ θ R :=
  RingEquiv.ofBijective ((eval φ θ R).codRestrict (adjoinImage φ θ R) (eval_mem_adjoinImage φ θ R))
    ⟨fun a b h => eval_injective hL R (congrArg Subtype.val h),
     fun x => by obtain ⟨q, hq⟩ := exists_eval_eq φ θ R x.2; exact ⟨q, Subtype.ext hq⟩⟩

theorem evalEquiv_C {φ : K →ₐ[k] K'} {θ : Fin j → K'} (hL : IsRationalFunctionExtension φ θ) (R : Subalgebra k K) (a : R) :
    ((evalEquiv hL R (MvPolynomial.C a) : adjoinImage φ θ R) : K') = φ (a : K) := eval_C φ θ R a

theorem exists_prod_pow_mul_mem_adjoinImage {φ : K →ₐ[k] K'} {θ : Fin j → K'} {A R : Subalgebra k K} (hAR : A ≤ R) (hθ : ∀ i, θ i ≠ 0)
    {x : K'} (hx : x ∈ laurentExtension φ θ A) : ∃ N : ℕ, (∏ i, θ i) ^ N * x ∈ adjoinImage φ θ R := by
  have hd : (∏ i, θ i) ∈ adjoinImage φ θ R := prod_mem fun i _ => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl ⟨a, hAR ha, rfl⟩)⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
    · refine ⟨1, ?_⟩
      rw [pow_one, ← Finset.mul_prod_erase Finset.univ θ (Finset.mem_univ i), mul_comm (θ i), mul_assoc,
        mul_inv_cancel₀ (hθ i), mul_one]
      exact prod_mem fun l _ => Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  | algebraMap c => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have h1 : (∏ i, θ i) ^ (a + b) * (x + y) =
        (∏ i, θ i) ^ b * ((∏ i, θ i) ^ a * x) + (∏ i, θ i) ^ a * ((∏ i, θ i) ^ b * y) := by ring
    rw [h1]
    exact add_mem (mul_mem (pow_mem hd _) ha) (mul_mem (pow_mem hd _) hb)
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have h1 : (∏ i, θ i) ^ (a + b) * (x * y) = ((∏ i, θ i) ^ a * x) * ((∏ i, θ i) ^ b * y) := by ring
    rw [h1]
    exact mul_mem ha hb

theorem isUnitIn_mul {R : Subalgebra k K'} {a b : K'} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K'} {a : K'} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem isUnitIn_map_iff {φ : K →ₐ[k] K'} {R : Subalgebra k K} {R' : Subalgebra k K'} (hlo : IsLocalOver φ R' R) {r : K}
    (hr : r ∈ R) : IsUnitIn R' (φ r) ↔ IsUnitIn R r := by
  constructor
  · intro h
    by_contra hn
    exact (hlo.2 r ⟨hr, hn⟩).2 h
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hlo.1 _ h1, (map_ne_zero φ).2 h2, by rw [← map_inv₀]; exact hlo.1 _ h3⟩

theorem map_mem_spanIn_image {φ : K →ₐ[k] K'} {R : Subalgebra k K} {R' : Subalgebra k K'} (hlo1 : ∀ x ∈ R, φ x ∈ R')
    {S : Set K} {x : K} (hx : x ∈ spanIn R S) : φ x ∈ spanIn R' (φ '' S) := by
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  show φ x ∈ Submodule.span R' (φ '' S)
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have h := Submodule.smul_mem _ (⟨φ (r : K), hlo1 _ r.2⟩ : R') ha
    rwa [Subalgebra.smul_def, smul_eq_mul] at h
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryExtension
