import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DegreeBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DegreeExtraction
open MvPolynomial Module

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IntegralDegreeBound

section
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {j : ℕ} (u : Fin j → κ)
    (hsp : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, monomial u I * c I ^ p)
    (hind : ∀ c : (Fin j → Fin p) → κ, ∑ I, monomial u I * c I ^ p = 0 → c = 0)
include hsp hind

theorem degree_bound_of_homogeneous {e : ℕ} {F L : Type u} [Field F] [Field L] [Algebra F L]
    (ψ : MvPolynomial (Fin e) κ →+* F) (hfrac : @IsFractionRing _ _ F _ ψ.toAlgebra)
    {f : ℕ} (b : Basis (Fin f) F L) :
    ∃ Δ : MvPolynomial (Fin e) κ, Δ ≠ 0 ∧ ∀ y : L,
      (∃ P : Polynomial (MvPolynomial (Fin e) κ), P.Monic ∧
        Polynomial.eval₂ ((algebraMap F L).comp ψ) y P = 0) →
      ∃ c : Fin f → MvPolynomial (Fin e) κ, ∀ a, ψ Δ * b.repr y a = ψ (c a) := by
  let _ : Algebra (MvPolynomial (Fin e) κ) F := ψ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin e) κ) L := ((algebraMap F L).comp ψ).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin e) κ) F L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨Δ, h0, h⟩ := degree_bound (e := e) u hsp hind b
  exact ⟨Δ, h0, fun y ⟨P, hP, hy⟩ => h y ⟨P, hP, hy⟩⟩

theorem degree_bound_succ {e : ℕ} {F L : Type u} [Field F] [Field L]
    [Algebra (MvPolynomial (Fin (e + 1)) κ) F] [IsFractionRing (MvPolynomial (Fin (e + 1)) κ) F]
    [Algebra F L] [Algebra (MvPolynomial (Fin (e + 1)) κ) L]
    [IsScalarTower (MvPolynomial (Fin (e + 1)) κ) F L] {f : ℕ} (b : Basis (Fin f) F L) :
    ∃ (Δ : MvPolynomial (Fin (e + 1)) κ) (C : ℕ), Δ ≠ 0 ∧ ∀ (m : ℕ) (x : L)
      (g : Polynomial (MvPolynomial (Fin (e + 1)) κ)), g.Monic → Polynomial.aeval x g = 0 →
      (∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) →
      ∃ c : Fin f → MvPolynomial (Fin (e + 1)) κ, (∀ a, (c a).totalDegree ≤ m + C) ∧
        ∀ a, algebraMap _ F Δ * b.repr x a = algebraMap _ F (c a) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (e + 1)) κ) F
  obtain ⟨Δ, hΔ0, hΔ⟩ := degree_bound (e := e + 1) u hsp hind b
  obtain ⟨D1, hD10, hD1⟩ := degree_bound_of_homogeneous u hsp hind (psi e κ F) (psi_fraction hinj) b
  set Dg := Δ.totalDegree
  set E := D1.totalDegree
  set δ := quotientHeight E D1
  have hδ0 : δ ≠ 0 := fun h => hD10 (eq_zero_of_Q E D1 le_rfl h)
  have hk1 := integral_relation_exists hinj E D1 le_rfl
  have hk2 := integral_relation_degree_le hinj Dg Δ le_rfl
  have hx0 := X_zero_ne_zero hinj (κ := κ) (F := F)
  refine ⟨Δ, Dg + E, hΔ0, fun m x g hg hx hdeg => ?_⟩
  obtain ⟨c, hc⟩ := hΔ x ⟨g, hg, hx⟩
  obtain ⟨c', hc'⟩ := hD1 _ (isIntegral_scaled hinj m x g hg hx hdeg)
  refine ⟨c, fun a => ?_, hc⟩
  have hrep : b.repr (algebraMap F L (baseCoordinate e κ F ^ m)⁻¹ * x) a = (baseCoordinate e κ F ^ m)⁻¹ * b.repr x a := by
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h1 := hc' a
  rw [hrep] at h1
  have h2 : psi e κ F D1 * b.repr x a = psi e κ F (c' a) * baseCoordinate e κ F ^ m := by
    rw [← h1]; field_simp
  have h3 : algebraMap _ F (c a * δ) = psi e κ F (quotientHeight Dg Δ * c' a) * baseCoordinate e κ F ^ (m + (Dg + E)) := by
    rw [map_mul, map_mul, ← hc a, hk1, ← hk2, pow_add, pow_add]
    linear_combination (psi e κ F (quotientHeight Dg Δ) * baseCoordinate e κ F ^ Dg * baseCoordinate e κ F ^ E) * h2
  have h4 := exists_degree_extraction hinj _ _ _ h3
  by_cases hca : c a = 0
  · simp [hca]
  rw [totalDegree_mul_of_isDomain hca hδ0] at h4
  omega

end

theorem sum_coords {R F L : Type u} [CommRing R] [Field F] [Field L] [Algebra R F] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] {f : ℕ} (b : Basis (Fin f) F L) (Δ : R) (x : L)
    (c : Fin f → R) (h : ∀ a, algebraMap R F Δ * b.repr x a = algebraMap R F (c a)) :
    Δ • x = ∑ i, c i • b i := by
  rw [← algebraMap_smul F Δ x]
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, h a, algebraMap_smul]

theorem totalDegree_fin_zero {κ : Type u} [CommRing κ] (P : MvPolynomial (Fin 0) κ) : P.totalDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [totalDegree]
  refine Finset.sup_le fun d _ => ?_
  rw [Subsingleton.elim d 0, Finsupp.sum_zero_index]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IntegralDegreeBound
