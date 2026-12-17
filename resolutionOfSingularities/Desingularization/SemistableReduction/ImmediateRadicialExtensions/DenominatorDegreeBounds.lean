import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenominatorRepresentation
import Desingularization.CompleteValuedFields.InvertFirstVar

open MvPolynomial Module

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.IntegralDegreeBound

section
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {j : ℕ} (u : Fin j → κ)
    (hsp : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, basisMonomial u I * c I ^ p)
    (hind : ∀ c : (Fin j → Fin p) → κ, ∑ I, basisMonomial u I * c I ^ p = 0 → c = 0)
include hsp hind

theorem exists_denominator_repr_of_monic_eval₂_eq_zero {e : ℕ} {F L : Type u} [Field F] [Field L] [Algebra F L]
    (ψ : MvPolynomial (Fin e) κ →+* F) (hfrac : @IsFractionRing _ _ F _ ψ.toAlgebra)
    {f : ℕ} (b : Basis (Fin f) F L) :
    ∃ Δ : MvPolynomial (Fin e) κ, Δ ≠ 0 ∧ ∀ y : L,
      (∃ P : Polynomial (MvPolynomial (Fin e) κ), P.Monic ∧
        Polynomial.eval₂ ((algebraMap F L).comp ψ) y P = 0) →
      ∃ c : Fin f → MvPolynomial (Fin e) κ, ∀ a, ψ Δ * b.repr y a = ψ (c a) := by
  let _ : Algebra (MvPolynomial (Fin e) κ) F := ψ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin e) κ) L := ((algebraMap F L).comp ψ).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin e) κ) F L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨Δ, h0, h⟩ := exists_denominator_repr_of_isIntegral_of_pBasis (e := e) u hsp hind b
  exact ⟨Δ, h0, fun y ⟨P, hP, hy⟩ => h y ⟨P, hP, hy⟩⟩

theorem exists_denominator_repr_totalDegree_le {e : ℕ} {F L : Type u} [Field F] [Field L]
    [Algebra (MvPolynomial (Fin (e + 1)) κ) F] [IsFractionRing (MvPolynomial (Fin (e + 1)) κ) F]
    [Algebra F L] [Algebra (MvPolynomial (Fin (e + 1)) κ) L]
    [IsScalarTower (MvPolynomial (Fin (e + 1)) κ) F L] {f : ℕ} (b : Basis (Fin f) F L) :
    ∃ (Δ : MvPolynomial (Fin (e + 1)) κ) (C : ℕ), Δ ≠ 0 ∧ ∀ (m : ℕ) (x : L)
      (g : Polynomial (MvPolynomial (Fin (e + 1)) κ)), g.Monic → Polynomial.aeval x g = 0 →
      (∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) →
      ∃ c : Fin f → MvPolynomial (Fin (e + 1)) κ, (∀ a, (c a).totalDegree ≤ m + C) ∧
        ∀ a, algebraMap _ F Δ * b.repr x a = algebraMap _ F (c a) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (e + 1)) κ) F
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_denominator_repr_of_isIntegral_of_pBasis (e := e + 1) u hsp hind b
  obtain ⟨D1, hD10, hD1⟩ := exists_denominator_repr_of_monic_eval₂_eq_zero u hsp hind (Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F) (Desingularization.NonarchimedeanAnalysis.Homogenization.isFractionRing_invertFirstVarHom hinj) b
  set Dg := Δ.totalDegree
  set E := D1.totalDegree
  set δ := Desingularization.NonarchimedeanAnalysis.Homogenization.homogenize E D1
  have hδ0 : δ ≠ 0 := fun h => hD10 (Desingularization.NonarchimedeanAnalysis.Homogenization.eq_zero_of_homogenize_eq_zero E D1 le_rfl h)
  have hk1 := Desingularization.NonarchimedeanAnalysis.Homogenization.algebraMap_homogenize hinj E D1 le_rfl
  have hk2 := Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom_homogenize_mul_firstVar_pow hinj Dg Δ le_rfl
  have hx0 := Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar_ne_zero hinj (κ := κ) (F := F)
  refine ⟨Δ, Dg + E, hΔ0, fun m x g hg hx hdeg => ?_⟩
  obtain ⟨c, hc⟩ := hΔ x ⟨g, hg, hx⟩
  obtain ⟨c', hc'⟩ := hD1 _ (Desingularization.NonarchimedeanAnalysis.Homogenization.exists_monic_eval₂_inv_firstVar_pow_mul_eq_zero hinj m x g hg hx hdeg)
  refine ⟨c, fun a => ?_, hc⟩
  have hrep : b.repr (algebraMap F L (Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ m)⁻¹ * x) a = (Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ m)⁻¹ * b.repr x a := by
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h1 := hc' a
  rw [hrep] at h1
  have h2 : Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F D1 * b.repr x a = Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F (c' a) * Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ m := by
    rw [← h1]; field_simp
  have h3 : algebraMap _ F (c a * δ) = Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F (Desingularization.NonarchimedeanAnalysis.Homogenization.homogenize Dg Δ * c' a) * Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ (m + (Dg + E)) := by
    rw [map_mul, map_mul, ← hc a, hk1, ← hk2, pow_add, pow_add]
    linear_combination (Desingularization.NonarchimedeanAnalysis.Homogenization.invertFirstVarHom e κ F (Desingularization.NonarchimedeanAnalysis.Homogenization.homogenize Dg Δ) * Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ Dg * Desingularization.NonarchimedeanAnalysis.Homogenization.firstVar e κ F ^ E) * h2
  have h4 := Desingularization.NonarchimedeanAnalysis.Homogenization.totalDegree_le_of_algebraMap_eq_mul_firstVar_pow hinj _ _ _ h3
  by_cases hca : c a = 0
  · simp [hca]
  rw [totalDegree_mul_of_isDomain hca hδ0] at h4
  omega

end

theorem smul_eq_sum_smul_of_mul_repr_eq {R F L : Type u} [CommRing R] [Field F] [Field L] [Algebra R F] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] {f : ℕ} (b : Basis (Fin f) F L) (Δ : R) (x : L)
    (c : Fin f → R) (h : ∀ a, algebraMap R F Δ * b.repr x a = algebraMap R F (c a)) :
    Δ • x = ∑ i, c i • b i := by
  rw [← algebraMap_smul F Δ x]
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, h a, algebraMap_smul]

theorem totalDegree_eq_zero_of_fin_zero {κ : Type u} [CommRing κ] (P : MvPolynomial (Fin 0) κ) : P.totalDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [totalDegree]
  refine Finset.sup_le fun d _ => ?_
  rw [Subsingleton.elim d 0, Finsupp.sum_zero_index]

end Desingularization.SemistableReduction.AlgClosedValuedFields.IntegralDegreeBound
