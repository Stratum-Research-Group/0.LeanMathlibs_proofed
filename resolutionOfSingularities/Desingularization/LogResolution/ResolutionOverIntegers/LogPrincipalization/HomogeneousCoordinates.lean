import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveChart
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExistsClosedEmbeddingIntoAmbient
open MvPolynomial

variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] (N : ℕ)

abbrev AffinePolynomialRing := MvPolynomial (Fin N) Λ
abbrev PolynomialFractionField := FractionRing (AffinePolynomialRing Λ N)

noncomputable def homogeneousCoordinates : Fin (N + 1) → PolynomialFractionField Λ N := Fin.cons 1 (fun i => algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) (X i))

variable {Λ N}

@[simp] theorem homogeneousCoordinates_zero : homogeneousCoordinates Λ N 0 = 1 := rfl
@[simp] theorem homogeneousCoordinates_succ (i : Fin N) : homogeneousCoordinates Λ N i.succ = algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) (X i) := rfl

theorem algebraMap_affinePolynomialRing_injective : Function.Injective (algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N)) := IsFractionRing.injective _ _

theorem homogeneousCoordinates_ne_zero (a : Fin (N + 1)) : homogeneousCoordinates Λ N a ≠ 0 := by
  refine Fin.cases (by simp) (fun i => ?_) a
  rw [homogeneousCoordinates_succ]
  exact (map_ne_zero_iff _ algebraMap_affinePolynomialRing_injective).2 (X_ne_zero i)

instance instFaithfulSMulPolynomialFractionField : FaithfulSMul Λ (PolynomialFractionField Λ N) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq Λ (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N)]
  exact algebraMap_affinePolynomialRing_injective.comp (MvPolynomial.C_injective _ _)

noncomputable def chartZeroCoordinates : Fin N → PolynomialFractionField Λ N := fun i => homogeneousCoordinates Λ N i.succ / homogeneousCoordinates Λ N 0

theorem chartZeroCoordinates_eq (i : Fin N) : chartZeroCoordinates (Λ := Λ) (N := N) i = algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) (X i) := by
  simp [chartZeroCoordinates]

theorem algebraicIndependent_chartZeroCoordinates : AlgebraicIndependent Λ (chartZeroCoordinates (Λ := Λ) (N := N)) := by
  have h := (MvPolynomial.algebraicIndependent_X (Fin N) Λ).map'
    (f := IsScalarTower.toAlgHom Λ (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N)) algebraMap_affinePolynomialRing_injective
  convert h using 1
  funext i
  rw [chartZeroCoordinates_eq]
  rfl

theorem algebraMap_mem_adjoin_chartZeroCoordinates (p : AffinePolynomialRing Λ N) :
    algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) p ∈ Algebra.adjoin Λ (Set.range (chartZeroCoordinates (Λ := Λ) (N := N))) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, chartZeroCoordinates_eq i⟩)

theorem isAlgebraic_of_mul_eq (B : Subalgebra Λ (PolynomialFractionField Λ N)) {b c z : PolynomialFractionField Λ N} (hb : b ∈ B) (hc : c ∈ B) (hb0 : b ≠ 0)
    (h : b * z = c) : IsAlgebraic B z := by
  refine ⟨Polynomial.C (⟨b, hb⟩ : B) * Polynomial.X - Polynomial.C ⟨c, hc⟩, ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => Polynomial.coeff q 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.coeff_zero] at this
    simp at this
    exact hb0 (congrArg Subtype.val this)
  · simp [Polynomial.aeval_def, h]

theorem isAlgebraic_adjoin_chartZeroCoordinates : Algebra.IsAlgebraic (Algebra.adjoin Λ (Set.range (chartZeroCoordinates (Λ := Λ) (N := N)))) (PolynomialFractionField Λ N) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := AffinePolynomialRing Λ N) z
  have hq0 : algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) q ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_affinePolynomialRing_injective).2 (nonZeroDivisors.ne_zero hq)
  exact isAlgebraic_of_mul_eq _ (algebraMap_mem_adjoin_chartZeroCoordinates q) (algebraMap_mem_adjoin_chartZeroCoordinates p) hq0 (by field_simp)

theorem isTranscendenceBasis_chartZeroCoordinates : IsTranscendenceBasis Λ (chartZeroCoordinates (Λ := Λ) (N := N)) :=
  algebraicIndependent_chartZeroCoordinates.isTranscendenceBasis_iff_isAlgebraic.2 isAlgebraic_adjoin_chartZeroCoordinates

noncomputable def chartCoordinates (a : Fin (N + 1)) : Fin N → PolynomialFractionField Λ N :=
  fun j => homogeneousCoordinates Λ N (Equiv.swap (0 : Fin (N + 1)) a j.succ) / homogeneousCoordinates Λ N a

theorem div_mem_adjoin_chartCoordinates (a i : Fin (N + 1)) :
    homogeneousCoordinates Λ N i / homogeneousCoordinates Λ N a ∈ Algebra.adjoin Λ (Set.range (chartCoordinates (Λ := Λ) (N := N) a)) := by
  by_cases h : i = a
  · subst h
    rw [div_self (homogeneousCoordinates_ne_zero i)]
    exact Subalgebra.one_mem _
  · have h' : Equiv.swap (0 : Fin (N + 1)) a i ≠ 0 := by
      intro h0
      apply h
      have := congrArg (Equiv.swap (0 : Fin (N + 1)) a) h0
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    refine Algebra.subset_adjoin ⟨(Equiv.swap 0 a i).pred h', ?_⟩
    simp [chartCoordinates, Fin.succ_pred, Equiv.swap_apply_self]

theorem isAlgebraic_adjoin_chartCoordinates (a : Fin (N + 1)) :
    Algebra.IsAlgebraic (Algebra.adjoin Λ (Set.range (chartCoordinates (Λ := Λ) (N := N) a))) (PolynomialFractionField Λ N) := by
  refine ⟨fun z => ?_⟩
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range (chartZeroCoordinates (Λ := Λ) (N := N)))
    (fun x hx => ?_) (isAlgebraic_adjoin_chartZeroCoordinates.isAlgebraic z)
  obtain ⟨⟨i, rfl⟩, -⟩ := hx
  refine isAlgebraic_of_mul_eq _ (div_mem_adjoin_chartCoordinates a 0) (div_mem_adjoin_chartCoordinates a i.succ) (div_ne_zero (homogeneousCoordinates_ne_zero 0) (homogeneousCoordinates_ne_zero a)) ?_
  simp only [chartZeroCoordinates, homogeneousCoordinates_zero]
  field_simp [homogeneousCoordinates_ne_zero a]

theorem algebraicIndependent_chartCoordinates (a : Fin (N + 1)) : AlgebraicIndependent Λ (chartCoordinates (Λ := Λ) (N := N) a) := by
  have := isAlgebraic_adjoin_chartCoordinates (Λ := Λ) (N := N) a
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite Λ (chartCoordinates a) ?_).1
  rw [← (isTranscendenceBasis_chartZeroCoordinates (Λ := Λ) (N := N)).lift_cardinalMk_eq_trdeg]

theorem projectiveChart_homogeneousCoordinates_eq (a : Fin (N + 1)) :
    projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a = Algebra.adjoin Λ (Set.range (chartCoordinates (Λ := Λ) (N := N) a)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨i, rfl⟩
    exact div_mem_adjoin_chartCoordinates a i
  · rintro _ ⟨j, rfl⟩
    exact div_mem_projectiveChart _ a _

noncomputable def chartEquivMvPolynomial (a : Fin (N + 1)) : MvPolynomial (Fin N) Λ ≃ₐ[Λ] projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a :=
  (algebraicIndependent_chartCoordinates a).aevalEquiv.trans (Subalgebra.equivOfEq _ _ (projectiveChart_homogeneousCoordinates_eq a).symm)

theorem isFractionField_projectiveChart_of_isFractionField {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {M : ℕ}
    {s : Fin (M + 1) → K}
    (hs : ∀ a, s a ≠ 0) {b : Fin (M + 1)} (hb : IsFractionField (projectiveChart (k := k) s b)) (a : Fin (M + 1)) :
    IsFractionField (projectiveChart (k := k) s a) := by
  intro x
  obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hb x
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_projectiveChart s hs b a hp
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_projectiveChart s hs b a hq
  have ht : s b / s a ∈ projectiveChart (k := k) s a := div_mem_projectiveChart s a b
  have ht0 : s b / s a ≠ 0 := div_ne_zero (hs b) (hs a)
  refine ⟨(s b / s a) ^ m * ((s b / s a) ^ n * p), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hn,
    (s b / s a) ^ n * ((s b / s a) ^ m * q), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hm,
    mul_ne_zero (pow_ne_zero _ ht0) (mul_ne_zero (pow_ne_zero _ ht0) hq0), ?_⟩
  field_simp

theorem isFractionField_homogeneousCoordinates_zero : IsFractionField (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) 0) := by
  intro z
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := AffinePolynomialRing Λ N) z
  have hle : Algebra.adjoin Λ (Set.range (chartZeroCoordinates (Λ := Λ) (N := N))) ≤ projectiveChart (k := Λ) (homogeneousCoordinates Λ N) 0 :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact div_mem_projectiveChart _ 0 _)
  exact ⟨_, hle (algebraMap_mem_adjoin_chartZeroCoordinates p), _, hle (algebraMap_mem_adjoin_chartZeroCoordinates q),
    (map_ne_zero_iff _ algebraMap_affinePolynomialRing_injective).2 (nonZeroDivisors.ne_zero hq), rfl⟩

theorem isFractionField_homogeneousCoordinates (a : Fin (N + 1)) : IsFractionField (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) a) :=
  isFractionField_projectiveChart_of_isFractionField homogeneousCoordinates_ne_zero isFractionField_homogeneousCoordinates_zero a

end ExistsClosedEmbeddingIntoAmbient
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
