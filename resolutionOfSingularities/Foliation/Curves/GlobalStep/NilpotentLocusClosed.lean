import Mathlib
import Foliation.Curves.GlobalStep.BadLocusStatements
import Foliation.Curves.GlobalStep.CotangentNilpotenceSubalgebra
import Foliation.Curves.GlobalStep.NilpotentLocusLocalization

namespace Foliation.Curves.GlobalStep

open Statement.ProjectiveCoordinates IsLocalRing

universe u

noncomputable section

def derivationJacobian {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ} (x : Fin n → A)
    (bx : Module.Basis (Fin n) A (Ω[A⁄k])) (δ : Derivation k A A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => bx.repr (KaehlerDifferential.D k A (δ (x i))) j

def nilpotentLocusIdeal {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ} (x : Fin n → A)
    (bx : Module.Basis (Fin n) A (Ω[A⁄k])) (δ : Derivation k A A) : Ideal A :=
  Ideal.span (Set.range (fun i => δ (x i)) ∪
    (fun m => (derivationJacobian x bx δ).charpoly.coeff m) '' Set.Iio n)

lemma nilpotentLocusIdeal_le_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ} (x : Fin n → A)
    (bx : Module.Basis (Fin n) A (Ω[A⁄k])) (δ : Derivation k A A) (P : Ideal A) [P.IsPrime] :
    nilpotentLocusIdeal x bx δ ≤ P ↔ (∀ i, δ (x i) ∈ P) ∧ IsNilpotent (derivationJacobianModPrime P x bx δ) := by
  rw [nilpotentLocusIdeal, Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff]
  apply and_congr Iff.rfl
  have hN : derivationJacobianModPrime P x bx δ = (derivationJacobian x bx δ).map (Ideal.Quotient.mk P) := by
    ext i j; rfl
  rw [hN, matrix_isNilpotent_iff_charpoly_eq_X_pow, matrix_charpoly_eq_X_pow_iff_coeff_eq_zero, Matrix.charpoly_map]
  simp only [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h m hm; exact h hm
  · intro h m hm; exact h m hm

theorem exists_ideal_zeroLocus_eq_nilpotentLocus : NonLogCanonicalLocusClosedNilpotentCriterion.{u} := by
  intro k K _ _ _ _ A hfg hfrac n x bx hbx θ δ hδ
  refine ⟨nilpotentLocusIdeal x bx δ, ?_, fun P hP => by haveI := hP; exact nilpotentLocusIdeal_le_iff x bx δ P⟩
  intro P hP O hO
  haveI := hP
  have hne : ∀ b : A, b ∉ P → (b : K) ≠ 0 := by
    intro b hb h
    have : b = 0 := Subtype.ext h
    exact hb (this ▸ P.zero_mem)
  have hAO : ∀ a : A, (a : K) ∈ O := by
    intro a
    rw [← SetLike.mem_coe, hO]
    exact ⟨a, 1, (Ideal.ne_top_iff_one P).mp hP.ne_top, by simp⟩
  let ι : A →ₐ[k] O := Subalgebra.inclusion (fun z hz => hAO ⟨z, hz⟩)
  letI : Algebra A O := ι.toRingHom.toAlgebra
  have hι : ∀ a : A, ((algebraMap A O a : O) : K) = (a : K) := fun a => rfl
  haveI : IsScalarTower k A O := IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext rfl)
  haveI hloc : IsLocalization.AtPrime O P := by
    rw [IsLocalization.AtPrime, isLocalization_iff_isLocalizationMap]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      rw [isUnit_iff_coe_ne_zero_and_inv_mem]
      refine ⟨by rw [hι]; exact hne b hb, ?_⟩
      rw [hι, ← SetLike.mem_coe, hO]
      exact ⟨1, b, hb, by simp⟩
    · intro z
      obtain ⟨a, b, hb, hz⟩ : (z : K) ∈ localizationSet k A P := by rw [← hO]; exact z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      change (z : K) * (b : K) = (a : K)
      rw [hz, div_mul_cancel₀ _ (hne b hb)]
    · intro a b h
      refine ⟨1, ?_⟩
      have e : (a : K) = (b : K) := by
        have := congrArg (fun w : O => (w : K)) h
        exact this
      rw [Subtype.coe_injective e]
  haveI : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O P
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
  haveI : Algebra.EssFiniteType A O := Algebra.EssFiniteType.of_isLocalization (S := O) P.primeCompl
  haveI : Algebra.EssFiniteType k O := Algebra.EssFiniteType.comp k A O
  haveI : (maximalIdeal O).IsMaximal := IsLocalRing.maximalIdeal.isMaximal O
  letI : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
  haveI : Algebra.FormallySmooth k (O ⧸ maximalIdeal O) :=
    Algebra.FormallySmooth.of_perfectField (K := k) (L := O ⧸ maximalIdeal O)
  have hθO : ∀ z ∈ O, θ z ∈ O := by
    intro z hz
    rw [← SetLike.mem_coe, hO] at hz ⊢
    obtain ⟨a, b, hb, rfl⟩ := hz
    refine ⟨b * δ a - a * δ b, b * b, fun h => (hP.mem_or_mem h).elim hb hb, ?_⟩
    have hb0 := hne b hb
    rw [Derivation.leibniz_div, ← hδ, ← hδ]
    push_cast
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  let T : O → O := derivationRestrict O θ hθO
  have hTδ : ∀ a : A, T (algebraMap A O a) = algebraMap A O (δ a) := fun a =>
    Subtype.ext (by rw [coe_derivationRestrict, hι, hι, hδ])
  rw [isLogCanonicalAt_iff_notInvariantOrNonnilpotentOnCotangent O θ T (fun z => rfl),
    notInvariantOrNonnilpotentOnCotangent_localization_iff P x bx hbx δ (derivationRestrict_isAdditiveLeibniz O θ hθO) hTδ, nilpotentLocusIdeal_le_iff]

end

end Foliation.Curves.GlobalStep
