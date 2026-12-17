import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

universe u v

namespace Foliation.Curves.LocalToGlobal

open MvPolynomial

variable (F : Type u) [Field F]

theorem isMaximal_ker_constantCoeff (ι : Type v) :
    (RingHom.ker (constantCoeff : MvPolynomial ι F →+* F)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a, constantCoeff_C _ _⟩)

theorem ker_constantCoeff_eq_span_X (ι : Type v) :
    RingHom.ker (constantCoeff : MvPolynomial ι F →+* F) = Ideal.span (Set.range (X : ι → MvPolynomial ι F)) := by
  ext p
  rw [RingHom.mem_ker, ← Set.image_univ, mem_ideal_span_X_image]
  constructor
  · intro h m hm
    by_contra hne
    push Not at hne
    have hm0 : m = 0 := Finsupp.ext fun i => hne i (Set.mem_univ _)
    rw [hm0, mem_support_iff, ← constantCoeff_eq] at hm
    exact hm h
  · intro h
    rw [constantCoeff_eq]
    by_contra hne
    obtain ⟨i, -, hi⟩ := h 0 (mem_support_iff.2 hne)
    exact hi rfl

instance instIsPrimeKerConstantCoeff (ι : Type v) : (RingHom.ker (constantCoeff : MvPolynomial ι F →+* F)).IsPrime :=
  (isMaximal_ker_constantCoeff F ι).isPrime

theorem height_ker_constantCoeff' (ι : Type v) [Finite ι] :
    (RingHom.ker (constantCoeff : MvPolynomial ι F →+* F)).height = Nat.card ι := by
  induction ι using Finite.induction_empty_option with
  | @of_equiv α β e H =>
    have h1 : (RingHom.ker (constantCoeff : MvPolynomial β F →+* F)).comap
        ((renameEquiv F e).toRingEquiv : MvPolynomial α F ≃+* MvPolynomial β F) =
        RingHom.ker (constantCoeff : MvPolynomial α F →+* F) := by
      ext p
      simp [RingHom.mem_ker, constantCoeff_rename]
    rw [← Nat.card_congr e, ← H, ← h1, RingEquiv.height_comap]
  | h_empty =>
    have : RingHom.ker (constantCoeff : MvPolynomial PEmpty F →+* F) = ⊥ := by
      ext p
      simp only [RingHom.mem_ker, Ideal.mem_bot]
      constructor
      · intro h
        have h' : coeff 0 p = 0 := by simpa [constantCoeff_eq] using h
        rw [eq_C_of_isEmpty p, h', C_0]
      · rintro rfl; simp
    rw [this, Ideal.height_bot]
    simp
  | @h_option α _ IH =>
    let e := (optionEquivLeft F α).toRingEquiv
    let ψ : Polynomial (MvPolynomial α F) →+* F :=
      (constantCoeff : MvPolynomial α F →+* F).comp Polynomial.constantCoeff
    have hψ : (constantCoeff : MvPolynomial (Option α) F →+* F) = ψ.comp e.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [ψ, e, optionEquivLeft_C]
      · rintro (_ | i)
        · simp [ψ, e, optionEquivLeft_X_none]
        · simp [ψ, e, optionEquivLeft_X_some]
    have hker : RingHom.ker (constantCoeff : MvPolynomial (Option α) F →+* F) = (RingHom.ker ψ).comap e := by
      rw [hψ]; rfl
    have : (RingHom.ker ψ).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨Polynomial.C (C a), by simp [ψ]⟩)
    have : (RingHom.ker ψ).LiesOver (RingHom.ker (constantCoeff : MvPolynomial α F →+* F)) := by
      refine ⟨?_⟩
      ext q
      simp [Ideal.under, RingHom.mem_ker, ψ]
    rw [hker, RingEquiv.height_comap, Polynomial.height_eq_height_add_one (RingHom.ker (constantCoeff : MvPolynomial α F →+* F)) (RingHom.ker ψ), IH,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
    push_cast
    rfl

theorem ringKrullDim_localization_ker_constantCoeff (ι : Type v) [Finite ι] (A : Type*) [CommRing A] [Algebra (MvPolynomial ι F) A]
    [IsLocalization.AtPrime A (RingHom.ker (constantCoeff : MvPolynomial ι F →+* F))] :
    ringKrullDim A = (Nat.card ι : WithBot ℕ∞) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker (constantCoeff : MvPolynomial ι F →+* F)) A,
    height_ker_constantCoeff']
  rfl

end Foliation.Curves.LocalToGlobal
