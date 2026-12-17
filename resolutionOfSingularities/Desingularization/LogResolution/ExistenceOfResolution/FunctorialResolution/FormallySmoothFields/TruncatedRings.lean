import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRings
open IsLocalRing MvPolynomial

universe u

section

section

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R] [Algebra (ZMod p) R]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing (k : ℕ) : Type u := R ⧸ maximalIdeal R ^ (k + 1)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient : Type u := R ⧸ maximalIdeal R

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.maximalIdeal_pow_succ_le (k : ℕ) : maximalIdeal R ^ (k + 1) ≤ maximalIdeal R :=
  Ideal.pow_le_self (Nat.succ_ne_zero k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.maximalIdeal_pow_le_succ (k : ℕ) : maximalIdeal R ^ (k + 1 + 1) ≤ maximalIdeal R ^ (k + 1) :=
  Ideal.pow_le_pow_right (by omega)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue (k : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k →ₐ[ZMod p] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R := Ideal.Quotient.factorₐ (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.maximalIdeal_pow_succ_le R k)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep (k : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R (k + 1) →ₐ[ZMod p] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k := Ideal.Quotient.factorₐ (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.maximalIdeal_pow_le_succ R k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_mk (k : ℕ) (r : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R k (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_mk (k : ℕ) (r : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep p R k (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_truncationStep (k : ℕ) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R (k + 1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep p R k y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R (k + 1) y := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_surjective (k : ℕ) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R k) :=
  Ideal.Quotient.factor_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.maximalIdeal_pow_succ_le R k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_surjective (k : ℕ) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep p R k) :=
  Ideal.Quotient.factor_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.maximalIdeal_pow_le_succ R k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.isNilpotent_of_mem_maximalIdeal_image {k : ℕ} (J : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k))
    (hJ : ∀ x ∈ J, ∃ r ∈ maximalIdeal R, Ideal.Quotient.mk _ r = x) : IsNilpotent J := by
  refine ⟨k + 1, ?_⟩
  have h1 : J ≤ (maximalIdeal R).map (Ideal.Quotient.mk (maximalIdeal R ^ (k + 1))) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := hJ x hx
    exact Ideal.mem_map_of_mem _ hr
  have h2 : ((maximalIdeal R).map (Ideal.Quotient.mk (maximalIdeal R ^ (k + 1)))) ^ (k + 1) = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  have h3 := Ideal.pow_right_mono h1 (k + 1)
  rw [h2, le_bot_iff] at h3
  rw [h3]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_ker_nilpotent (k : ℕ) : IsNilpotent (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R k : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.isNilpotent_of_mem_maximalIdeal_image
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨r, ?_, rfl⟩
  rw [RingHom.mem_ker] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_ker_nilpotent (k : ℕ) : IsNilpotent (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep p R k : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R (k + 1) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k)) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.isNilpotent_of_mem_maximalIdeal_image
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨r, ?_, rfl⟩
  rw [RingHom.mem_ker] at hx
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.maximalIdeal_pow_succ_le R k (Ideal.Quotient.eq_zero_iff_mem.mp hx)

variable [Algebra.FormallySmooth (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection : (k : ℕ) → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R →ₐ[ZMod p] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k)
  | 0 => Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_surjective p R 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_ker_nilpotent p R 0)
  | k + 1 => Algebra.FormallySmooth.liftOfSurjective (coefficientSection k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep p R k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_surjective p R k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_ker_nilpotent p R k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_coefficientSection (k : ℕ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep p R k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection p R (k + 1) c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection p R k c :=
  Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_coefficientSection (k : ℕ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection p R k c) = c := by
  induction k with
  | zero => exact Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ c
  | succ k ih => rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_truncationStep, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_coefficientSection, ih]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift (k : ℕ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) : R := (Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection p R k c)).choose

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.mk_coefficientLift (k : ℕ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) : Ideal.Quotient.mk (maximalIdeal R ^ (k + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection p R k c :=
  (Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection p R k c)).choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.residue_coefficientLift (k : ℕ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) : Ideal.Quotient.mk (maximalIdeal R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k c) = c := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_mk p R k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.mk_coefficientLift, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_coefficientSection]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.sub_coefficientLift_mem (k : ℕ) (r : R) : r - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k (Ideal.Quotient.mk _ r) ∈ maximalIdeal R := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.residue_coefficientLift, sub_self]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRings
