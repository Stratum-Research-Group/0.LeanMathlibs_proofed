import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.CoactionOnQuotientAway
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction
open MvPolynomial AddMonoidAlgebra

universe u
variable {Λ : Type u} [CommRing Λ] {ι : Type} {M : Type} [AddCommGroup M] (w : ι → M) {c : ℕ}
  (f : Fin c → MvPolynomial ι Λ) (d : MvPolynomial ι Λ)

variable (M) in
noncomputable def diagonalMonoidHom : Multiplicative M →* AddMonoidAlgebra (AddMonoidAlgebra (QuotientAway f d) M) M where
  toFun m := single m.toAdd (single m.toAdd 1)
  map_one' := by simp; rfl
  map_mul' a b := by simp [single_mul_single]

variable (M) in
noncomputable def comultiplication : AddMonoidAlgebra (QuotientAway f d) M →ₐ[QuotientAway f d] AddMonoidAlgebra (AddMonoidAlgebra (QuotientAway f d) M) M :=
  AddMonoidAlgebra.lift _ _ M (diagonalMonoidHom M f d)

theorem comultiplication_single (m : M) (a : QuotientAway f d) : comultiplication M f d (single m a) = single m (single m a) := by
  rw [comultiplication, lift_single]; simp [diagonalMonoidHom]

theorem coeff_comultiplication [DecidableEq M] (y : AddMonoidAlgebra (QuotientAway f d) M) (m : M) :
    (comultiplication M f d y).coeff m = single m (y.coeff m) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, single_add]
  | single n a =>
    rw [comultiplication_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

theorem coaction_coeff_coaction (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) (e_d : M)
    (hd : IsWeightedHomogeneous w d e_d) (x : QuotientAway f d) (m : M) :
    coaction w f d hf e_d hd ((coaction w f d hf e_d hd x).coeff m) = single m ((coaction w f d hf e_d hd x).coeff m) := by
  classical
  have key : (mapRingHom M (coaction w f d hf e_d hd)).comp (coaction w f d hf e_d hd) =
      (comultiplication M f d).toRingHom.comp (coaction w f d hf e_d hd) := by
    apply quotientAway_ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, coaction_toQuotientAway, polynomialCoaction_C, mapRingHom_single, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, comultiplication_single]
    · intro i
      simp only [RingHom.comp_apply, coaction_toQuotientAway, polynomialCoaction_X, mapRingHom_single, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, comultiplication_single]
  have h2 := congrArg (fun z => z.coeff m) (RingHom.congr_fun key x)
  simp only [RingHom.comp_apply, coeff_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  rw [h2, coeff_comultiplication]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction
