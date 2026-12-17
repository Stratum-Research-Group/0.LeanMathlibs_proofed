import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.WittVector.Complete
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPowSupplement
section
open WittVector

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) : MvPolynomial (Fin n) ℤ →+* WittVector p O :=
  MvPolynomial.eval₂Hom (Int.castRingHom (WittVector p O))
    (fun i => WittVector.teichmuller p (τ (C.coord i)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.ringHom_ext_X {B : Type*} [CommRing B] {f g : MvPolynomial (Fin n) ℤ →+* B}
    (h : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext (fun r => by simp) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.constantCoeff_comp_teichmullerEval (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) :
    (constantCoeff : WittVector p O →+* O).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ) = τ.comp C.τ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.ringHom_ext_X
  intro i
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.comp_coordMap_eq_teichmullerEval (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (j : S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j) :
    j.comp C.τ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.ringHom_ext_X
  intro i
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord] using hj.2 i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_surjective (m : ℕ) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff (O := O) (p := p) m) := by
  intro x
  obtain ⟨a, rfl⟩ := constantCoeff_surjective p x
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.isNilpotent_ker_quotientConstantCoeff (m : ℕ) : IsNilpotent (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff (O := O) (p := p) m)) := by
  refine ⟨m + 1, ?_⟩
  have hle : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff (O := O) (p := p) m) ≤
      Ideal.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1)))
        (Ideal.span {((p : ℕ) : WittVector p O)}) := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_mk, ← RingHom.mem_ker, ker_constantCoeff] at hx
    exact Ideal.mem_map_of_mem _ hx
  apply le_bot_iff.mp
  calc RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff (O := O) (p := p) m) ^ (m + 1)
      ≤ (Ideal.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1)))
          (Ideal.span {((p : ℕ) : WittVector p O)})) ^ (m + 1) := Ideal.pow_right_mono hle _
    _ = Ideal.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1)))
          (Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1)) := (Ideal.map_pow _ _ _).symm
    _ = ⊥ := Ideal.map_quotient_self _
    _ ≤ ⊥ := le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.eq_of_forall_mk_pow_eq (x y : WittVector p O)
    (h : ∀ m, Ideal.Quotient.mk (Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1)) x =
      Ideal.Quotient.mk _ y) :
    x = y := by
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := Ideal.span {((p : ℕ) : WittVector p O)})
  intro k
  rcases k with _ | m
  · simp [SModEq.sub_mem]
  · rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
    exact h m

section
variable (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.lift_mod_pow_unique (m : ℕ)
    (φ1 φ2 : S →+* WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1))
    (h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m).comp φ1 = τ) (h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m).comp φ2 = τ)
    (c1 : φ1.comp C.τ = (Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ))
    (c2 : φ2.comp C.τ = (Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ)) : φ1 = φ2 := by
  let : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let : Algebra (MvPolynomial (Fin n) ℤ) (WittVector p O) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  let a1 : S →ₐ[MvPolynomial (Fin n) ℤ]
      WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1) :=
    { φ1 with commutes' := fun r => RingHom.congr_fun c1 r }
  let a2 : S →ₐ[MvPolynomial (Fin n) ℤ]
      WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1) :=
    { φ2 with commutes' := fun r => RingHom.congr_fun c2 r }
  have := Algebra.FormallyUnramified.ext' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.isNilpotent_ker_quotientConstantCoeff m) a1 a2 (fun x => by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m (φ1 x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m (φ2 x)
    rw [← RingHom.comp_apply, h1, ← RingHom.comp_apply, h2])
  exact congrArg AlgHom.toRingHom this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.exists_lift_mod_pow (m : ℕ) : ∃ φ : S →+* WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1),
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m).comp φ = τ ∧ φ.comp C.τ = (Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ) := by
  let : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let : Algebra (MvPolynomial (Fin n) ℤ) (WittVector p O) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ).toAlgebra
  let : Algebra (MvPolynomial (Fin n) ℤ) O := (τ.comp C.τ).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have hcomm : ∀ r, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ r)) = τ (C.τ r) := fun r => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_mk, ← RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.constantCoeff_comp_teichmullerEval]; rfl
  let gA : WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1)
      →ₐ[MvPolynomial (Fin n) ℤ] O :=
    { _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m with commutes' := fun r => hcomm r }
  let τA : S →ₐ[MvPolynomial (Fin n) ℤ] O := { τ with commutes' := fun r => rfl }
  let L := Algebra.FormallySmooth.liftOfSurjective τA gA (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_surjective m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.isNilpotent_ker_quotientConstantCoeff m)
  refine ⟨L.toRingHom, ?_, ?_⟩
  · ext s
    exact Algebra.FormallySmooth.liftOfSurjective_apply τA gA (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_surjective m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.isNilpotent_ker_quotientConstantCoeff m) s
  · exact RingHom.ext fun r => L.commutes r

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow (m : ℕ) :
    S →+* WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1) :=
  Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.exists_lift_mod_pow C τ m)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow_spec (m : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow C τ m) = τ ∧
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow C τ m).comp C.τ = (Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ) :=
  Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.exists_lift_mod_pow C τ m)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_comp_factorPow (m : ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff (O := O) (p := p) m).comp
      (Ideal.Quotient.factorPow (Ideal.span {((p : ℕ) : WittVector p O)})
        (Nat.le_succ (m + 1))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff (m + 1) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.factorPow_comp_liftModPow (m : ℕ) :
    (Ideal.Quotient.factorPow (Ideal.span {((p : ℕ) : WittVector p O)})
      (Nat.le_succ (m + 1))).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow C τ (m + 1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow C τ m := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.lift_mod_pow_unique C τ m _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow_spec C τ m).1 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow_spec C τ m).2
  · rw [← RingHom.comp_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_comp_factorPow, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow_spec C τ (m + 1)).1]
  · rw [RingHom.comp_assoc, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow_spec C τ (m + 1)).2, ← RingHom.comp_assoc]
    rfl

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPowSupplement
