import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.PartialLiftChains
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.KerCotangentInjective
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Smooth.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

namespace FrobeniusLiftField

open Polynomial IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {B : Type*} [CommRing B] [CharP B p] (I : Ideal B)

theorem pow_eq_pow_of_sub_mem_of_sq_eq_bot (hI : I ^ 2 = ⊥) {x y : B} (h : x - y ∈ I) : x ^ p = y ^ p := by
  have h2 : (x - y) ^ 2 = 0 := by
    have := Ideal.pow_mem_pow h 2
    rw [hI] at this
    exact (Submodule.mem_bot _).mp this
  have hp2 : p = 2 + (p - 2) := by have := hp.out.two_le; omega
  have h3 : (x - y) ^ p = 0 := by rw [hp2, pow_add, h2, zero_mul]
  rw [sub_pow_char] at h3
  exact sub_eq_zero.mp h3

variable {K : Type*} [Field K] (g : K →+* B ⧸ I)

noncomputable def chosenLift (a : K) : B := (Ideal.Quotient.mk_surjective (g a)).choose

theorem mk_chosenLift (a : K) : Ideal.Quotient.mk I (chosenLift I g a) = g a :=
  (Ideal.Quotient.mk_surjective (g a)).choose_spec

theorem pow_eq_chosenLift_pow_of_mk_eq (hI : I ^ 2 = ⊥) {x : B} {a : K} (hx : Ideal.Quotient.mk I x = g a) :
    x ^ p = chosenLift I g a ^ p :=
  pow_eq_pow_of_sub_mem_of_sq_eq_bot I hI (Ideal.Quotient.eq.mp (hx.trans (mk_chosenLift I g a).symm))

noncomputable def frobeniusLift (hI : I ^ 2 = ⊥) : K →+* B where
  toFun a := chosenLift I g a ^ p
  map_one' := by rw [← pow_eq_chosenLift_pow_of_mk_eq (p := p) I g hI (x := 1) (by simp), one_pow]
  map_mul' a b := by
    rw [← pow_eq_chosenLift_pow_of_mk_eq (p := p) I g hI (x := chosenLift I g a * chosenLift I g b) (by simp [mk_chosenLift]), mul_pow]
  map_zero' := by rw [← pow_eq_chosenLift_pow_of_mk_eq (p := p) I g hI (x := 0) (by simp), zero_pow hp.out.ne_zero]
  map_add' a b := by
    rw [← pow_eq_chosenLift_pow_of_mk_eq (p := p) I g hI (x := chosenLift I g a + chosenLift I g b) (by simp [mk_chosenLift]), add_pow_char]

theorem frobeniusLift_apply (hI : I ^ 2 = ⊥) (a : K) : frobeniusLift (p := p) I g hI a = chosenLift I g a ^ p := rfl

theorem mk_frobeniusLift (hI : I ^ 2 = ⊥) (a : K) : Ideal.Quotient.mk I (frobeniusLift (p := p) I g hI a) = g (a ^ p) := by
  rw [frobeniusLift_apply, map_pow, mk_chosenLift, map_pow]

end

section
variable {K : Type*} [Field K] [CharP K p] {B : Type*} [CommRing B] [CharP B p] (I : Ideal B)

noncomputable def frobeniusEquivFieldRange : K ≃+* (frobenius K p).fieldRange := (frobenius K p).rangeRestrictFieldEquiv

theorem frobeniusEquivFieldRange_coe (a : K) : ((frobeniusEquivFieldRange (p := p) a : (frobenius K p).fieldRange) : K) = a ^ p := rfl

variable (hI : I ^ 2 = ⊥) (g : K →+* B ⧸ I)

noncomputable def frobeniusRangeLift : (frobenius K p).fieldRange →+* B := (frobeniusLift I g hI).comp (frobeniusEquivFieldRange (p := p)).symm.toRingHom

theorem mk_frobeniusRangeLift (y : (frobenius K p).fieldRange) : Ideal.Quotient.mk I (frobeniusRangeLift I hI g y) = g y := by
  have h1 : (y : K) = ((frobeniusEquivFieldRange (p := p)).symm y) ^ p := by rw [← frobeniusEquivFieldRange_coe, RingEquiv.apply_symm_apply]
  rw [h1]
  exact mk_frobeniusLift I g hI _

include hp hI in
theorem exists_lift_of_sq_eq_bot : ∃ f : K →+* B, (Ideal.Quotient.mk I).comp f = g := by
  let _ : Algebra (frobenius K p).fieldRange B := (frobeniusRangeLift I hI g).toAlgebra
  apply PartialLift.exists_ringHom_comp_mk_eq (F := (frobenius K p).fieldRange) I g
  · intro x
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp x.2
    have e2 : x = algebraMap _ (⊥ : IntermediateField _ K) y := Subtype.ext hy.symm
    show Ideal.Quotient.mk I ((Algebra.ofId _ B) (botEquiv _ K x)) = g x
    rw [e2, botEquiv_def]
    exact mk_frobeniusRangeLift I hI g y
  · intro σ hσ b hb
    let F := (frobenius K p).fieldRange
    let M := σ.carrier
    let _ : Algebra M B := σ.emb.toRingHom.toAlgebra
    have : IsScalarTower F M B := IsScalarTower.of_algebraMap_eq fun f ↦ (σ.emb.commutes f).symm
    have hbp : b ^ p ∈ M := by
      have : b ^ p = algebraMap F K (frobeniusEquivFieldRange b) := (frobeniusEquivFieldRange_coe b).symm
      rw [this]; exact M.algebraMap_mem _
    let c : M := ⟨b ^ p, hbp⟩
    have hirr : Irreducible (X ^ p - C c : M[X]) := X_pow_sub_C_irreducible_of_prime hp.out fun d hd ↦ hb (by
      have h1 : (d : K) ^ p = b ^ p := congrArg Subtype.val hd
      have h2 : (d : K) = b := frobenius_inj K p (by simpa [frobenius_def] using h1)
      exact h2 ▸ d.2)
    have hroot : aeval b (X ^ p - C c : M[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _
    have hmon : (X ^ p - C c : M[X]).Monic := monic_X_pow_sub_C c hp.out.ne_zero
    have hint : IsIntegral M b := ⟨_, hmon, by rwa [← aeval_def]⟩
    have hmin : X ^ p - C c = minpoly M b := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
    have hc : σ.emb c = frobeniusLift I g hI b := by
      have : c = algebraMap F M (frobeniusEquivFieldRange b) := Subtype.ext (frobeniusEquivFieldRange_coe b).symm
      rw [this, σ.emb.commutes]
      show frobeniusRangeLift I hI g (frobeniusEquivFieldRange b) = _
      simp [frobeniusRangeLift]
    have hx0 : (minpoly M b).eval₂ (Algebra.ofId M B : M →ₐ[M] B) (chosenLift I g b) = 0 := by
      rw [← hmin, eval₂_sub, eval₂_X_pow, eval₂_C]
      show chosenLift I g b ^ p - σ.emb c = 0
      rw [hc, frobeniusLift_apply, sub_self]
    let φM : M⟮b⟯ →ₐ[M] B := (AdjoinRoot.liftAlgHom (minpoly M b) (Algebra.ofId M B) (chosenLift I g b) hx0).comp
      (adjoinRootEquivAdjoin M hint).symm.toAlgHom
    have hgen : φM (AdjoinSimple.gen M b) = chosenLift I g b := by
      simp [φM, adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.liftAlgHom_root]
    refine ⟨⟨M⟮b⟯.restrictScalars F, φM.restrictScalars F⟩, ⟨fun z hz ↦ IntermediateField.algebraMap_mem M⟮b⟯ ⟨z, hz⟩,
      φM.commutes⟩, ?_, mem_adjoin_simple_self M b⟩
    let φ₂ : M⟮b⟯ →ₐ[M] B ⧸ I :=
      { (g.comp (M⟮b⟯).val.toRingHom) with
        commutes' := fun m ↦ by
          show g (m : K) = Ideal.Quotient.mk I (σ.emb m)
          exact (hσ m).symm }
    have hext : (Ideal.Quotient.mkₐ M I).comp φM = φ₂ := adjoin_algHom_ext M fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      show Ideal.Quotient.mk I (φM (AdjoinSimple.gen M x)) = g x
      rw [hgen]; exact mk_chosenLift I g x
    intro x
    exact congrArg (fun f ↦ f x) hext

end

end FrobeniusLiftField

universe u

theorem fieldFormallySmoothOverZMod (p : ℕ) [Fact p.Prime] : FieldFormallySmoothOverZMod.{u} p := by
  intro K _ _
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI g ↦ ?_
  rcases subsingleton_or_nontrivial B with hB | hB
  · let z0 : K →ₐ[ZMod p] B :=
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        commutes' := fun _ ↦ Subsingleton.elim _ _ }
    refine ⟨z0, AlgHom.ext fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g x)
    show Ideal.Quotient.mk I 0 = g x
    rw [← hy, Subsingleton.elim y 0]
  · have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
    obtain ⟨f, hf⟩ := FrobeniusLiftField.exists_lift_of_sq_eq_bot (p := p) I hI g.toRingHom
    refine ⟨{ f with commutes' := fun r ↦ ?_ }, AlgHom.ext fun x ↦ RingHom.congr_fun hf x⟩
    exact RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) B)) r

theorem kerCotangentToTensorInjective (p : ℕ) [Fact p.Prime] : KerCotangentToTensorInjective.{u} p := kerCotangentToTensorInjective_of_fieldFormallySmoothOverZMod p (fieldFormallySmoothOverZMod p)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
