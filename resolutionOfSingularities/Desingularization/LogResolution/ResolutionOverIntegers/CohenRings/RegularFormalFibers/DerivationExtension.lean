import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PartialDerivativesOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PowerSeriesAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogDerivations
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.DerivationExtension

open IsLocalRing TrivSqZeroExt Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {R : Type u} [CommRing R]

def derOfRingHomTrivSqZeroExt (f : R →+* TrivSqZeroExt R R) (hf : ∀ r, (f r).fst = r) : IntDerivation R :=
  ⟨{ toFun := fun r => (f r).snd, map_zero' := by simp, map_add' := by simp }, fun a b => by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, snd_mul, hf, smul_eq_mul, op_smul_eq_mul]
    ring⟩

theorem derOfRingHomTrivSqZeroExt_apply (f : R →+* TrivSqZeroExt R R) (hf : ∀ r, (f r).fst = r) (r : R) :
    (derOfRingHomTrivSqZeroExt f hf).1 r = (f r).snd := rfl

theorem exists_intDerivation_localization_extends (M : Submonoid R) (L : Type u) [CommRing L] [Algebra R L] [IsLocalization M L] (d : IntDerivation R) :
    ∃ d' : IntDerivation L, ∀ r, d'.1 (algebraMap R L r) = algebraMap R L (d.1 r) := by
  have hu : ∀ m : M, IsUnit (trivSqZeroExtHomOfDer (algebraMap R L) d m) := fun m => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simpa [trivSqZeroExtHomOfDer] using IsLocalization.map_units L m
  let g : L →+* TrivSqZeroExt L L := IsLocalization.lift hu
  have hg : ∀ r, g (algebraMap R L r) = trivSqZeroExtHomOfDer (algebraMap R L) d r := fun r => IsLocalization.lift_eq hu r
  have hc : ((fstHom L L L : TrivSqZeroExt L L →+* L)).comp g = RingHom.id L :=
    IsLocalization.ringHom_ext M (by ext r; simp [hg, trivSqZeroExtHomOfDer])
  have hfst : ∀ x, (g x).fst = x := fun x => by
    simpa using congrArg (fun φ : L →+* L => φ x) hc
  exact ⟨derOfRingHomTrivSqZeroExt g hfst, fun r => by
    rw [derOfRingHomTrivSqZeroExt_apply, hg]
    show (TrivSqZeroExt.inl (algebraMap R L r) + TrivSqZeroExt.inr (algebraMap R L (d.1 r)) : TrivSqZeroExt L L).snd = _
    rw [snd_add, snd_inl, snd_inr, zero_add]⟩

end

section
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem factorPow_evalAlgHom {m n : ℕ} (hle : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  have h1 : I ^ n • (⊤ : Submodule A A) ≤ I ^ n := by simp
  have h2 : I ^ m • (⊤ : Submodule A A) ≤ I ^ m := by simp
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x h1, ← AdicCompletion.factor_eval_eq_evalₐ I x h2]
  have hx := x.prop hle
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A n x)
  have hb' : x.val n = Submodule.Quotient.mk b := hb.symm
  have hm : x.val m = Submodule.Quotient.mk b := by rw [← hx, hb']; rfl
  change Ideal.Quotient.factorPow I hle (Ideal.Quotient.factor h1 (x.val n)) = Ideal.Quotient.factor h2 (x.val m)
  rw [hb', hm]
  rfl

theorem evalAlgHom_eq_zero_of_mem_map_pow (n : ℕ) {y : AdicCompletion I A} (hy : y ∈ (I.map (algebraMap A _)) ^ n) :
    AdicCompletion.evalₐ I n y = 0 := by
  rw [← Ideal.map_pow] at hy
  have := Ideal.mem_map_of_mem (AdicCompletion.evalₐ I n : AdicCompletion I A →+* A ⧸ I ^ n) hy
  rw [Ideal.map_map] at this
  have he : ((AdicCompletion.evalₐ I n : AdicCompletion I A →+* A ⧸ I ^ n)).comp (algebraMap A _) =
      Ideal.Quotient.mk (I ^ n) := by ext a; simp
  rw [he, Ideal.map_quotient_self] at this
  simpa using this

end

section
variable {R S : Type u} [CommRing R] [CommRing S]

theorem trivSqZeroExtHomOfDer_fst (f : R →+* S) (d : IntDerivation R) (r : R) : (trivSqZeroExtHomOfDer f d r).fst = f r := by
  show (TrivSqZeroExt.inl (f r) + TrivSqZeroExt.inr (f (d.1 r)) : TrivSqZeroExt S S).fst = _
  rw [fst_add, fst_inl, fst_inr, add_zero]

theorem trivSqZeroExtHomOfDer_snd (f : R →+* S) (d : IntDerivation R) (r : R) : (trivSqZeroExtHomOfDer f d r).snd = f (d.1 r) := by
  show (TrivSqZeroExt.inl (f r) + TrivSqZeroExt.inr (f (d.1 r)) : TrivSqZeroExt S S).snd = _
  rw [snd_add, snd_inl, snd_inr, zero_add]

theorem mem_extendedIdealSupEpsilon_pow_succ (cc : Ideal S) (k : ℕ) {x : TrivSqZeroExt S S} (h1 : x.fst ∈ cc ^ (k + 1))
    (h2 : x.snd ∈ cc ^ k) : x ∈ DerivationOfLift.extendedIdealSupEpsilon cc ^ (k + 1) := by
  rw [← inl_fst_add_inr_snd_eq x]
  refine Ideal.add_mem _ (DerivationOfLift.mem_extendedIdealSupEpsilon_pow_of_mem_pow cc (k + 1) (by simpa using h1) (by simp)) ?_
  have h3 : (inr x.snd : TrivSqZeroExt S S) = inr 1 * inl x.snd := by ext <;> simp
  rw [h3, pow_succ']
  exact Ideal.mul_mem_mul (DerivationOfLift.mem_extendedIdealSupEpsilon.2 (by simp)) (DerivationOfLift.mem_extendedIdealSupEpsilon_pow_of_mem_pow cc k (by simpa using h2) (by simp))

end

section
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem exists_intDerivation_localCompletion_extends (d : IntDerivation A) : ∃ d' : IntDerivation (CohenStructureAndGRings.LocalCompletion A),
    ∀ a, d'.1 (algebraMap A (CohenStructureAndGRings.LocalCompletion A) a) = algebraMap A (CohenStructureAndGRings.LocalCompletion A) (d.1 a) := by
  have hcomp : IsAdicComplete (DerivationOfLift.extendedIdealSupEpsilon (maximalIdeal (CohenStructureAndGRings.LocalCompletion A))) (TrivSqZeroExt (CohenStructureAndGRings.LocalCompletion A) (CohenStructureAndGRings.LocalCompletion A)) :=
    DerivationOfLift.isAdicComplete_extendedIdealSupEpsilon _ inferInstance
  have hcc : maximalIdeal (CohenStructureAndGRings.LocalCompletion A) = (maximalIdeal A).map (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) :=
    AdicCompletion.maximalIdeal_eq_map
  let ψ : A →+* TrivSqZeroExt (CohenStructureAndGRings.LocalCompletion A) (CohenStructureAndGRings.LocalCompletion A) := trivSqZeroExtHomOfDer (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) d
  have hψ : ∀ n, maximalIdeal A ^ n ≤ (DerivationOfLift.extendedIdealSupEpsilon (maximalIdeal (CohenStructureAndGRings.LocalCompletion A)) ^ n).comap ψ := by
    intro n x hx
    cases n with
    | zero => simp
    | succ k =>
      apply mem_extendedIdealSupEpsilon_pow_succ
      · rw [trivSqZeroExtHomOfDer_fst, hcc, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx
      · rw [trivSqZeroExtHomOfDer_snd, hcc, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation.apply_mem_pow_of_mem_pow_succ d _ k hx)
  let f : ∀ n, CohenStructureAndGRings.LocalCompletion A →+* TrivSqZeroExt (CohenStructureAndGRings.LocalCompletion A) (CohenStructureAndGRings.LocalCompletion A) ⧸ DerivationOfLift.extendedIdealSupEpsilon (maximalIdeal (CohenStructureAndGRings.LocalCompletion A)) ^ n :=
    fun n => (Ideal.quotientMap _ ψ (hψ n)).comp
      (AdicCompletion.evalₐ (maximalIdeal A) n : CohenStructureAndGRings.LocalCompletion A →+* A ⧸ maximalIdeal A ^ n)
  have hf_mk : ∀ n x a, AdicCompletion.evalₐ (maximalIdeal A) n x = Ideal.Quotient.mk _ a →
      f n x = Ideal.Quotient.mk _ (ψ a) := by
    intro n x a h
    simp only [f, RingHom.comp_apply]
    rw [show ((AdicCompletion.evalₐ (maximalIdeal A) n : CohenStructureAndGRings.LocalCompletion A →+* A ⧸ maximalIdeal A ^ n) x) =
      Ideal.Quotient.mk _ a from h]
    exact Ideal.quotientMap_mk
  have hf : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow _ hle).comp (f n) = f k := by
    intro k n hle
    ext x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n x)
    have hk : AdicCompletion.evalₐ (maximalIdeal A) k x = Ideal.Quotient.mk _ a := by
      rw [← factorPow_evalAlgHom _ hle x, ← ha]; rfl
    rw [RingHom.comp_apply, hf_mk n x a ha.symm, hf_mk k x a hk]
    rfl
  let Φ := IsAdicComplete.liftRingHom _ f hf
  have hΦ : ∀ n x a, AdicCompletion.evalₐ (maximalIdeal A) n x = Ideal.Quotient.mk _ a →
      Φ x - ψ a ∈ DerivationOfLift.extendedIdealSupEpsilon (maximalIdeal (CohenStructureAndGRings.LocalCompletion A)) ^ n := by
    intro n x a h
    rw [← Ideal.Quotient.eq, IsAdicComplete.mk_liftRingHom, hf_mk n x a h]
  have hP1 : ∀ a, Φ (algebraMap A (CohenStructureAndGRings.LocalCompletion A) a) = ψ a := by
    intro a
    rw [← sub_eq_zero]
    exact DerivationOfLift.eq_zero_of_forall_mem_pow hcomp.toIsHausdorff _ fun n =>
      hΦ n _ a (by rw [AdicCompletion.algebraMap_apply]; simp)
  have hP2 : ∀ x, (Φ x).fst = x := by
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n x)
    have h1 := hΦ n x a ha.symm
    have h2 : (Φ x).fst - algebraMap A (CohenStructureAndGRings.LocalCompletion A) a ∈ maximalIdeal (CohenStructureAndGRings.LocalCompletion A) ^ n := by
      cases n with
      | zero => simp
      | succ k =>
        have := (DerivationOfLift.extendedIdealSupEpsilon_pow_succ_le_filtrationIdeal _ k h1).1
        rwa [fst_sub, trivSqZeroExtHomOfDer_fst] at this
    rw [hcc] at h2
    have h3 := evalAlgHom_eq_zero_of_mem_map_pow (maximalIdeal A) n h2
    rw [map_sub, sub_eq_zero] at h3
    rw [h3, ← ha, AdicCompletion.algebraMap_apply]
    simp
  refine ⟨derOfRingHomTrivSqZeroExt Φ hP2, fun a => ?_⟩
  rw [derOfRingHomTrivSqZeroExt_apply, hP1, trivSqZeroExtHomOfDer_snd]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.DerivationExtension
