import LargeCharacteristic.Excellent.FormalFibreAux
import LargeCharacteristic.Excellent.RegularityTools

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

section Completion

variable {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [CharP S p]

attribute [local instance] excFormalFibreAux_expChar

theorem excFormalFibreAux_exists_sub_mem (c : AdicCompletion (maximalIdeal S) S) :
    ∃ s : S, c - algebraMap S _ s ∈ maximalIdeal (AdicCompletion (maximalIdeal S) S) := by
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (c.1 1)
  refine ⟨s, ?_⟩
  rw [AdicCompletion.mem_maximalIdeal_iff_eval_one_eq_zero]
  rw [AdicCompletion.val_sub, AdicCompletion.algebraMap_apply, Pi.sub_apply, AdicCompletion.of_apply,
    ← hs, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
  rfl

end Completion

section CompletionThm

variable {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [CharP S p]

attribute [local instance] excFormalFibreAux_expChar

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem excFormalFibreAux_completion {s : ℕ} (b : Fin s → S)
    (hreg : IsRegularLocalRing (MvPolynomial (Fin s) S ⧸ excFormalFibreAux_rel p b)) :
    IsRegularLocalRing (MvPolynomial (Fin s) (AdicCompletion (maximalIdeal S) S) ⧸
      excFormalFibreAux_rel p (fun i => algebraMap S (AdicCompletion (maximalIdeal S) S) (b i))) := by
  classical
  set Sh := AdicCompletion (maximalIdeal S) S with hSh
  have : IsNoetherianRing Sh := completion_isNoetherianRing S p
  have : CharP Sh p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap S Sh),
      CharP.cast_eq_zero, map_zero]
  set b' : Fin s → Sh := fun i => algebraMap S Sh (b i) with hb'
  set R := MvPolynomial (Fin s) S ⧸ excFormalFibreAux_rel p b with hR
  set R' := MvPolynomial (Fin s) Sh ⧸ excFormalFibreAux_rel p b' with hR'
  have : IsLocalRing R := excFormalFibreAux_isLocalRing b
  have : IsLocalRing R' := excFormalFibreAux_isLocalRing b'
  have hle : excFormalFibreAux_rel p b ≤ (excFormalFibreAux_rel p b').comap
      (MvPolynomial.map (algebraMap S Sh)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_pow, MvPolynomial.map_X, MvPolynomial.map_C]
    exact Ideal.subset_span ⟨i, rfl⟩
  let θ : R →+* R' := Ideal.quotientMap _ (MvPolynomial.map (algebraMap S Sh)) hle
  have hθ : ∀ g, θ (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap S Sh) g) := fun g => rfl
  have hpres : ∀ g, excFormalFibreAux_pres p b' (MvPolynomial.map (algebraMap S Sh) g) =
      algebraMap S Sh (excFormalFibreAux_pres p b g) := by
    have key : (excFormalFibreAux_pres p b').comp (MvPolynomial.map (algebraMap S Sh)) =
        (algebraMap S Sh).comp (excFormalFibreAux_pres p b) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [excFormalFibreAux_pres, frobenius_def]
      · intro i
        simp [excFormalFibreAux_pres, hb']
    intro g
    exact congrArg (fun F => F g) key
  have hloc : ∀ a : R, IsUnit (θ a) → IsUnit a := by
    intro a ha
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hθ, excFormalFibreAux_isUnit_iff, hpres] at ha
    rw [excFormalFibreAux_isUnit_iff]
    exact isUnit_of_map_unit (algebraMap S Sh) _ ha
  letI : Algebra R R' := θ.toAlgebra
  have : IsLocalHom (algebraMap R R') := ⟨hloc⟩
  have tS : IsScalarTower S R R' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply S (MvPolynomial (Fin s) S) R,
      Ideal.Quotient.algebraMap_eq, hθ, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      IsScalarTower.algebraMap_apply S (MvPolynomial (Fin s) Sh) R', Ideal.Quotient.algebraMap_eq,
      MvPolynomial.algebraMap_apply]

  let lf : TensorProduct S R Sh →ₐ[R] R' := Algebra.TensorProduct.lift (Algebra.ofId R R')
    (IsScalarTower.toAlgHom S Sh R') (fun _ _ => Commute.all _ _)
  have hone : ∀ c : S, (algebraMap S R c) ⊗ₜ[S] (1 : Sh) = (1 : R) ⊗ₜ[S] algebraMap S Sh c := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let ι₀ : MvPolynomial (Fin s) Sh →+* TensorProduct S R Sh := MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeRight.toRingHom : Sh →+* TensorProduct S R Sh)
    (fun i => Ideal.Quotient.mk (excFormalFibreAux_rel p b) (MvPolynomial.X i) ⊗ₜ[S] (1 : Sh))
  have hι₀ : excFormalFibreAux_rel p b' ≤ RingHom.ker ι₀ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow,
      (Ideal.Quotient.eq (I := excFormalFibreAux_rel p b)).mpr
        (Ideal.subset_span (Set.mem_range_self (f := fun i =>
          MvPolynomial.X i ^ p - MvPolynomial.C (b i)) i))]
    rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, hone, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, sub_self]
  let ι : R' →+* TensorProduct S R Sh := Ideal.Quotient.lift _ ι₀ hι₀
  have hlf1 : ∀ r : R, lf (r ⊗ₜ[S] (1 : Sh)) = θ r := fun r => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  have hlf2 : ∀ c : Sh, lf ((1 : R) ⊗ₜ[S] c) = algebraMap Sh R' c := fun c => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hA : (lf : TensorProduct S R Sh →+* R').comp ι = RingHom.id R' := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply]
      show lf (ι₀ (MvPolynomial.C c)) = _
      rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, hlf2]
      rfl
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      show lf (ι₀ (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X', hlf1, hθ, MvPolynomial.map_X]
      rfl
  have hιθ : ∀ r : R, ι (θ r) = r ⊗ₜ[S] (1 : Sh) := by
    have key : ι.comp θ = (Algebra.TensorProduct.includeLeftRingHom : R →+* TensorProduct S R Sh) := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply]
        show ι₀ (MvPolynomial.map (algebraMap S Sh) (MvPolynomial.C c)) = _
        rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
          ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, hone]
      · intro i
        simp only [RingHom.comp_apply]
        show ι₀ (MvPolynomial.map (algebraMap S Sh) (MvPolynomial.X i)) = _
        rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X',
          Algebra.TensorProduct.includeLeftRingHom_apply]
    intro r
    exact congrArg (fun F => F r) key
  have hιS : ∀ c : Sh, ι (algebraMap Sh R' c) = (1 : R) ⊗ₜ[S] c := by
    intro c
    show ι₀ (MvPolynomial.C c) = _
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  have hB : ∀ t : TensorProduct S R Sh, ι (lf t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul r c =>
      have e : r ⊗ₜ[S] c = (r ⊗ₜ[S] (1 : Sh)) * ((1 : R) ⊗ₜ[S] c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e, map_mul, map_mul, hlf1, hlf2, hιθ, hιS]
    | add x z hx hz => rw [map_add, map_add, hx, hz]
  have hbij : Function.Bijective lf :=
    ⟨fun x z h => by rw [← hB x, ← hB z, h], fun z => ⟨ι z, congrArg (fun F => F z) hA⟩⟩
  let eT : TensorProduct S R Sh ≃ₐ[R] R' := AlgEquiv.ofBijective lf hbij
  have : Module.Flat R R' := Module.Flat.of_linearEquiv eT.symm.toLinearEquiv

  have hdec : ∀ g : MvPolynomial (Fin s) Sh, ∃ g₀ : MvPolynomial (Fin s) S,
      g - MvPolynomial.map (algebraMap S Sh) g₀ ∈ (maximalIdeal Sh).map MvPolynomial.C := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | monomial μ c =>
      obtain ⟨t, ht⟩ := excFormalFibreAux_exists_sub_mem c
      refine ⟨MvPolynomial.monomial μ t, ?_⟩
      rw [MvPolynomial.map_monomial, ← map_sub, ← mul_one (c - _), ← MvPolynomial.C_mul_monomial]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ht)
    | add f g hf hg =>
      obtain ⟨f₀, hf₀⟩ := hf
      obtain ⟨g₀, hg₀⟩ := hg
      refine ⟨f₀ + g₀, ?_⟩
      have : f + g - MvPolynomial.map (algebraMap S Sh) (f₀ + g₀) =
          (f - MvPolynomial.map (algebraMap S Sh) f₀) + (g - MvPolynomial.map (algebraMap S Sh) g₀) := by
        rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ hf₀ hg₀
  have hmS : (maximalIdeal S).map ((Ideal.Quotient.mk (excFormalFibreAux_rel p b)).comp
      MvPolynomial.C) ≤ maximalIdeal R := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    rw [Ideal.mem_comap, RingHom.comp_apply, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      excFormalFibreAux_isUnit_iff]
    simp only [excFormalFibreAux_pres, MvPolynomial.eval₂Hom_C, frobenius_def]
    rw [isUnit_pow_iff (Fact.out : p.Prime).ne_zero]
    exact (IsLocalRing.mem_maximalIdeal _).mp hc
  have hcomp : ((Ideal.Quotient.mk (excFormalFibreAux_rel p b')).comp
      MvPolynomial.C).comp (algebraMap S Sh) =
      θ.comp ((Ideal.Quotient.mk (excFormalFibreAux_rel p b)).comp MvPolynomial.C) := by
    ext c
    simp only [RingHom.comp_apply, hθ, MvPolynomial.map_C]
  have hmax_le : (maximalIdeal R).map (algebraMap R R') ≤ maximalIdeal R' := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => (IsLocalRing.mem_maximalIdeal _).mp ha (hloc a hu)
  have hmax : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R' := by
    apply le_antisymm hmax_le
    · intro z hz
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨g₀, hg₀⟩ := hdec g
      have h1 : Ideal.Quotient.mk (excFormalFibreAux_rel p b')
          (g - MvPolynomial.map (algebraMap S Sh) g₀) ∈ (maximalIdeal R).map (algebraMap R R') := by
        have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (excFormalFibreAux_rel p b')) hg₀
        rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, Ideal.map_map, hcomp, ← Ideal.map_map] at h2
        exact Ideal.map_mono hmS h2
      have h3 : θ (Ideal.Quotient.mk _ g₀) ∈ maximalIdeal R' := by
        have : θ (Ideal.Quotient.mk _ g₀) = Ideal.Quotient.mk _ g -
            Ideal.Quotient.mk _ (g - MvPolynomial.map (algebraMap S Sh) g₀) := by
          rw [hθ, map_sub, sub_sub_cancel]
        rw [this]
        exact Ideal.sub_mem _ hz (hmax_le h1)
      have h4 : Ideal.Quotient.mk (excFormalFibreAux_rel p b) g₀ ∈ maximalIdeal R := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact fun hu => (IsLocalRing.mem_maximalIdeal _).mp h3 (hu.map θ)
      have h5 : Ideal.Quotient.mk (excFormalFibreAux_rel p b') g =
          algebraMap R R' (Ideal.Quotient.mk _ g₀) +
            Ideal.Quotient.mk _ (g - MvPolynomial.map (algebraMap S Sh) g₀) := by
        rw [RingHom.algebraMap_toAlgebra, hθ, map_sub, add_sub_cancel]
      rw [h5]
      exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ h4) h1
  have : IsRegularLocalRing (R' ⧸ (maximalIdeal R).map (algebraMap R R')) :=
    IsRegularLocalRing.of_ringEquiv (R := ResidueField R') (Ideal.quotEquivOfEq hmax.symm)
  exact regularityTools_of_flat (A := R) (A' := R')

end CompletionThm

section Zero

variable {p : ℕ} {S : Type*} [CommRing S]

def excFormalFibreAux_equivZero (b : Fin 0 → S) :
    (MvPolynomial (Fin 0) S ⧸ excFormalFibreAux_rel p b) ≃+* S :=
  (Ideal.quotEquivOfEq (by simp [excFormalFibreAux_rel] :
      excFormalFibreAux_rel p b = ⊥)).trans
    ((RingEquiv.quotientBot _).trans (MvPolynomial.isEmptyAlgEquiv S (Fin 0)).toRingEquiv)

end Zero

end Excellent

end LargeCharacteristic

end
