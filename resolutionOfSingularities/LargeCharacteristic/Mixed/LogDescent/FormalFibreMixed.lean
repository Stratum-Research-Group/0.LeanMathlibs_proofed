import Mathlib
import LargeCharacteristic.StatementExcellent
import LargeCharacteristic.PBasis
import LargeCharacteristic.PBasisAway
import LargeCharacteristic.RegularPIndependent
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Excellent.GRingStable
import LargeCharacteristic.Excellent.GRingPolynomialBasics
import LargeCharacteristic.Excellent.FormalFibre

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsDomain O]

abbrev logFibreMap (P : Ideal O) [P.IsPrime] (y : Ideal (AdicCompletion (maximalIdeal O) O))
    [y.IsPrime] (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    Localization.AtPrime P →+*
      AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) :=
  (algebraMap (Localization.AtPrime y)
    (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y))).comp
    (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm)

private lemma logFormalFibreMixed_localRingHom {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (hf : Function.Surjective f) (Q : Ideal T) [Q.IsPrime] (I : Ideal S)
    [I.IsPrime] (hI : Q.comap f = I) :
    Function.Surjective (Localization.localRingHom I Q f hI.symm) ∧
      RingHom.ker (Localization.localRingHom I Q f hI.symm) =
        (RingHom.ker f).map (algebraMap S (Localization.AtPrime I)) := by
  subst hI
  refine ⟨Excellent.gRingPolynomial_localRingHom_surjective f hf Q,
    le_antisymm (Excellent.gRingPolynomial_ker_localRingHom_le f hf Q) ?_⟩
  rw [Ideal.map_le_iff_le_comap]
  intro s hs
  rw [Ideal.mem_comap, RingHom.mem_ker, Localization.localRingHom_to_map, RingHom.mem_ker.mp hs,
    map_zero]

private lemma logFormalFibreMixed_transport {Q T : Type*} [CommRing Q] [CommRing T] (e : Q ≃+* T)
    (f : T → T) (hadd : ∀ a c, f (a + c) = f a + f c)
    (hl : ∀ a c, f (a * c) = a * f c + c * f a) :
    ∃ δ : Q →+ Q, (∀ a c, δ (a * c) = a * δ c + c * δ a) ∧ ∀ x, δ x = e.symm (f (e x)) := by
  refine ⟨AddMonoidHom.mk' (fun x => e.symm (f (e x))) (fun x x' => by
    simp only [map_add, hadd]), fun a c => ?_, fun x => rfl⟩
  simp only [AddMonoidHom.mk'_apply]
  rw [map_mul, hl, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply]

private lemma logFormalFibreMixed_derivationOf {A : Type*} [CommRing A] {inst : Algebra ℤ A}
    (δ : A →+ A) (h : ∀ a c, δ (a * c) = a * δ c + c * δ a) :
    ∃ d : @Derivation ℤ A A _ _ _ inst _ (AddCommGroup.toIntModule A), ∀ x, d x = δ x := by
  obtain rfl : inst = Ring.toIntAlgebra A := Subsingleton.elim _ _
  exact ⟨Derivation.mk' δ.toIntLinearMap (fun a c => by
    show δ (a * c) = a • δ c + c • δ a
    rw [smul_eq_mul, smul_eq_mul, h]), fun x => rfl⟩

set_option maxHeartbeats 4000000 in
open scoped Classical in

theorem logFormalFibre_fs {p : ℕ} [Fact p.Prime] (hO : IsExcellentRing O) (P : Ideal O)
    [P.IsPrime] (hp : (p : O) ∈ P) (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    (logFibreMap P y hy).Flat ∧
    IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) ⧸
        (maximalIdeal (Localization.AtPrime P)).map (logFibreMap P y hy)) ∧
    ∃ B : Set (Localization.AtPrime P),
      IsPBasis p (fun i : B => residue (Localization.AtPrime P) (i : Localization.AtPrime P)) ∧
      ∃ d : B → Derivation ℤ
          (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) ⧸
            (maximalIdeal (Localization.AtPrime P)).map (logFibreMap P y hy))
          (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) ⧸
            (maximalIdeal (Localization.AtPrime P)).map (logFibreMap P y hy)),
        ∀ i j : B, d i (Ideal.Quotient.mk _ (logFibreMap P y hy (j : Localization.AtPrime P))) =
          if j = i then 1 else 0 := by
  classical
  have := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) :=
    Excellent.completionFacts_isNoetherianRing O
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance

  have hflatD : (algebraMap O (AdicCompletion (maximalIdeal O) O)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  refine ⟨RingHom.Flat.comp (RingHom.Flat.localRingHom hflatD y P hy.symm)
    (RingHom.flat_algebraMap_iff.mpr inferInstance), ?_⟩

  have : IsLocalRing (O ⧸ P) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : CharP (O ⧸ P) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hp)
  have hO' : IsExcellentRing (O ⧸ P) := ⟨inferInstance, Excellent.gRingStable_quotient P hO.2.1,
    Excellent.finiteTypeStable_jTwo hO.2.2.1, Excellent.finiteTypeStable_universallyCatenary hO.2.2.2⟩

  have hK : (maximalIdeal O).map (Ideal.Quotient.mk P) = maximalIdeal (O ⧸ P) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨E0, hE0⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ P)) hK
  set π : AdicCompletion (maximalIdeal O) O →+* AdicCompletion (maximalIdeal (O ⧸ P)) (O ⧸ P) :=
    E0.toRingHom.comp (Ideal.Quotient.mk _) with hπdef
  have hπs : Function.Surjective π := E0.surjective.comp Ideal.Quotient.mk_surjective
  have hπker : RingHom.ker π = P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
    have h : (RingHom.ker (Ideal.Quotient.mk P)).map
        (algebraMap O (AdicCompletion (maximalIdeal O) O)) =
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
      rw [Ideal.mk_ker]
    rw [← h]
    ext z
    simp [π, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hπalg : ∀ o : O, π (algebraMap O _ o) =
      algebraMap (O ⧸ P) (AdicCompletion (maximalIdeal (O ⧸ P)) (O ⧸ P))
        (Ideal.Quotient.mk P o) := fun o => hE0 o

  have hIle : P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ y := by
    rw [Ideal.map_le_iff_le_comap, hy]
  set y' := y.map π with hy'def
  have hcomapπ : y'.comap π = y := by
    rw [hy'def, Ideal.comap_map_of_surjective _ hπs, ← RingHom.ker_eq_comap_bot, hπker]
    exact sup_eq_left.mpr hIle
  have : y'.IsPrime := Ideal.map_isPrime_of_surjective hπs (by rw [hπker]; exact hIle)
  have hy'0 : y'.comap (algebraMap (O ⧸ P) (AdicCompletion (maximalIdeal (O ⧸ P)) (O ⧸ P))) =
      ⊥ := by
    ext a
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, ← hπalg]
    constructor
    · intro h
      have h' : algebraMap O (AdicCompletion (maximalIdeal O) O) o ∈ y'.comap π := h
      rw [hcomapπ] at h'
      have h'' : o ∈ y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) := h'
      rw [hy] at h''
      exact h''
    · intro h
      have h' : o ∈ y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
        rw [hy]; exact h
      have h'' : algebraMap O (AdicCompletion (maximalIdeal O) O) o ∈ y'.comap π := by
        rw [hcomapπ]; exact h'
      exact h''

  obtain ⟨hψs, hψker⟩ := logFormalFibreMixed_localRingHom π hπs y' y hcomapπ
  set ψ := Localization.localRingHom y y' π hcomapπ.symm with hψdef
  have hψmax : (maximalIdeal (Localization.AtPrime y)).map ψ =
      maximalIdeal (Localization.AtPrime y') :=
    IsLocalRing.map_maximalIdeal_of_surjective _ hψs
  obtain ⟨e1, he1⟩ := completionQuotient_exists_ringEquiv ψ hψs
    (maximalIdeal (Localization.AtPrime y)) (maximalIdeal (Localization.AtPrime y')) hψmax
  have hI : (maximalIdeal (Localization.AtPrime P)).map (logFibreMap P y hy) =
      (RingHom.ker ψ).map (algebraMap (Localization.AtPrime y)
        (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y))) := by
    have hcomp : (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O))
        hy.symm).comp (algebraMap O (Localization.AtPrime P)) =
        (algebraMap (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y)).comp
          (algebraMap O (AdicCompletion (maximalIdeal O) O)) :=
      RingHom.ext fun x => by
        rw [RingHom.comp_apply, Localization.localRingHom_to_map, RingHom.comp_apply]
    have hm : (maximalIdeal (Localization.AtPrime P)).map (Localization.localRingHom P y
        (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm) =
        (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).map
          (algebraMap (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y)) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp, ← Ideal.map_map]
    rw [hψker, hπker, logFibreMap, ← Ideal.map_map, hm]

  obtain ⟨-, hreg', B', hB', d', hd'⟩ :=
    Excellent.excFormalFibre_fs (p := p) (O := O ⧸ P) hO' ⊥ y' hy'0
  have hJ' : (maximalIdeal (Localization.AtPrime (⊥ : Ideal (O ⧸ P)))).map
      (Excellent.excFormalFibreMap ⊥ y' hy'0) = ⊥ := by
    have hm0 : maximalIdeal (Localization.AtPrime (⊥ : Ideal (O ⧸ P))) = ⊥ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
    rw [hm0, Ideal.map_bot]
  let e2 := (Ideal.quotEquivOfEq hJ').trans (RingEquiv.quotientBot
    (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y')))
  let Φ := (Ideal.quotEquivOfEq hI).trans (e1.trans e2.symm)
  have hreg : IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) ⧸
        (maximalIdeal (Localization.AtPrime P)).map (logFibreMap P y hy)) := by
    have := hreg'
    exact IsRegularLocalRing.of_ringEquiv Φ.symm
  refine ⟨hreg, ?_⟩

  have hbot : (⊥ : Ideal (O ⧸ P)).comap (Ideal.Quotient.mk P) = P := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  obtain ⟨hσs, -⟩ := logFormalFibreMixed_localRingHom (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective ⊥ P hbot
  set σ := Localization.localRingHom P ⊥ (Ideal.Quotient.mk P) hbot.symm with hσdef
  have hsq : ψ.comp (Localization.localRingHom P y
      (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm) =
      (Localization.localRingHom ⊥ y'
        (algebraMap (O ⧸ P) (AdicCompletion (maximalIdeal (O ⧸ P)) (O ⧸ P))) hy'0.symm).comp σ := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext o
    simp only [RingHom.comp_apply]
    rw [Localization.localRingHom_to_map, hψdef, Localization.localRingHom_to_map, hπalg, hσdef,
      Localization.localRingHom_to_map, Localization.localRingHom_to_map]
  have hΦ : ∀ t : Localization.AtPrime P,
      Φ (Ideal.Quotient.mk _ (logFibreMap P y hy t)) =
        Ideal.Quotient.mk _ (Excellent.excFormalFibreMap ⊥ y' hy'0 (σ t)) := by
    intro t
    have h1 : e1 (Ideal.Quotient.mk _ (algebraMap (Localization.AtPrime y)
        (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y))
        (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O))
          hy.symm t))) =
        algebraMap (Localization.AtPrime y')
          (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))
          (ψ (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O))
            hy.symm t)) := he1 _
    rw [← RingHom.comp_apply ψ, hsq, RingHom.comp_apply] at h1
    apply e2.injective
    simp only [Φ, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
    rw [Ideal.quotEquivOfEq_mk]
    exact h1
  clear_value Φ e2

  have hr : Function.Surjective (ResidueField.map σ) := by
    intro c
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective c
    obtain ⟨t, rfl⟩ := hσs w
    exact ⟨residue _ t, IsLocalRing.ResidueField.map_residue σ t⟩
  let R := RingEquiv.ofBijective (ResidueField.map σ) ⟨(ResidueField.map σ).injective, hr⟩
  have hR : ∀ t, R (residue (Localization.AtPrime P) t) = residue _ (σ t) := fun t =>
    IsLocalRing.ResidueField.map_residue σ t
  clear_value R

  obtain ⟨z, hz⟩ : ∃ z : B' → Localization.AtPrime P, ∀ b : B',
      σ (z b) = (b : Localization.AtPrime (⊥ : Ideal (O ⧸ P))) :=
    ⟨fun b => (hσs (b : Localization.AtPrime (⊥ : Ideal (O ⧸ P)))).choose,
      fun b => (hσs (b : Localization.AtPrime (⊥ : Ideal (O ⧸ P)))).choose_spec⟩
  have hzinj : Function.Injective z := fun b b' h => Subtype.ext (by rw [← hz b, ← hz b', h])
  let eqv : B' ≃ Set.range z := Equiv.ofInjective z hzinj
  have heqv : ∀ i : Set.range z, (i : Localization.AtPrime P) = z (eqv.symm i) := fun i =>
    (Equiv.apply_ofInjective_symm hzinj i).symm
  refine ⟨Set.range z, ?_, ?_⟩
  · have h := (RegularPIndependent.isPBasis_map (Fact.out : p.Prime).ne_zero R.symm hB').comp_equiv
      eqv.symm
    convert h using 1
    funext i
    show residue _ (i : Localization.AtPrime P) =
      R.symm (residue _ ((eqv.symm i : B') : Localization.AtPrime (⊥ : Ideal (O ⧸ P))))
    rw [heqv i, RingEquiv.eq_symm_apply, hR, hz]
  have htr := fun k : B' => logFormalFibreMixed_transport Φ (fun x => d' k x)
    (fun a c => (d' k).map_add a c)
    (fun a c => by
      have h := (d' k).leibniz a c
      rwa [smul_eq_mul, smul_eq_mul] at h)
  choose δ hδl hδ using htr
  refine ⟨fun i => (logFormalFibreMixed_derivationOf (δ (eqv.symm i)) (hδl _)).choose,
    fun i j => ?_⟩
  rw [(logFormalFibreMixed_derivationOf (δ (eqv.symm i)) (hδl _)).choose_spec, hδ, hΦ, heqv j, hz,
    hd']
  by_cases hji : j = i
  · subst hji
    simp
  · rw [if_neg (fun h => hji (eqv.symm.injective h)), if_neg hji, map_zero]

end LargeCharacteristic.Mixed

end
