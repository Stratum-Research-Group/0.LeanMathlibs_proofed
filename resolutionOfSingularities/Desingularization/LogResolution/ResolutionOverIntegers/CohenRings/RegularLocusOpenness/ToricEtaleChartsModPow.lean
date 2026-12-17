import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FormallyEtaleModNilpotent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ToricChart
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Algebra
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ToricFormallyEtale
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis TensorProduct

noncomputable def zmodHomOfCastEqZero (N : ℕ) (R : Type w) [CommRing R] (h : (N : R) = 0) : ZMod N →+* R :=
  haveI := ringChar.charP R
  ZMod.castHom (ringChar.dvd h) R

section
variable {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ)

theorem ringHom_ext {N : ℕ} {R : Type w} [CommRing R] {f g : ToricPolynomialRing (ZMod N) Q c →+* R}
    (h1 : ∀ q, f (toricMonomial (ZMod N) Q c q) = g (toricMonomial (ZMod N) Q c q))
    (h2 : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  refine MvPolynomial.ringHom_ext' ?_ h2
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) h1
  exact RingHom.congr_fun (Subsingleton.elim ((f.comp MvPolynomial.C).comp AddMonoidAlgebra.singleZeroRingHom)
    ((g.comp MvPolynomial.C).comp AddMonoidAlgebra.singleZeroRingHom)) a

theorem exists_ringHom_toricMonomial_X (N : ℕ) {R : Type w} [CommRing R] (h : (N : R) = 0) (χ : Multiplicative Q →* R) (y : Fin c → R) :
    ∃ f : ToricPolynomialRing (ZMod N) Q c →+* R, (∀ q, f (toricMonomial (ZMod N) Q c q) = χ (Multiplicative.ofAdd q)) ∧
      ∀ i, f (MvPolynomial.X i) = y i := by
  refine ⟨MvPolynomial.eval₂Hom (AddMonoidAlgebra.liftNCRingHom (zmodHomOfCastEqZero N R h) χ fun _ _ => Commute.all _ _) y,
    fun q => ?_, fun i => by simp⟩
  have : AddMonoidAlgebra.liftNCRingHom (zmodHomOfCastEqZero N R h) χ (fun _ _ => Commute.all _ _) (AddMonoidAlgebra.single q 1) =
      zmodHomOfCastEqZero N R h 1 * χ (Multiplicative.ofAdd q) := AddMonoidAlgebra.liftNC_single _ _ _ _
  rw [toricMonomial, MvPolynomial.eval₂Hom_C, this, map_one, one_mul]

noncomputable def monomialMonoidHom (k : Type u) [CommRing k] : Multiplicative Q →* ToricPolynomialRing k Q c :=
  (MvPolynomial.C : AddMonoidAlgebra k Q →+* ToricPolynomialRing k Q c).toMonoidHom.comp (AddMonoidAlgebra.of k Q)

theorem monomialMonoidHom_ofAdd (k : Type u) [CommRing k] (q : Q) : monomialMonoidHom Q c k (Multiplicative.ofAdd q) = toricMonomial k Q c q := rfl

end

theorem formallyEtale_quotient_of_formallyEtale {A₁ : Type u} {A : Type v} {B B₁ : Type w} [CommRing A₁] [CommRing A] [CommRing B] [CommRing B₁]
    [Algebra A B] (J : Ideal A) (φ1 : A₁ →+* B₁) (he : φ1.FormallyEtale) (g : A₁ →+* A ⧸ J)
    (hg : Function.Surjective g) (e : B₁ ≃+* B ⧸ J.map (algebraMap A B))
    (hc : e.toRingHom.comp φ1 = (algebraMap (A ⧸ J) (B ⧸ J.map (algebraMap A B))).comp g) :
    Algebra.FormallyEtale (A ⧸ J) (B ⧸ J.map (algebraMap A B)) := by
  letI := φ1.toAlgebra
  letI := g.toAlgebra
  letI : Algebra A₁ (B ⧸ J.map (algebraMap A B)) := (e.toRingHom.comp φ1).toAlgebra
  haveI : IsScalarTower A₁ (A ⧸ J) (B ⧸ J.map (algebraMap A B)) := IsScalarTower.of_algebraMap_eq' hc
  haveI : Algebra.FormallyEtale A₁ B₁ := he
  haveI : Algebra.FormallyEtale A₁ (B ⧸ J.map (algebraMap A B)) :=
    Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)
  haveI : Algebra.FormallyUnramified A₁ (A ⧸ J) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId A₁ (A ⧸ J)) hg
  exact Algebra.FormallyEtale.of_restrictScalars (R := A₁)

theorem flat_of_forall_smul_eq_zero {k : Type u} {M : Type w} [CommRing k] [IsPrincipalIdealRing k] [AddCommGroup M] [Module k M]
    (h : ∀ (a : k) (x : M), a • x = 0 → ∃ (b : k) (m : M), b * a = 0 ∧ x = b • m) : Module.Flat k M := by
  rw [Module.Flat.iff_lift_lsmul_comp_subtype_injective]
  intro I _
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have hmem : a ∈ I := by rw [ha]; exact Submodule.mem_span_singleton_self a
  have hall : ∀ t : I ⊗[k] M, ∃ x : M, t = (⟨a, hmem⟩ : I) ⊗ₜ x := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul i x =>
      have hi : (i : k) ∈ Submodule.span k {a} := ha ▸ i.2
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hi
      refine ⟨d • x, ?_⟩
      have : i = d • (⟨a, hmem⟩ : I) := Subtype.ext hd.symm
      rw [this, smul_tmul]
    | add s t hs ht =>
      obtain ⟨x, rfl⟩ := hs
      obtain ⟨x', rfl⟩ := ht
      exact ⟨x + x', by rw [tmul_add]⟩
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨x, rfl⟩ := hall t
  obtain ⟨b, m, hb, rfl⟩ := h a x (by simpa using ht)
  have : b • (⟨a, hmem⟩ : I) = 0 := Subtype.ext hb
  rw [← smul_tmul, this, zero_tmul]

theorem eq_zero_of_pow_mul_eq_zero {p : ℕ} {S : Type w} [CommRing S] (ptf : ∀ s : S, (p : S) * s = 0 → s = 0) (k : ℕ) (s : S)
    (h : (p : S) ^ k * s = 0) : s = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (ptf _ (by rw [← mul_assoc, ← pow_succ']; exact h))

theorem flat_zmod_pow_quotient_span_pow (p : ℕ) [hp : Fact p.Prime] {S : Type w} [CommRing S] (ptf : ∀ s : S, (p : S) * s = 0 → s = 0) (n : ℕ)
    [Algebra (ZMod (p ^ n)) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)})] :
    Module.Flat (ZMod (p ^ n)) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : IsPrincipalIdealRing (ZMod (p ^ n)) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod (p ^ n))) (ZMod.ringHom_surjective _)
  refine flat_of_forall_smul_eq_zero fun a x hx => ?_
  by_cases ha : a = 0
  · exact ⟨1, x, by rw [ha, mul_zero], (one_smul _ _).symm⟩
  have hv : a.val ≠ 0 := fun h => ha ((ZMod.val_eq_zero a).1 h)
  obtain ⟨e, u, hu, hau⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv p hp.out.ne_one
  have ha' : a = (p : ZMod (p ^ n)) ^ e * (u : ZMod (p ^ n)) := by
    rw [← ZMod.natCast_zmod_val a, hau]; push_cast; rfl
  have hpn : (p : ZMod (p ^ n)) ^ n = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hen : e ≤ n := by
    by_contra hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hlt).le
    exact ha (by rw [ha', pow_add, hpn, zero_mul, zero_mul])
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hen
  have hunit : IsUnit (u : ZMod (p ^ n)) :=
    (ZMod.isUnit_iff_coprime u (p ^ n)).2 (Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hu).symm)
  have h1 : ((p : ZMod (p ^ n)) ^ e) • x = 0 := by
    obtain ⟨v, hv⟩ := hunit.exists_left_inv
    have : ((p : ZMod (p ^ n)) ^ e) = v * a := by rw [ha', mul_left_comm, hv, mul_one]
    rw [this, mul_smul, hx, smul_zero]
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hsm : ∀ (j : ℕ) (t : S), ((p : ZMod (p ^ n)) ^ j) • (Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : S)}) t) =
      Ideal.Quotient.mk _ ((p : S) ^ j * t) := fun j t => by
    rw [Algebra.smul_def, map_pow, map_natCast, map_mul, map_pow, map_natCast]
  rw [hsm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h1
  obtain ⟨t, ht⟩ := h1
  refine ⟨(p : ZMod (p ^ n)) ^ d, Ideal.Quotient.mk _ t, ?_, ?_⟩
  · rw [ha', ← mul_assoc, ← pow_add, add_comm, ← hd, hpn, zero_mul]
  · rw [hsm]
    congr 1
    have : (p : S) ^ e * (s - (p : S) ^ d * t) = 0 := by
      rw [mul_sub, ← ht, ← mul_assoc, ← pow_add, ← hd]; push_cast; ring
    exact sub_eq_zero.1 (eq_zero_of_pow_mul_eq_zero ptf e _ this)

theorem exists_formallyEtale_toricPolynomialRing_zmod_pow (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) {S : Type w} [CommRing S]
    (χ : Multiplicative Q →* S) (y : Fin c → S) (ptf : ∀ s : S, (p : S) * s = 0 → s = 0)
    (φ1 : ToricPolynomialRing (ZMod p) Q c →+* S ⧸ Ideal.span {((p : ℕ) : S)}) (hc : IsToricPolynomialCompatible Q c p χ y φ1)
    (he : φ1.FormallyEtale) : ∀ n : ℕ, 0 < n →
    ∃ φ : ToricPolynomialRing (ZMod (p ^ n)) Q c →+* S ⧸ Ideal.span {((p ^ n : ℕ) : S)},
      IsToricPolynomialCompatible Q c (p ^ n) χ y φ ∧ φ.FormallyEtale := by
  intro n hn
  have h0 : ((p ^ n : ℕ) : S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨φ, hφ1, hφ2⟩ := exists_ringHom_toricMonomial_X Q c (p ^ n) h0
    ((Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : S)})).toMonoidHom.comp χ) fun i => Ideal.Quotient.mk _ (y i)
  refine ⟨φ, ⟨hφ1, hφ2⟩, ?_⟩
  letI := φ.toAlgebra
  letI : Algebra (ZMod (p ^ n)) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) :=
    (φ.comp (algebraMap (ZMod (p ^ n)) (ToricPolynomialRing (ZMod (p ^ n)) Q c))).toAlgebra
  haveI : IsScalarTower (ZMod (p ^ n)) (ToricPolynomialRing (ZMod (p ^ n)) Q c) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hI : IsNilpotent (Ideal.span {(p : ZMod (p ^ n))}) := ⟨n, by
    rw [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self]
    exact Ideal.span_singleton_eq_bot.2 rfl⟩
  refine formallyEtale_of_formallyEtale_mod_nilpotent (ZMod (p ^ n)) (ToricPolynomialRing (ZMod (p ^ n)) Q c) _ (Ideal.span {(p : ZMod (p ^ n))}) hI
    inferInstance (flat_zmod_pow_quotient_span_pow p ptf n) ?_
  set J : Ideal (ToricPolynomialRing (ZMod (p ^ n)) Q c) :=
    (Ideal.span {(p : ZMod (p ^ n))}).map (algebraMap (ZMod (p ^ n)) (ToricPolynomialRing (ZMod (p ^ n)) Q c)) with hJ
  have hJ' : J = Ideal.span {(p : ToricPolynomialRing (ZMod (p ^ n)) Q c)} := by
    rw [hJ, Ideal.map_span, Set.image_singleton, map_natCast]
  have hp0 : ((p : ℕ) : ToricPolynomialRing (ZMod (p ^ n)) Q c ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem, hJ']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨g, hg1, hg2⟩ := exists_ringHom_toricMonomial_X Q c p hp0 ((Ideal.Quotient.mk J).toMonoidHom.comp (monomialMonoidHom Q c (ZMod (p ^ n))))
    fun i => Ideal.Quotient.mk J (MvPolynomial.X i)
  have hq0 : ((p ^ n : ℕ) : ToricPolynomialRing (ZMod p) Q c) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (ToricPolynomialRing (ZMod p) Q c)), Nat.cast_pow, ZMod.natCast_self, zero_pow hn.ne',
      map_zero]
  obtain ⟨π, hπ1, hπ2⟩ := exists_ringHom_toricMonomial_X Q c (p ^ n) hq0 (monomialMonoidHom Q c (ZMod p)) fun i => MvPolynomial.X i
  have hgπ : g.comp π = Ideal.Quotient.mk J :=
    ringHom_ext Q c (fun q => by rw [RingHom.comp_apply, hπ1, monomialMonoidHom_ofAdd, hg1]; rfl) fun i => by
      rw [RingHom.comp_apply, hπ2, hg2]
  have hg : Function.Surjective g := fun z => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨π a, RingHom.congr_fun hgπ a⟩
  have hle : Ideal.span {((p ^ n : ℕ) : S)} ≤ Ideal.span {((p : ℕ) : S)} := by
    rw [Ideal.span_singleton_le_span_singleton, Nat.cast_pow]
    exact dvd_pow_self _ hn.ne'
  have hK : (Ideal.span {((p : ℕ) : S)}).map (Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : S)})) =
      J.map (algebraMap (ToricPolynomialRing (ZMod (p ^ n)) Q c) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)})) := by
    rw [hJ', Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_natCast, map_natCast]
  let e := (DoubleQuot.quotQuotEquivQuotOfLE hle).symm.trans (Ideal.quotEquivOfEq hK)
  have he' : ∀ s : S, e (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s) := fun _ => rfl
  have ha : ∀ a : ToricPolynomialRing (ZMod (p ^ n)) Q c, algebraMap (ToricPolynomialRing (ZMod (p ^ n)) Q c ⧸ J)
      ((S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) ⧸ J.map (algebraMap _ (S ⧸ Ideal.span {((p ^ n : ℕ) : S)})))
      (Ideal.Quotient.mk J a) = Ideal.Quotient.mk _ (φ a) := fun _ => rfl
  refine formallyEtale_quotient_of_formallyEtale J φ1 he g hg e (ringHom_ext Q c (fun q => ?_) fun i => ?_)
  · change e (φ1 _) = algebraMap _ _ (g _)
    rw [hc.1, he', hg1]
    exact ((ha (toricMonomial _ Q c q)).trans (congrArg _ (hφ1 q))).symm
  · change e (φ1 _) = algebraMap _ _ (g _)
    rw [hc.2, he', hg2, ha, hφ2]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ToricFormallyEtale
