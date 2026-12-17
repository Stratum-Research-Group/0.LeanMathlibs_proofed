import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Unramified.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
universe w v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricPolynomialNilpotentLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

noncomputable def zmodToricPolynomialLift (N : ℕ) {B : Type v} [CommRing B] (hN : (N : B) = 0) (μ : Multiplicative Q →* B)
    (b : Fin c → B) : ToricPolynomialRing (ZMod N) Q c →+* B :=
  MvPolynomial.eval₂Hom (AddMonoidAlgebra.liftNCRingHom (ZMod.castHom (ringChar.dvd hN) B) μ
    (fun _ _ => Commute.all _ _)) b

theorem zmodToricPolynomialLift_toricMonomial (N : ℕ) {B : Type v} [CommRing B] (hN : (N : B) = 0) (μ : Multiplicative Q →* B)
    (b : Fin c → B) (q : Q) : zmodToricPolynomialLift N hN μ b (toricMonomial (ZMod N) Q c q) = μ (Multiplicative.ofAdd q) := by
  simp only [zmodToricPolynomialLift, toricMonomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  have h1 := map_one (ZMod.castHom (ringChar.dvd hN) B)
  simp only [ZMod.castHom_apply] at h1
  simp [h1]

theorem zmodToricPolynomialLift_X (N : ℕ) {B : Type v} [CommRing B] (hN : (N : B) = 0) (μ : Multiplicative Q →* B)
    (b : Fin c → B) (i : Fin c) : zmodToricPolynomialLift N hN μ b (MvPolynomial.X i) = b i := by
  simp [zmodToricPolynomialLift]

theorem zmod_toricPolynomialRing_ringHom_ext (N : ℕ) {B : Type v} [CommRing B] (f g : ToricPolynomialRing (ZMod N) Q c →+* B)
    (hq : ∀ q : Q, f (toricMonomial (ZMod N) Q c q) = g (toricMonomial (ZMod N) Q c q))
    (hX : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) hX
  have : f.comp MvPolynomial.C = g.comp MvPolynomial.C := by
    refine AddMonoidAlgebra.ringHom_ext (fun x => ?_) (fun q => ?_)
    · have := RingHom.congr_fun (Subsingleton.elim ((f.comp MvPolynomial.C).comp AddMonoidAlgebra.singleZeroRingHom)
        ((g.comp MvPolynomial.C).comp AddMonoidAlgebra.singleZeroRingHom)) x
      simpa using this
    · simpa [toricMonomial] using hq q
  exact RingHom.congr_fun this a

variable {p : ℕ} {S : Type w} [CommRing S]

theorem map_eq_zero_of_mem_span_natCast (N : ℕ) {C : Type v} [CommRing C] (φ : S →+* C) (h : (N : C) = 0) :
    ∀ x ∈ Ideal.span {(N : S)}, φ x = 0 := by
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  simp [h]

theorem exists_lift_of_isNilpotent_ker (T : ToricFPair p Q c S) {B C : Type v} [CommRing B] [CommRing C] (π : B →+* C)
    (hπ : Function.Surjective π) (hK : IsNilpotent (RingHom.ker π)) (n : ℕ) (hn : 0 < n)
    (hpB : ((p ^ n : ℕ) : B) = 0) (φ : S →+* C) (μ : Multiplicative Q →* B) (b : Fin c → B)
    (hμ : ∀ q, π (μ q) = φ (T.χ q)) (hb : ∀ i, π (b i) = φ (T.y i)) :
    ∃ f : S →+* B, π.comp f = φ ∧ (∀ q, f (T.χ q) = μ q) ∧ ∀ i, f (T.y i) = b i := by
  obtain ⟨φN, hc, hfe⟩ := T.fe n hn
  have hpC : ((p ^ n : ℕ) : C) = 0 := by rw [← map_natCast π, hpB, map_zero]
  let θ := zmodToricPolynomialLift (p ^ n) hpB μ b
  let φb : S ⧸ Ideal.span {((p ^ n : ℕ) : S)} →+* C :=
    Ideal.Quotient.lift _ φ (map_eq_zero_of_mem_span_natCast _ φ hpC)
  let _ : Algebra (ToricPolynomialRing (ZMod (p ^ n)) Q c) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) := φN.toAlgebra
  have _ : Algebra.FormallyEtale (ToricPolynomialRing (ZMod (p ^ n)) Q c) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) := hfe
  let _ : Algebra (ToricPolynomialRing (ZMod (p ^ n)) Q c) B := θ.toAlgebra
  let _ : Algebra (ToricPolynomialRing (ZMod (p ^ n)) Q c) C := (π.comp θ).toAlgebra
  have hcomp : φb.comp φN = π.comp θ := by
    refine zmod_toricPolynomialRing_ringHom_ext _ _ _ (fun q => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, hc.1 q, θ, zmodToricPolynomialLift_toricMonomial, hμ, φb, Ideal.Quotient.lift_mk]
    · simp only [RingHom.comp_apply, hc.2 i, θ, zmodToricPolynomialLift_X, hb, φb, Ideal.Quotient.lift_mk]
  let πA : B →ₐ[ToricPolynomialRing (ZMod (p ^ n)) Q c] C := { π with commutes' := fun _ => rfl }
  let φA : (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) →ₐ[ToricPolynomialRing (ZMod (p ^ n)) Q c] C :=
    { φb with commutes' := fun a => RingHom.congr_fun hcomp a }
  let g := Algebra.FormallySmooth.liftOfSurjective φA πA hπ hK
  have hg : ∀ x, π (g x) = φb x := fun x => Algebra.FormallySmooth.liftOfSurjective_apply φA πA hπ hK x
  have hgA : ∀ a, g (φN a) = θ a := fun a => g.commutes a
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk _), ?_, fun q => ?_, fun i => ?_⟩
  · ext s
    simp [hg, φb]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 := hc.1 (Multiplicative.toAdd q)
    simp only [ofAdd_toAdd] at h1
    rw [← h1, hgA, zmodToricPolynomialLift_toricMonomial, ofAdd_toAdd]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hc.2 i, hgA, zmodToricPolynomialLift_X]

theorem lift_eq_of_isNilpotent_ker (T : ToricFPair p Q c S) {B C : Type v} [CommRing B] [CommRing C] (π : B →+* C)
    (hK : IsNilpotent (RingHom.ker π)) (n : ℕ) (hn : 0 < n) (hpB : ((p ^ n : ℕ) : B) = 0)
    (f g : S →+* B) (hfg : π.comp f = π.comp g) (hχ : ∀ q, f (T.χ q) = g (T.χ q))
    (hy : ∀ i, f (T.y i) = g (T.y i)) : f = g := by
  obtain ⟨φN, hc, hfe⟩ := T.fe n hn
  let fb : S ⧸ Ideal.span {((p ^ n : ℕ) : S)} →+* B := Ideal.Quotient.lift _ f (map_eq_zero_of_mem_span_natCast _ f hpB)
  let gb : S ⧸ Ideal.span {((p ^ n : ℕ) : S)} →+* B := Ideal.Quotient.lift _ g (map_eq_zero_of_mem_span_natCast _ g hpB)
  let _ : Algebra (ToricPolynomialRing (ZMod (p ^ n)) Q c) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) := φN.toAlgebra
  have _ : Algebra.FormallyEtale (ToricPolynomialRing (ZMod (p ^ n)) Q c) (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) := hfe
  let _ : Algebra (ToricPolynomialRing (ZMod (p ^ n)) Q c) B := (fb.comp φN).toAlgebra
  have hcomp : gb.comp φN = fb.comp φN := by
    refine zmod_toricPolynomialRing_ringHom_ext _ _ _ (fun q => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, hc.1 q, fb, gb, Ideal.Quotient.lift_mk, hχ]
    · simp only [RingHom.comp_apply, hc.2 i, fb, gb, Ideal.Quotient.lift_mk, hy]
  let fA : (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) →ₐ[ToricPolynomialRing (ZMod (p ^ n)) Q c] B :=
    { fb with commutes' := fun _ => rfl }
  let gA : (S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) →ₐ[ToricPolynomialRing (ZMod (p ^ n)) Q c] B :=
    { gb with commutes' := fun a => RingHom.congr_fun hcomp a }
  have h := Algebra.FormallyUnramified.lift_unique_of_ringHom π hK fA gA (by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simpa [fA, gA, fb, gb] using RingHom.congr_fun hfg s)
  ext s
  have := congrArg (fun F : _ →ₐ[_] B => F (Ideal.Quotient.mk _ s)) h
  simpa [fA, gA, fb, gb] using this

end ToricPolynomialNilpotentLift
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPolynomialNilpotentLift Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : ℕ} {S : Type w} [CommRing S]

theorem natCast_pow_quotient_pow_eq_zero {D : Type v} [CommRing D] (dd : Ideal D) {N : ℕ} (hN : (p : D) ^ N ∈ dd) (m : ℕ) :
    ((p ^ (N * m + 1) : ℕ) : D ⧸ dd ^ m) = 0 := by
  rw [Nat.cast_pow, pow_succ, NilpotentLifting.natCast_pow_mul_eq_zero_in_quotient_pow dd hN m, zero_mul]

theorem isNilpotent_ker_quotient_factor {D : Type v} [CommRing D] (dd I : Ideal D) (hI : I ≤ dd) (m : ℕ) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factor (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m))) :=
  ⟨m, NilpotentLifting.ker_quotientFactor_sup_pow_pow_eq_bot dd I hI m⟩

theorem exists_lift_of_formalEtaleTarget (T : ToricFPair p Q c S) {D : Type v} [CommRing D] (dd I : Ideal D) (hT : FormalEtaleTarget p dd I)
    (φ0 : S →+* D ⧸ I) (μ : Multiplicative Q →* D) (a : Fin c → D)
    (hμ : ∀ q, Ideal.Quotient.mk I (μ q) = φ0 (T.χ q)) (ha : ∀ i, Ideal.Quotient.mk I (a i) = φ0 (T.y i)) :
    ∃ f : S →+* D, (Ideal.Quotient.mk I).comp f = φ0 ∧ (∀ q, f (T.χ q) = μ q) ∧ ∀ i, f (T.y i) = a i := by
  obtain ⟨_, hc, ⟨N, hN⟩, hId, hcl⟩ := hT
  have := hc
  have hex : ∀ m : ℕ, ∃ F : S →+* D ⧸ dd ^ m,
      (Ideal.Quotient.factor (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m)).comp F =
        (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ dd ^ m)).comp φ0 ∧
      (∀ q, F (T.χ q) = Ideal.Quotient.mk (dd ^ m) (μ q)) ∧ ∀ i, F (T.y i) = Ideal.Quotient.mk (dd ^ m) (a i) := by
    intro m
    exact exists_lift_of_isNilpotent_ker T _ (Ideal.Quotient.factor_surjective _) (isNilpotent_ker_quotient_factor dd I hId m) (N * m + 1)
      (Nat.succ_pos _) (natCast_pow_quotient_pow_eq_zero dd hN m) _ ((Ideal.Quotient.mk (dd ^ m) : D →* D ⧸ dd ^ m).comp μ) _
      (fun q => by simp [← hμ q]) (fun i => by simp [← ha i])
  choose F hF1 hFχ hFy using hex
  have key : ∀ m s (z : D), φ0 s = Ideal.Quotient.mk I z →
      Ideal.Quotient.factor (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m) (F m s) =
        Ideal.Quotient.mk (I ⊔ dd ^ m) z := by
    intro m s z hz
    rw [← RingHom.comp_apply, hF1 m, RingHom.comp_apply, hz, Ideal.Quotient.factor_mk]
  have hcomp : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow dd hle).comp (F n) = F m := by
    intro m n hle
    refine lift_eq_of_isNilpotent_ker T (Ideal.Quotient.factor (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m)) (isNilpotent_ker_quotient_factor dd I hId m)
      (N * m + 1) (Nat.succ_pos _) (natCast_pow_quotient_pow_eq_zero dd hN m) _ _ ?_ (fun q => ?_) (fun i => ?_)
    · ext s
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ0 s)
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (F n s)
      simp only [RingHom.comp_apply]
      rw [key m s z hz.symm, ← hy]
      have h2 := key n s z hz.symm
      rw [← hy, Ideal.Quotient.factor_mk] at h2
      simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
      exact NilpotentLifting.mk_sup_pow_eq_of_le dd I hle h2
    · simp [hFχ, Ideal.Quotient.factorPow]
    · simp [hFy, Ideal.Quotient.factorPow]
  let G : S →+* D := IsAdicComplete.liftRingHom dd F hcomp
  refine ⟨G, ?_, fun q => ?_, fun i => ?_⟩
  · ext s
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ0 s)
    show Ideal.Quotient.mk I (G s) = φ0 s
    rw [← hz, Ideal.Quotient.eq]
    have hmem : G s - z ∈ ⨅ m : ℕ, (I ⊔ dd ^ m) := by
      refine Ideal.mem_iInf.mpr fun m => ?_
      rw [← Ideal.Quotient.eq]
      have := key m s z hz.symm
      rw [← IsAdicComplete.mk_liftRingHom dd F hcomp m s, Ideal.Quotient.factor_mk] at this
      exact this
    rw [hcl] at hmem
    exact hmem
  · have := IsHausdorff.funext' dd (f := fun _ : Unit => G (T.χ q)) (g := fun _ => μ q)
      (fun n _ => by simp [G, IsAdicComplete.mk_liftRingHom, hFχ])
    exact congrFun this ()
  · have := IsHausdorff.funext' dd (f := fun _ : Unit => G (T.y i)) (g := fun _ => a i)
      (fun n _ => by simp [G, IsAdicComplete.mk_liftRingHom, hFy])
    exact congrFun this ()

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
