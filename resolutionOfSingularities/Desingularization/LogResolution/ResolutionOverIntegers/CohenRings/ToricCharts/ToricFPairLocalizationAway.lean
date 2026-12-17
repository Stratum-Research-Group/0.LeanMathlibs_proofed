import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicCompletionToricFPair
universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace AdicCompletionToricPair
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

def toNoncompleteToricFPair {S : Type w} [CommRing S] (T : ToricFPair p Q c S) : NoncompleteToricFPair p Q c S :=
  ⟨T.toric, T.χ, T.y, T.noeth, T.ptf, T.ffin, T.flat1, T.fe⟩

section
variable {A B : Type*} [CommRing A] [CommRing B]

noncomputable def quotientNatCastMap (f : A →+* B) (N : ℕ) : A ⧸ Ideal.span {((N : ℕ) : A)} →+* B ⧸ Ideal.span {((N : ℕ) : B)} :=
  Ideal.quotientMap _ f (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show f (N : A) ∈ Ideal.span {((N : ℕ) : B)}
    rw [map_natCast]; exact Ideal.mem_span_singleton_self _)

theorem quotientNatCastMap_mk (f : A →+* B) (N : ℕ) (a : A) : quotientNatCastMap f N (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) :=
  Ideal.quotientMap_mk

theorem flat_and_formallyEtale_quotientNatCastMap (f : A →+* B) (N : ℕ) : (f.Flat → (quotientNatCastMap f N).Flat) ∧ (f.FormallyEtale → (quotientNatCastMap f N).FormallyEtale) := by
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {((N : ℕ) : B)})) =
      (RingHom.ker (Ideal.Quotient.mk (Ideal.span {((N : ℕ) : A)}))).map f := by
    rw [Ideal.mk_ker, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨φ', hφ', hfl, hfe⟩ := FaceRetraction.exists_ringHom_comp_flat_formallyEtale_of_ker_eq_map f _ Ideal.Quotient.mk_surjective _ Ideal.Quotient.mk_surjective hker
  have e : φ' = quotientNatCastMap f N :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun a => (RingHom.congr_fun hφ' a).trans (quotientNatCastMap_mk f N a).symm)
  rw [← e]
  exact ⟨hfl, hfe⟩

theorem isToricPolynomialCompatible_comp (f : A →+* B) (N : ℕ) (χ : Multiplicative Q →* A) (y : Fin c → A)
    (φ : ToricPolynomialRing (ZMod N) Q c →+* A ⧸ Ideal.span {((N : ℕ) : A)}) (h : IsToricPolynomialCompatible Q c N χ y φ) :
    IsToricPolynomialCompatible Q c N ((f : A →* B).comp χ) (fun i => f (y i)) ((quotientNatCastMap f N).comp φ) :=
  ⟨fun q => by rw [RingHom.comp_apply, h.1 q, quotientNatCastMap_mk]; rfl, fun i => by rw [RingHom.comp_apply, h.2 i, quotientNatCastMap_mk]⟩

theorem eq_zero_of_natCast_mul_eq_zero_of_flat (f : A →+* B) (hf : f.Flat) (hptf : ∀ s : A, (p : A) * s = 0 → s = 0) :
    ∀ s : B, (p : B) * s = 0 → s = 0 := by
  algebraize [f]
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp hf
  have hreg : IsSMulRegular A (p : A) := fun s t h => by
    have h' : (p : A) * s = (p : A) * t := h
    have : (p : A) * (s - t) = 0 := by rw [mul_sub, h', sub_self]
    exact sub_eq_zero.mp (hptf _ this)
  have h2 := FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat (A := B) hreg
  rw [map_natCast] at h2
  intro s hs
  exact h2 (show (p : B) • s = (p : B) • 0 by rw [smul_eq_mul, smul_eq_mul, hs, mul_zero])

theorem frobenius_finite_of_eq_mul_pow [Fact p.Prime] {B0 C0 : Type*} [CommRing B0] [CommRing C0] (hC : (p : C0) = 0) (g : B0 →+* C0)
    (hgen : ∀ z : C0, ∃ x u, z = g x * u ^ p) (hA : ∃ F : B0 →+* B0, (∀ x, F x = x ^ p) ∧ F.Finite) :
    ∃ F : C0 →+* C0, (∀ x, F x = x ^ p) ∧ F.Finite := by
  classical
  rcases subsingleton_or_nontrivial C0 with hs | hnt
  · exact ⟨RingHom.id _, fun _ => Subsingleton.elim _ _, RingHom.Finite.id _⟩
  have hp : p.Prime := Fact.out
  have : CharP C0 p := (CharP.charP_iff_prime_eq_zero hp).mpr hC
  obtain ⟨F, hF1, hF2⟩ := hA
  obtain ⟨s, hs⟩ := ToricCompletedBaseChange.exists_finset_mem_frobeniusSpan_of_finite F hF2
  refine ⟨frobenius C0 p, fun x => frobenius_def p x, ToricCompletedBaseChange.finite_of_forall_mem_frobeniusSpan (frobenius C0 p) (s.image g) fun z => ?_⟩
  have hmap : ∀ a : B0, g a ∈ ToricCompletedBaseChange.frobeniusSpan (frobenius C0 p) ((s.image g : Finset C0) : Set C0) := by
    intro a
    refine AddSubmonoid.closure_induction (motive := fun a _ => g a ∈ ToricCompletedBaseChange.frobeniusSpan (frobenius C0 p) _) ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy) (hs a)
    rintro _ ⟨α, t, ht, rfl⟩
    have e : g (F α * t) = frobenius C0 p (g α) * g t := by rw [map_mul, hF1, map_pow, frobenius_def]
    rw [e]
    exact AddSubmonoid.subset_closure ⟨g α, g t, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 ht)), rfl⟩
  obtain ⟨x, u, rfl⟩ := hgen z
  rw [mul_comm, show u ^ p = frobenius C0 p u from (frobenius_def p u).symm]
  exact ToricCompletedBaseChange.mul_mem_frobeniusSpan _ _ _ _ (hmap x)

end

section
variable {S : Type w} [CommRing S]

theorem natCast_quotient_span_natCast_eq_zero (X : Type*) [CommRing X] (N : ℕ) : ((N : ℕ) : X ⧸ Ideal.span {((N : ℕ) : X)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((N : ℕ) : X)})), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem localization_away_quotient_eq_mul_pow [Fact p.Prime] (h : S) (z : Localization.Away h ⧸ Ideal.span {((p : ℕ) : Localization.Away h)}) :
    ∃ x u, z = quotientNatCastMap (algebraMap S (Localization.Away h)) p x * u ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) w
  obtain ⟨U, hU⟩ := IsLocalization.map_units (Localization.Away h) s
  refine ⟨Ideal.Quotient.mk _ (a * (s : S) ^ (p - 1)), Ideal.Quotient.mk _ (↑U⁻¹ : Localization.Away h), ?_⟩
  rw [quotientNatCastMap_mk, ← map_pow, ← map_mul]
  congr 1
  have h1 : (U : Localization.Away h) * ↑U⁻¹ = 1 := U.mul_inv
  have hs' : w * algebraMap S (Localization.Away h) (s : S) = algebraMap S (Localization.Away h) a := hs
  rw [map_mul, map_pow, ← hs', ← hU, mul_assoc w, ← pow_succ', Nat.sub_add_cancel hp.one_le, mul_assoc, ← mul_pow,
    h1, one_pow, mul_one]

noncomputable def localizationAway [Fact p.Prime] (T : ToricFPair p Q c S) (h : S) : NoncompleteToricFPair p Q c (Localization.Away h) :=
  have hflat : (algebraMap S (Localization.Away h)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers h))
  have hfe : (algebraMap S (Localization.Away h)).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization (Submonoid.powers h))
  { toric := T.toric
    χ := (algebraMap S (Localization.Away h) : S →* Localization.Away h).comp T.χ
    y := fun i => algebraMap S (Localization.Away h) (T.y i)
    noeth := IsLocalization.isNoetherianRing (Submonoid.powers h) _ T.noeth
    ptf := eq_zero_of_natCast_mul_eq_zero_of_flat _ hflat T.ptf
    ffin := frobenius_finite_of_eq_mul_pow (natCast_quotient_span_natCast_eq_zero _ p) (quotientNatCastMap (algebraMap S (Localization.Away h)) p) (localization_away_quotient_eq_mul_pow h) T.ffin
    flat1 := by
      obtain ⟨φ, hc, hf⟩ := T.flat1
      exact ⟨(quotientNatCastMap _ p).comp φ, isToricPolynomialCompatible_comp _ p T.χ T.y φ hc, RingHom.Flat.comp hf ((flat_and_formallyEtale_quotientNatCastMap _ p).1 hflat)⟩
    fe := fun n hn => by
      obtain ⟨φ, hc, hf⟩ := T.fe n hn
      exact ⟨(quotientNatCastMap _ (p ^ n)).comp φ, isToricPolynomialCompatible_comp _ (p ^ n) T.χ T.y φ hc,
        RingHom.FormallyEtale.comp hf ((flat_and_formallyEtale_quotientNatCastMap _ (p ^ n)).2 hfe)⟩ }

end
end AdicCompletionToricPair

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicCompletionToricPair

theorem exists_toricFPair_adicCompletion_localizationAway {p r c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]
    (hCN : AdicCompletionNoetherian.{w}) (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p) (hCR : AdicCompletionIsRelativelyPerfect.{w} p)
    (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w}) (T : ToricFPair p Q c S) (h : S) (cc : Ideal (Localization.Away h))
    (hpc : (p : Localization.Away h) ∈ cc) :
    ∃ T' : ToricFPair p Q c (AdicCompletion cc (Localization.Away h)),
      (∀ q, T'.χ q = algebraMap (Localization.Away h) (AdicCompletion cc (Localization.Away h))
        (algebraMap S (Localization.Away h) (T.χ q))) ∧
      ∀ i, T'.y i = algebraMap (Localization.Away h) (AdicCompletion cc (Localization.Away h))
        (algebraMap S (Localization.Away h) (T.y i)) :=
  ⟨adicCompletionToricFPair hCN hRP hCR hFL (localizationAway T h) cc hpc, fun _ => rfl, fun _ => rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
