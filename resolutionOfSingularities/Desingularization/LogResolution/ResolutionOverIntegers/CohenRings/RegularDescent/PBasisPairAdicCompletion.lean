import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RelativeFrobenius
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.AdicLimitCongruence
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.Localization.Away.Basic
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def AdicCompletionNoetherian : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R), IsNoetherianRing (AdicCompletion I R)

namespace FrobeniusIdealRefinement
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

variable {p : ℕ}

theorem isAdicComplete_map_quotient {T : Type*} [CommRing T] [IsNoetherianRing T] (I : Ideal T)
    (hI : IsAdicComplete I T) (K : Ideal T) : IsAdicComplete (I.map (Ideal.Quotient.mk K)) (T ⧸ K) := by
  have e : Ideal.Quotient.mk K = algebraMap T (T ⧸ K) := rfl
  rw [e, IsAdicComplete.map_algebraMap_iff]
  have hH : IsHausdorff I (T ⧸ K) := IsHausdorff.of_le_jacobson I (T ⧸ K) hI.le_jacobson
  have hP : IsPrecomplete I (T ⧸ K) := by
    rw [← AdicCompletion.of_surjective_iff]
    intro y
    obtain ⟨z, rfl⟩ := AdicCompletion.map_surjective I (Submodule.mkQ_surjective K) y
    obtain ⟨s, rfl⟩ := (AdicCompletion.of_surjective_iff (I := I) (M := T)).2 hI.toIsPrecomplete z
    exact ⟨K.mkQ s, (AdicCompletion.map_of _ _ _).symm⟩
  exact { hH, hP with }

theorem isSMulRegular_algebraMap_of_flat {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    {x : R} (hx : IsSMulRegular R x) : IsSMulRegular A (algebraMap R A x) :=
  hx.of_flat

section
variable {L : Type u} [CommRing L] (cc : Ideal L) (hfg : cc.FG)
include hfg

theorem sub_algebraMap_mem_of_eval_eq {n : ℕ} (s' : AdicCompletion cc L) (x : L)
    (hx : AdicCompletion.eval cc L n s' = Submodule.Quotient.mk x) :
    s' - algebraMap L (AdicCompletion cc L) x ∈ (cc.map (algebraMap L (AdicCompletion cc L))) ^ n := by
  have h1 : s' - algebraMap L (AdicCompletion cc L) x ∈ LinearMap.ker (AdicCompletion.eval cc L n) := by
    rw [LinearMap.mem_ker, map_sub, hx, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]
    simp
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval hfg, Ideal.smul_top_eq_map, Ideal.map_pow] at h1
  exact h1

theorem eval_eq_zero_of_mem_map_pow {n : ℕ} (y : AdicCompletion cc L)
    (hy : y ∈ (cc.map (algebraMap L (AdicCompletion cc L))) ^ n) : AdicCompletion.eval cc L n y = 0 := by
  have h1 : y ∈ (cc ^ n • ⊤ : Submodule L (AdicCompletion cc L)) := by
    rw [Ideal.smul_top_eq_map, Ideal.map_pow]; exact hy
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg] at h1
  exact h1

end

theorem isPBasis_quotient_adicCompletion_away (hp : p.Prime) {S : Type u} [CommRing S] [IsNoetherianRing S] {d : ℕ} {t : Fin d → S}
    (hB0 : IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i))) (h : S)
    (cc : Ideal (Localization.Away h))
    (hN : IsNoetherianRing (AdicCompletion cc (Localization.Away h))) :
    IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion cc (Localization.Away h))})
      (algebraMap (Localization.Away h) (AdicCompletion cc (Localization.Away h))
        (algebraMap S (Localization.Away h) (t i)))) := by
  set L := Localization.Away h
  set S' := AdicCompletion cc L
  set ι := algebraMap L S'
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  have hcS' : IsAdicComplete (cc.map ι) S' := AdicCompletion.isAdicComplete_self cc hfg
  set Kp : Ideal L := Ideal.span {(p : L)}
  set Kp' : Ideal S' := Ideal.span {(p : S')}
  have hKle : Kp ≤ Kp'.comap ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show ι (p : L) ∈ Kp'
    rw [map_natCast]; exact Ideal.mem_span_singleton_self _
  set f : L ⧸ Kp →+* S' ⧸ Kp' := Ideal.quotientMap Kp' ι hKle
  set K0 : Ideal S := Ideal.span {(p : S)}
  have hK0 : K0 ≤ Kp.comap (algebraMap S L) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show algebraMap S L (p : S) ∈ Kp
    rw [map_natCast]; exact Ideal.mem_span_singleton_self _
  set f0 : S ⧸ K0 →+* L ⧸ Kp := Ideal.quotientMap Kp (algebraMap S L) hK0
  have hB : IsPBasis p (fun i => Ideal.Quotient.mk Kp (algebraMap S L (t i))) := by
    have hunit : IsUnit (f0 (Ideal.Quotient.mk K0 h)) := by
      rw [Ideal.quotientMap_mk]
      exact (IsLocalization.Away.algebraMap_isUnit h).map _
    have hsurj : ∀ a' : L ⧸ Kp, ∃ a : S ⧸ K0, ∃ n : ℕ, a' * f0 (Ideal.Quotient.mk K0 h) ^ n = f0 a := by
      intro a'
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a'
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) x
      obtain ⟨n, hn⟩ := s.2
      refine ⟨Ideal.Quotient.mk K0 a, n, ?_⟩
      have e : x * algebraMap S L (h ^ n) = algebraMap S L a := by
        have hn' : h ^ n = (s : S) := hn
        rw [hn']; exact hs
      rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, ← map_pow, ← map_mul, ← map_pow, e]
    have hker : ∀ a : S ⧸ K0, f0 a = 0 → ∃ m : ℕ, Ideal.Quotient.mk K0 h ^ m * a = 0 := by
      intro a' ha
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
      obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp ha
      obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) x
      obtain ⟨n, hn⟩ := s.2
      have e : algebraMap S L (a * h ^ n) = algebraMap S L (b * p) := by
        have hs' : x * algebraMap S L (h ^ n) = algebraMap S L b := by
          have hn' : h ^ n = (s : S) := hn
          rw [hn']; exact hs
        rw [map_mul, map_mul, ← hx, map_natCast, ← hs']; ring
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers h) L).mp e
      obtain ⟨k, hk⟩ := c.2
      refine ⟨k + n, ?_⟩
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      refine ⟨h ^ k * b, ?_⟩
      rw [← hk] at hc
      rw [pow_add]
      linear_combination (-1 : S) * hc
    have := isPBasis_map_localization hp.pos hB0 f0 (Ideal.Quotient.mk K0 h) hunit hsurj hker
    simpa only [f0, Ideal.quotientMap_mk] using this
  have hBp : ((p : ℕ) : L ⧸ Kp) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Kp), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hB'p : ((p : ℕ) : S' ⧸ Kp') = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Kp'), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hJmap : (cc.map (Ideal.Quotient.mk Kp)).map f = (cc.map ι).map (Ideal.Quotient.mk Kp') := by
    rw [Ideal.map_map, Ideal.map_map, Ideal.quotientMap_comp_mk]
  have hcB' := isAdicComplete_map_quotient _ hcS' Kp'
  rw [← hJmap] at hcB'
  have hlev := isPBasis_map_of_isAdicComplete hp hBp hB'p hB f (cc.map (Ideal.Quotient.mk Kp)) (hfg.map _) hcB' ?_ ?_
  · simpa only [f, Ideal.quotientMap_mk] using hlev
  · rw [hJmap]
    intro n b'
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective b'
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc L n s')
    refine ⟨Ideal.Quotient.mk Kp x, ?_⟩
    rw [Ideal.quotientMap_mk, ← map_sub, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (sub_algebraMap_mem_of_eval_eq cc hfg s' x hx.symm)
  · rw [hJmap]
    intro n b hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.quotientMap_mk, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hb
    obtain ⟨y, hy, hyx⟩ := hb
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hyx
    obtain ⟨z, hz⟩ := hyx
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc L n z)
    have hev : AdicCompletion.eval cc L n (ι x) = Submodule.Quotient.mk x := by
      show AdicCompletion.eval cc L n (algebraMap L (AdicCompletion cc L) x) = _
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]; simp; rfl
    have hιx : ι x = y - (p : L) • z := by
      rw [Algebra.smul_def, map_natCast]; linear_combination hz
    have h3 : (Submodule.Quotient.mk x : L ⧸ (cc ^ n • ⊤ : Submodule L L)) =
        Submodule.Quotient.mk (-((p : L) * w)) := by
      rw [← hev, hιx, map_sub, map_smul, eval_eq_zero_of_mem_map_pow cc hfg y hy, ← hw, zero_sub,
        ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_neg]
      rfl
    rw [Submodule.Quotient.eq, sub_neg_eq_add, smul_eq_mul, Ideal.mul_top] at h3
    rw [← Ideal.map_pow]
    have e : Ideal.Quotient.mk Kp x = Ideal.Quotient.mk Kp (x + (p : L) * w) := by
      rw [Ideal.Quotient.eq, sub_add_cancel_left]
      exact Kp.neg_mem (Kp.mul_mem_right w (Ideal.mem_span_singleton_self _))
    rw [e]
    exact Ideal.mem_map_of_mem _ h3

theorem isPBasisPair_adicCompletion_away (hp : p.Prime) (hCN : AdicCompletionNoetherian.{u}) {S : Type u} [CommRing S]
    [IsNoetherianRing S] {d : ℕ} {t : Fin d → S} (hF : IsPBasisPair p t) (h : S)
    (cc : Ideal (Localization.Away h)) (hpc : (p : Localization.Away h) ∈ cc) :
    IsPBasisPair p (fun i => algebraMap (Localization.Away h) (AdicCompletion cc (Localization.Away h))
      (algebraMap S (Localization.Away h) (t i))) ∧
    IsNoetherianRing (AdicCompletion cc (Localization.Away h)) := by
  have hN : IsNoetherianRing (AdicCompletion cc (Localization.Away h)) := hCN _ cc
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  have hcS' := AdicCompletion.isAdicComplete_self cc hfg
  have hF' : IsSMulRegular S (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S ∧
      IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i)) := hF
  refine ⟨?_, hN⟩
  show IsSMulRegular _ _ ∧ IsAdicComplete _ _ ∧ IsPBasis _ _
  refine ⟨?_, ?_, ?_⟩
  · have h1 := isSMulRegular_algebraMap_of_flat (A := Localization.Away h) hF'.1
    have h2 := isSMulRegular_algebraMap_of_flat (A := AdicCompletion cc (Localization.Away h)) h1
    simpa using h2
  · have hle : Ideal.span {(p : AdicCompletion cc (Localization.Away h))} ≤
        cc.map (algebraMap (Localization.Away h) (AdicCompletion cc (Localization.Away h))) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have := Ideal.mem_map_of_mem (algebraMap (Localization.Away h) (AdicCompletion cc (Localization.Away h))) hpc
      simpa using this
    exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdicLimitCongruence.isAdicComplete_of_le_of_fg _ hcS' _ (Submodule.fg_span_singleton _) hle
  · exact isPBasis_quotient_adicCompletion_away hp hF'.2.2 h cc hN

noncomputable def refinementIdeal {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (h : S) :
    Ideal (Localization.Away h) :=
  Ideal.span {(p : Localization.Away h), algebraMap S (Localization.Away h) C.monomial}

noncomputable def refine (hp : p.Prime) (hCN : AdicCompletionNoetherian.{u}) {n : ℕ} {S : Type u} [CommRing S]
    (C : StrictLogChart p n S) (h : S) : StrictLogChart p n (AdicCompletion (refinementIdeal C h) (Localization.Away h)) :=
  have : IsNoetherianRing S := C.noeth
  have hpc : (p : Localization.Away h) ∈ refinementIdeal C h := Ideal.subset_span (Set.mem_insert _ _)
  have H := isPBasisPair_adicCompletion_away hp hCN C.fpair h (refinementIdeal C h) hpc
  { xs := C.xs
    xs_ne := C.xs_ne
    τ := (algebraMap (Localization.Away h) (AdicCompletion (refinementIdeal C h) (Localization.Away h))).comp
      ((algebraMap S (Localization.Away h)).comp C.τ)
    fpair := H.1
    noeth := H.2
    α := C.α
    α_pos := C.α_pos
    α_zero := C.α_zero
    g := algebraMap (Localization.Away h) (AdicCompletion (refinementIdeal C h) (Localization.Away h))
      (algebraMap S (Localization.Away h) C.g)
    complete := by
      have hfg : (refinementIdeal C h).FG := Ideal.fg_of_isNoetherianRing _
      have hc := AdicCompletion.isAdicComplete_self (refinementIdeal C h) hfg
      have e : (refinementIdeal C h).map (algebraMap (Localization.Away h) (AdicCompletion (refinementIdeal C h) (Localization.Away h))) =
          Ideal.span {(p : AdicCompletion (refinementIdeal C h) (Localization.Away h)),
            ∏ i, ((algebraMap (Localization.Away h) (AdicCompletion (refinementIdeal C h) (Localization.Away h))).comp
              ((algebraMap S (Localization.Away h)).comp C.τ)) (MvPolynomial.X i) ^ C.α i} := by
        show (Ideal.span {(p : Localization.Away h), algebraMap S (Localization.Away h) C.monomial}).map
          (algebraMap (Localization.Away h) (AdicCompletion (refinementIdeal C h) (Localization.Away h))) = _
        rw [Ideal.map_span, Set.image_pair, map_natCast]
        congr 3
        simp only [StrictLogChart.monomial, StrictLogChart.coord, map_prod, map_pow, RingHom.comp_apply]
      rw [← e]; exact hc }

end FrobeniusIdealRefinement
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
