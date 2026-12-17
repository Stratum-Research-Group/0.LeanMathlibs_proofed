import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NoncompleteToricFPair
universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace AdicCompletionToricPair
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {R : Type w} [CommRing R] (cc : Ideal R)

noncomputable def quotientNatCastToAdicCompletion (N : ℕ) :
    R ⧸ Ideal.span {((N : ℕ) : R)} →+* AdicCompletion cc R ⧸ Ideal.span {((N : ℕ) : AdicCompletion cc R)} :=
  Ideal.quotientMap _ (algebraMap R (AdicCompletion cc R)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show algebraMap R _ (N : R) ∈ _
    rw [map_natCast]; exact Ideal.mem_span_singleton_self _)

theorem quotientNatCastToAdicCompletion_mk (N : ℕ) (r : R) :
    quotientNatCastToAdicCompletion cc N (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap R (AdicCompletion cc R) r) :=
  Ideal.quotientMap_mk

variable [IsNoetherianRing R]

theorem quotientNatCastToAdicCompletion_flat (N : ℕ) : (quotientNatCastToAdicCompletion cc N).Flat := by
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {((N : ℕ) : AdicCompletion cc R)})) =
      (RingHom.ker (Ideal.Quotient.mk (Ideal.span {((N : ℕ) : R)}))).map (algebraMap R (AdicCompletion cc R)) := by
    rw [Ideal.mk_ker, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨φ', hφ', hfl, -⟩ := FaceRetraction.exists_ringHom_comp_flat_formallyEtale_of_ker_eq_map (algebraMap R (AdicCompletion cc R)) _ Ideal.Quotient.mk_surjective _
    Ideal.Quotient.mk_surjective hker
  have e : φ' = quotientNatCastToAdicCompletion cc N := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun r => ?_)
    exact (RingHom.congr_fun hφ' r).trans (quotientNatCastToAdicCompletion_mk cc N r).symm
  rw [← e]
  exact hfl (RingHom.flat_algebraMap_iff.mpr inferInstance)

theorem eq_zero_of_natCast_mul_eq_zero_adicCompletion {p : ℕ} (hptf : ∀ s : R, (p : R) * s = 0 → s = 0) :
    ∀ s : AdicCompletion cc R, (p : AdicCompletion cc R) * s = 0 → s = 0 := by
  have hreg : IsSMulRegular R (p : R) := fun s t h => by
    have h' : (p : R) * s = (p : R) * t := h
    have : (p : R) * (s - t) = 0 := by rw [mul_sub, h', sub_self]
    exact sub_eq_zero.mp (hptf _ this)
  have h2 := FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat (A := AdicCompletion cc R) hreg
  rw [map_natCast] at h2
  intro s hs
  exact h2 (show (p : AdicCompletion cc R) • s = (p : AdicCompletion cc R) • 0 by
    rw [smul_eq_mul, smul_eq_mul, hs, mul_zero])

theorem isAdicComplete_span_natCast_adicCompletion {p : ℕ} (hpc : (p : R) ∈ cc) :
    IsAdicComplete (Ideal.span {(p : AdicCompletion cc R)}) (AdicCompletion cc R) := by
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  have hcS' := AdicCompletion.isAdicComplete_self cc hfg
  have hle : Ideal.span {(p : AdicCompletion cc R)} ≤ cc.map (algebraMap R (AdicCompletion cc R)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have := Ideal.mem_map_of_mem (algebraMap R (AdicCompletion cc R)) hpc
    simpa using this
  exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdicLimitCongruence.isAdicComplete_of_le_of_fg _ hcS' _ (Submodule.fg_span_singleton _) hle

theorem map_map_quotientNatCastToAdicCompletion (p : ℕ) : (cc.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : R)}))).map (quotientNatCastToAdicCompletion cc p) =
    (cc.map (algebraMap R (AdicCompletion cc R))).map (Ideal.Quotient.mk _) := by
  rw [quotientNatCastToAdicCompletion, Ideal.map_map, Ideal.map_map, Ideal.quotientMap_comp_mk]

theorem exists_sub_mem_map_pow (p : ℕ) (n : ℕ) (b' : AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)}) :
    ∃ b, b' - quotientNatCastToAdicCompletion cc p b ∈ ((cc.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : R)}))).map (quotientNatCastToAdicCompletion cc p)) ^ n := by
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  rw [map_map_quotientNatCastToAdicCompletion]
  obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective b'
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc R n s')
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  rw [quotientNatCastToAdicCompletion_mk, ← map_sub, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq cc hfg s' x hx.symm)

theorem mem_pow_of_map_mem_map_pow (p : ℕ) (n : ℕ) (b : R ⧸ Ideal.span {((p : ℕ) : R)})
    (hb : quotientNatCastToAdicCompletion cc p b ∈ ((cc.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : R)}))).map (quotientNatCastToAdicCompletion cc p)) ^ n) :
    b ∈ (cc.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : R)}))) ^ n := by
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  rw [map_map_quotientNatCastToAdicCompletion] at hb
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [quotientNatCastToAdicCompletion_mk, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hb
  obtain ⟨y, hy, hyx⟩ := hb
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hyx
  obtain ⟨z, hz⟩ := hyx
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc R n z)
  have hev : AdicCompletion.eval cc R n (algebraMap R (AdicCompletion cc R) x) = Submodule.Quotient.mk x := by
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]; simp
  have hιx : algebraMap R (AdicCompletion cc R) x = y - (p : R) • z := by
    rw [Algebra.smul_def, map_natCast]; linear_combination hz
  have h3 : (Submodule.Quotient.mk x : R ⧸ (cc ^ n • ⊤ : Submodule R R)) =
      Submodule.Quotient.mk (-((p : R) * w)) := by
    rw [← hev, hιx, map_sub, map_smul, FrobeniusIdealRefinement.eval_eq_zero_of_mem_map_pow cc hfg y hy, ← hw, zero_sub,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_neg]
    rfl
  rw [Submodule.Quotient.eq, sub_neg_eq_add, smul_eq_mul, Ideal.mul_top] at h3
  rw [← Ideal.map_pow]
  have e : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : R)}) x =
      Ideal.Quotient.mk (Ideal.span {((p : ℕ) : R)}) (x + (p : R) * w) := by
    rw [Ideal.Quotient.eq, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Ideal.mul_mem_right w _ (Ideal.mem_span_singleton_self _))
  rw [e]
  exact Ideal.mem_map_of_mem _ h3

theorem formallyEtale_and_frobenius_finite_mod_prime {p : ℕ} [Fact p.Prime] (hCN : AdicCompletionNoetherian.{w}) (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p)
    (hCR : AdicCompletionIsRelativelyPerfect.{w} p)
    (hF : ∃ F : R ⧸ Ideal.span {((p : ℕ) : R)} →+* R ⧸ Ideal.span {((p : ℕ) : R)}, (∀ x, F x = x ^ p) ∧ F.Finite) :
    (quotientNatCastToAdicCompletion cc p).FormallyEtale ∧
      ∃ F : AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)} →+*
        AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)}, (∀ x, F x = x ^ p) ∧ F.Finite := by
  rcases subsingleton_or_nontrivial (AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)}) with hs | hnt
  · exact ⟨formallyEtale_of_subsingleton _, ⟨RingHom.id _, fun _ => Subsingleton.elim _ _, RingHom.Finite.id _⟩⟩
  have hp : p.Prime := Fact.out
  have : CharP (AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)}) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _)
  have : Nontrivial (R ⧸ Ideal.span {((p : ℕ) : R)}) := ⟨⟨0, 1, fun h => by
    have := congrArg (quotientNatCastToAdicCompletion cc p) h
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩
  have : CharP (R ⧸ Ideal.span {((p : ℕ) : R)}) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _)
  have : IsNoetherianRing (AdicCompletion cc R) := hCN R cc
  letI := (quotientNatCastToAdicCompletion cc p).toAlgebra
  obtain ⟨F, hF1, hF2⟩ := hF
  have hFr : frobenius (R ⧸ Ideal.span {((p : ℕ) : R)}) p = F :=
    RingHom.ext fun x => (frobenius_def p x).trans (hF1 x).symm
  have hfin : (frobenius (R ⧸ Ideal.span {((p : ℕ) : R)}) p).Finite := hFr ▸ hF2
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  have hcomp : IsAdicComplete ((cc.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : R)}))).map
      (algebraMap (R ⧸ Ideal.span {((p : ℕ) : R)}) (AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)})))
      (AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)}) := by
    rw [show algebraMap (R ⧸ Ideal.span {((p : ℕ) : R)}) (AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)})
      = quotientNatCastToAdicCompletion cc p from rfl, map_map_quotientNatCastToAdicCompletion]
    exact FrobeniusIdealRefinement.isAdicComplete_map_quotient _ (AdicCompletion.isAdicComplete_self cc hfg) _
  have hRel := hCR _ _ (cc.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : R)}))) hfin hcomp (exists_sub_mem_map_pow cc p) (mem_pow_of_map_mem_map_pow cc p)
  have hflat : Module.Flat (R ⧸ Ideal.span {((p : ℕ) : R)})
      (AdicCompletion cc R ⧸ Ideal.span {((p : ℕ) : AdicCompletion cc R)}) :=
    RingHom.flat_algebraMap_iff.mp (quotientNatCastToAdicCompletion_flat cc p)
  have hfe := hRP _ _ (Or.inl hflat) hRel
  exact ⟨RingHom.formallyEtale_algebraMap.mpr hfe, ⟨frobenius _ p, fun x => frobenius_def p x, frobenius_finite_of_isRelativelyPerfect hfin hRel⟩⟩

theorem formallyEtale_mod_prime_pow {p : ℕ} (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w}) (h1 : (quotientNatCastToAdicCompletion cc p).FormallyEtale) (n : ℕ) (hn : 0 < n) :
    (quotientNatCastToAdicCompletion cc (p ^ n)).FormallyEtale := by
  letI := (quotientNatCastToAdicCompletion cc (p ^ n)).toAlgebra
  have hnil : IsNilpotent (Ideal.span {((p : ℕ) : R ⧸ Ideal.span {((p ^ n : ℕ) : R)})}) := by
    refine ⟨n, ?_⟩
    have h0 : ((p ^ n : ℕ) : R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : R)})), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.span_singleton_pow, ← Nat.cast_pow, h0]
    simp
  have hflat : Module.Flat (R ⧸ Ideal.span {((p ^ n : ℕ) : R)})
      (AdicCompletion cc R ⧸ Ideal.span {((p ^ n : ℕ) : AdicCompletion cc R)}) :=
    RingHom.flat_algebraMap_iff.mp (quotientNatCastToAdicCompletion_flat cc (p ^ n))
  have hq : ∀ I' : Ideal (R ⧸ Ideal.span {((p ^ n : ℕ) : R)}), I' = Ideal.span {((p : ℕ) : R ⧸ Ideal.span {((p ^ n : ℕ) : R)})} →
      Algebra.FormallyEtale ((R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) ⧸ I')
        ((AdicCompletion cc R ⧸ Ideal.span {((p ^ n : ℕ) : AdicCompletion cc R)}) ⧸
          I'.map (algebraMap (R ⧸ Ideal.span {((p ^ n : ℕ) : R)})
            (AdicCompletion cc R ⧸ Ideal.span {((p ^ n : ℕ) : AdicCompletion cc R)}))) := by
    rintro I' rfl
    have hI : (Ideal.span {((p : ℕ) : R ⧸ Ideal.span {((p ^ n : ℕ) : R)})}).map (algebraMap (R ⧸ Ideal.span {((p ^ n : ℕ) : R)})
        (AdicCompletion cc R ⧸ Ideal.span {((p ^ n : ℕ) : AdicCompletion cc R)})) =
        Ideal.span {((p : ℕ) : AdicCompletion cc R ⧸ Ideal.span {((p ^ n : ℕ) : AdicCompletion cc R)})} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    let eA := quotientPowQuotientEquiv R p n hn
    let eB := (Ideal.quotEquivOfEq hI).trans (quotientPowQuotientEquiv (AdicCompletion cc R) p n hn)
    have hg : algebraMap ((R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) ⧸ Ideal.span {((p : ℕ) : R ⧸ Ideal.span {((p ^ n : ℕ) : R)})})
        ((AdicCompletion cc R ⧸ Ideal.span {((p ^ n : ℕ) : AdicCompletion cc R)}) ⧸
          (Ideal.span {((p : ℕ) : R ⧸ Ideal.span {((p ^ n : ℕ) : R)})}).map (algebraMap (R ⧸ Ideal.span {((p ^ n : ℕ) : R)})
            (AdicCompletion cc R ⧸ Ideal.span {((p ^ n : ℕ) : AdicCompletion cc R)}))) =
        (eB.symm.toRingHom.comp (quotientNatCastToAdicCompletion cc p)).comp eA.toRingHom := by
      refine Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun r => ?_))
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, eA, quotientPowQuotientEquiv_mk, quotientNatCastToAdicCompletion_mk]
      rw [RingEquiv.eq_symm_apply]
      simp only [eB, RingEquiv.trans_apply]
      show quotientPowQuotientEquiv (AdicCompletion cc R) p n hn (Ideal.quotEquivOfEq hI
        (Ideal.Quotient.mk _ (quotientNatCastToAdicCompletion cc (p ^ n) (Ideal.Quotient.mk _ r)))) = _
      rw [Ideal.quotEquivOfEq_mk, quotientNatCastToAdicCompletion_mk, quotientPowQuotientEquiv_mk]
    rw [← RingHom.formallyEtale_algebraMap, hg]
    exact RingHom.FormallyEtale.comp (FaceRetraction.formallyEtale_of_bijective _ eA.bijective)
      (RingHom.FormallyEtale.comp h1 (FaceRetraction.formallyEtale_of_bijective _ eB.symm.bijective))
  have key := hFL (R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) (R ⧸ Ideal.span {((p ^ n : ℕ) : R)})
    (AdicCompletion cc R ⧸ Ideal.span {((p ^ n : ℕ) : AdicCompletion cc R)}) _ hnil (Module.Flat.self) hflat
    (hq _ (by rw [Algebra.algebraMap_self, Ideal.map_id]))
  exact RingHom.formallyEtale_algebraMap.mpr key

theorem isToricPolynomialCompatible_comp_adicCompletion {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (N : ℕ) (χ : Multiplicative Q →* R) (y : Fin c → R)
    (φ : ToricPolynomialRing (ZMod N) Q c →+* R ⧸ Ideal.span {((N : ℕ) : R)}) (h : IsToricPolynomialCompatible Q c N χ y φ) :
    IsToricPolynomialCompatible Q c N ((algebraMap R (AdicCompletion cc R) : R →* AdicCompletion cc R).comp χ)
      (fun i => algebraMap R (AdicCompletion cc R) (y i)) ((quotientNatCastToAdicCompletion cc N).comp φ) :=
  ⟨fun q => by rw [RingHom.comp_apply, h.1 q, quotientNatCastToAdicCompletion_mk]; rfl, fun i => by rw [RingHom.comp_apply, h.2 i, quotientNatCastToAdicCompletion_mk]⟩

end

noncomputable def adicCompletionToricFPair {p r c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {R : Type w} [CommRing R]
    (hCN : AdicCompletionNoetherian.{w}) (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p) (hCR : AdicCompletionIsRelativelyPerfect.{w} p)
    (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w}) (P : NoncompleteToricFPair p Q c R) (cc : Ideal R) (hpc : (p : R) ∈ cc) :
    ToricFPair p Q c (AdicCompletion cc R) :=
  haveI := P.noeth
  { toric := P.toric
    χ := (algebraMap R (AdicCompletion cc R) : R →* AdicCompletion cc R).comp P.χ
    y := fun i => algebraMap R (AdicCompletion cc R) (P.y i)
    noeth := hCN R cc
    ptf := eq_zero_of_natCast_mul_eq_zero_adicCompletion cc P.ptf
    complete := isAdicComplete_span_natCast_adicCompletion cc hpc
    ffin := (formallyEtale_and_frobenius_finite_mod_prime cc hCN hRP hCR P.ffin).2
    flat1 := by
      obtain ⟨φ, hc, hf⟩ := P.flat1
      exact ⟨(quotientNatCastToAdicCompletion cc p).comp φ, isToricPolynomialCompatible_comp_adicCompletion cc p P.χ P.y φ hc, RingHom.Flat.comp hf (quotientNatCastToAdicCompletion_flat cc p)⟩
    fe := fun n hn => by
      obtain ⟨φ, hc, hf⟩ := P.fe n hn
      exact ⟨(quotientNatCastToAdicCompletion cc (p ^ n)).comp φ, isToricPolynomialCompatible_comp_adicCompletion cc (p ^ n) P.χ P.y φ hc,
        RingHom.FormallyEtale.comp hf (formallyEtale_mod_prime_pow cc hFL (formallyEtale_and_frobenius_finite_mod_prime cc hCN hRP hCR P.ffin).1 n hn)⟩ }

theorem adicCompletionToricFPair_character {p r c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {R : Type w} [CommRing R]
    (hCN : AdicCompletionNoetherian.{w}) (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p) (hCR : AdicCompletionIsRelativelyPerfect.{w} p)
    (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w}) (P : NoncompleteToricFPair p Q c R) (cc : Ideal R) (hpc : (p : R) ∈ cc) (q : Multiplicative Q) :
    (adicCompletionToricFPair hCN hRP hCR hFL P cc hpc).χ q = algebraMap R (AdicCompletion cc R) (P.χ q) := rfl

theorem adicCompletionToricFPair_parameters {p r c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {R : Type w} [CommRing R]
    (hCN : AdicCompletionNoetherian.{w}) (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p) (hCR : AdicCompletionIsRelativelyPerfect.{w} p)
    (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w}) (P : NoncompleteToricFPair p Q c R) (cc : Ideal R) (hpc : (p : R) ∈ cc) (i : Fin c) :
    (adicCompletionToricFPair hCN hRP hCR hFL P cc hpc).y i = algebraMap R (AdicCompletion cc R) (P.y i) := rfl
end AdicCompletionToricPair
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
