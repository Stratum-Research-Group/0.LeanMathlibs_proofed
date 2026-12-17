import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPolynomialModNat
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Etale.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction
universe w

namespace FaceComplementIdeal
theorem isDomain_uLiftInt : IsDomain ULiftInt.{w} :=
  Function.Injective.isDomain (ULift.ringEquiv.{0, w} (R := ℤ)).toRingHom (ULift.ringEquiv.{0, w} (R := ℤ)).injective
theorem isNoetherianRing_uLiftInt : IsNoetherianRing ULiftInt.{w} :=
  isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv.{0, w} (R := ℤ)).symm
theorem uLiftInt_span_natCast_isMaximal (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {((p : ℕ) : ULiftInt.{w})}).IsMaximal := by
  have h := Int.ideal_span_isMaximal_of_prime p
  have h2 := Ideal.map_isMaximal_of_equiv (ULift.ringEquiv.{0, w} (R := ℤ)).symm (p := Ideal.span {(p : ℤ)})
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h2
theorem uLiftInt_natCast_ne_zero (p : ℕ) [hp : Fact p.Prime] : ((p : ℕ) : ULiftInt.{w}) ≠ 0 := by
  intro h
  have h2 := congrArg (ULift.ringEquiv.{0, w} (R := ℤ)) h
  rw [map_natCast, map_zero] at h2
  exact hp.out.ne_zero (by exact_mod_cast h2)
variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
theorem const_natCast (T' : Type w) [CommRing T'] [Algebra (AddMonoidAlgebra ULiftInt.{w} Q) T'] (n : ℕ) :
    const ULiftInt.{w} Q T' (n : ULiftInt.{w}) = (n : T') := by
  rw [const, ← AddMonoidAlgebra.natCast_def, map_natCast]
theorem monomialIdeal_map_algebraMap {k : Type w} [CommRing k] (T1 T2 : Type w) [CommRing T1] [CommRing T2]
    [Algebra (AddMonoidAlgebra k Q) T1] [Algebra (AddMonoidAlgebra k Q) T2] [Algebra T1 T2]
    [IsScalarTower (AddMonoidAlgebra k Q) T1 T2] (E : Set (Fin r → ℤ)) :
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q T1 E).map (algebraMap T1 T2) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q T2 E := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal, Ideal.map_span]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, by simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, ← IsScalarTower.algebraMap_apply]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, by simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, ← IsScalarTower.algebraMap_apply]⟩
theorem mem_map_atPrime_of_mul_mem_map {S : Type w} [CommRing S] (z : Ideal S) [z.IsPrime] (I : Ideal S) (a : S)
    (h : ∀ s : S, a * s ∈ I → s ∈ I) (x : Localization.AtPrime z) :
    algebraMap S _ a * x ∈ I.map (algebraMap S (Localization.AtPrime z)) →
      x ∈ I.map (algebraMap S (Localization.AtPrime z)) := by
  obtain ⟨s, t, rfl⟩ := IsLocalization.mk'_surjective z.primeCompl x
  rw [← IsLocalization.mk'_one (M := z.primeCompl) (Localization.AtPrime z) a, ← IsLocalization.mk'_mul, one_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff, IsLocalization.mk'_mem_map_algebraMap_iff]
  rintro ⟨u, hu, hI⟩
  exact ⟨u, hu, h _ (by rwa [mul_left_comm])⟩
end FaceComplementIdeal

namespace FaceComplementIdeal
section
variable {p r c : ℕ} [hp : Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]
theorem exists_toricPolynomialRing_hom_flat_formallyEtale (T : ToricFPair p Q c S) :
    ∃ φ : ToricPolynomialRing (ZMod p) Q c →+* S ⧸ Ideal.span {((p : ℕ) : S)},
      IsToricPolynomialCompatible Q c p T.χ T.y φ ∧ φ.Flat ∧ φ.FormallyEtale := by
  obtain ⟨φ, hc, hfl⟩ := T.flat1
  have h : ∃ φ : ToricPolynomialRing (ZMod p) Q c →+* S ⧸ Ideal.span {((p : ℕ) : S)},
      IsToricPolynomialCompatible Q c p T.χ T.y φ ∧ φ.FormallyEtale := by
    have h1 := T.fe 1 one_pos
    rwa [pow_one] at h1
  obtain ⟨φ', hc', hfe⟩ := h
  have : φ = φ' := ToricPolynomialNilpotentLift.zmod_toricPolynomialRing_ringHom_ext p φ φ' (fun q => by rw [hc.1, hc'.1]) (fun i => by rw [hc.2, hc'.2])
  exact ⟨φ, hc, hfl, this ▸ hfe⟩
theorem monomial_eq_character (T : ToricFPair p Q c S) (q : Q) :
    letI := algebraMonoidAlgebra T
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{w} Q S q = T.χ (Multiplicative.ofAdd q) := algebraMonoidAlgebra_single T q
theorem isDomain_localization_quotient_faceComplementIdeal (hE : RegularOfFlatFormallyEtaleOverRegular.{0, w}) (T : ToricFPair p Q c S) (z : Ideal S) [z.IsPrime] (hpz : (p : S) ∈ z) :
    letI := algebraMonoidAlgebra T
    IsDomain (LocalizationAt z ⧸ (Ideal.span {const ULiftInt Q (LocalizationAt z) ((p : ℕ) : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z))) := by
  letI := algebraMonoidAlgebra T
  haveI := T.noeth
  set F := unitFaceSubmonoid ULiftInt.{w} Q S z with hFdef
  have hF : IsFace Q F := isFace_unitFaceSubmonoid ULiftInt.{w} Q S z
  set JS := primeMonomialIdeal ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) S (nonUnitExponents ULiftInt Q S z) with hJS
  have hJz : JS ≤ z := by
    refine sup_le ?_ (monomialIdeal_nonUnitExponents_le z)
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, const_natCast]
    exact hpz
  haveI hzb := isPrime_map_quotient_mk z JS hJz
  set zb := z.map (Ideal.Quotient.mk JS) with hzbdef
  obtain ⟨φ, hc, hfl, hfe⟩ := exists_toricPolynomialRing_hom_flat_formallyEtale T
  set IM := primeMonomialIdeal (ZMod p) Q (0 : ZMod p) (ToricPolynomialRing (ZMod p) Q c) ((Q : Set (Fin r → ℤ)) \ F) with hIM
  let Aq := ToricPolynomialRing (ZMod p) Q c ⧸ IM
  let Bq := (S ⧸ Ideal.span {((p : ℕ) : S)}) ⧸ IM.map φ
  let φq : Aq →+* Bq := Ideal.quotientMap (IM.map φ) φ Ideal.le_comap_map
  letI : Algebra Aq Bq := φq.toAlgebra
  have hflq : Module.Flat Aq Bq := by rw [← RingHom.flat_algebraMap_iff]; exact flat_quotientMap_map φ IM hfl
  have hfeq : Algebra.FormallyEtale Aq Bq := by rw [← RingHom.formallyEtale_algebraMap]; exact formallyEtale_quotientMap_map φ IM hfe
  have hIMmap : IM.map φ = (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q S (nonUnitExponents ULiftInt Q S z)).map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)})) := by
    rw [hIM, primeMonomialIdeal, Ideal.map_sup, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal, Ideal.map_span, Ideal.map_span, Ideal.map_span, Set.image_singleton]
    have h0 : φ (const (ZMod p) Q (ToricPolynomialRing (ZMod p) Q c) 0) = 0 := by simp [const]
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
    congr 1
    ext t
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨_, ⟨q, hq, rfl⟩, by rw [monomial_eq_character T q]; exact (hc.1 q).symm⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨_, ⟨q, hq, rfl⟩, by rw [monomial_eq_character T q]; exact hc.1 q⟩
  have hsup : Ideal.span {((p : ℕ) : S)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q S (nonUnitExponents ULiftInt Q S z) = JS := by
    rw [hJS, primeMonomialIdeal, const_natCast]
  let eB : Bq ≃+* S ⧸ JS := ((Ideal.quotEquivOfEq hIMmap).trans (DoubleQuot.quotQuotEquivQuotSup _ _)).trans
    (Ideal.quotEquivOfEq hsup)
  have heB : ∀ s : S, eB (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk JS s := fun s => rfl
  have hval : ∀ q : Q, eB (algebraMap Aq Bq (Ideal.Quotient.mk IM (toricMonomial (ZMod p) Q c q))) =
      Ideal.Quotient.mk JS (T.χ (Multiplicative.ofAdd q)) := by
    intro q
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk, hc.1 q, heB]
  haveI hzq : (zb.map eB.symm).IsPrime := Ideal.map_isPrime_of_equiv eB.symm
  set zq := zb.map eB.symm with hzqdef
  have hmemzq : ∀ b : Bq, b ∈ zq ↔ eB b ∈ zb := by
    intro b
    rw [hzqdef, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [RingEquiv.apply_symm_apply]
    · intro h
      exact ⟨eB b, h, eB.symm_apply_apply b⟩
  set wb := zq.comap (algebraMap Aq Bq) with hwbdef
  have hmono : ∀ q : Q, (q : Fin r → ℤ) ∈ F → Ideal.Quotient.mk IM (toricMonomial (ZMod p) Q c q) ∉ wb := by
    intro q hqF hq
    rw [hwbdef, Ideal.mem_comap, hmemzq, hval, mk_mem_map_quotient_mk_iff z JS hJz] at hq
    obtain ⟨hqQ, hn⟩ := hqF
    apply hn
    rw [monomial_eq_character T]
    exact hq
  have H1 : ∀ (w' : Ideal Aq) [w'.IsPrime], w' ≤ wb → IsRegularLocalRing (Localization.AtPrime w') := by
    intro w' _ hw'
    haveI : (Ideal.span {(0 : ZMod p)}).IsMaximal := by
      rw [Ideal.span_singleton_eq_bot.mpr rfl]; exact Ideal.bot_isMaximal
    let _ : Field (ZMod p ⧸ Ideal.span {(0 : ZMod p)}) := Ideal.Quotient.field _
    set e := quotientFaceEquiv (ZMod p) Q (0 : ZMod p) c F hF
    apply isRegularLocalRing_of_ringEquiv e w'
    apply monomialFreeLocalizationRegular (ZMod p ⧸ Ideal.span {(0 : ZMod p)}) F c (fg_of_isFace T.toric.1 hF)
    intro m hm
    have hmQ : (m : Fin r → ℤ) ∈ Q := hF.1 m.2
    have he : MvPolynomial.C (AddMonoidAlgebra.single m 1) =
        e (Ideal.Quotient.mk IM (MvPolynomial.C (AddMonoidAlgebra.single ⟨m, hmQ⟩ 1))) := by
      rw [quotientFaceEquiv_mk, facePolyProjection, MvPolynomial.map_C, faceProjection_single, dif_pos m.2, map_one]
    rw [he, Ideal.mem_map_of_equiv] at hm
    obtain ⟨y, hy, hye⟩ := hm
    rw [e.injective hye] at hy
    exact hmono ⟨m, hmQ⟩ m.2 (hw' hy)
  haveI : IsNoetherianRing (ToricPolynomialRing (ZMod p) Q c) := isNoetherianRing_toricPolynomialRing (ZMod p) Q c T.toric.1
  let A := Localization.AtPrime wb
  haveI hAn : IsNoetherianRing A := IsLocalization.isNoetherianRing wb.primeCompl A inferInstance
  have hAreg : ∀ (P : Ideal A) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P) := by
    intro P _
    have h1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization wb.primeCompl
      (Localization.AtPrime P) P
    have hle : P.comap (algebraMap Aq A) ≤ wb := by
      intro x hx
      by_contra hn
      exact ((IsLocalization.isPrime_iff_isPrime_disjoint wb.primeCompl A P).mp ‹_›).2.le_bot ⟨hn, hx⟩
    have h2 := H1 (P.comap (algebraMap Aq A)) hle
    exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (P.comap (algebraMap Aq A)).primeCompl
      (Localization.AtPrime (P.comap (algebraMap Aq A))) (Localization.AtPrime P)).toRingEquiv
  let B := Localization (Algebra.algebraMapSubmonoid Bq wb.primeCompl)
  haveI hBn : IsNoetherianRing B :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid Bq wb.primeCompl) B inferInstance
  haveI : Module.Flat Aq B := Module.Flat.trans Aq Bq B
  have hBfl : Module.Flat A B := (Module.flat_iff_of_isLocalization A wb.primeCompl B).mpr inferInstance
  haveI : IsLocalization (Submonoid.map (algebraMap Aq Bq) wb.primeCompl) B :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid Bq wb.primeCompl) B)
  have hBfe : Algebra.FormallyEtale A B :=
    Algebra.FormallyEtale.localization_map (R := Aq) (S := Bq) (Rₘ := A) (Sₘ := B) wb.primeCompl
  have hBreg := hE A B hAreg hBfl hBfe
  have hdis : Disjoint ((Algebra.algebraMapSubmonoid Bq wb.primeCompl : Submonoid Bq) : Set Bq) zq := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hz
    exact ha hz
  have hregq : IsRegularLocalRing (Localization.AtPrime zq) := by
    apply isRegularLocalRing_atPrime_of_isLocalization_map (Algebra.algebraMapSubmonoid Bq wb.primeCompl) (S := B) zq hdis
    haveI := IsLocalization.isPrime_of_isPrime_disjoint (Algebra.algebraMapSubmonoid Bq wb.primeCompl) B zq ‹_› hdis
    exact hBreg _
  have hregzb : IsRegularLocalRing (Localization.AtPrime zb) := isRegularLocalRing_of_ringEquiv eB.symm zb hregq
  have hreg3 := isRegularLocalRing_localization_quotient z JS hJz hregzb
  rw [hJS, map_primeMonomialIdeal ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) S (LocalizationAt z)] at hreg3
  exact @Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain _ _ hreg3
end
end FaceComplementIdeal

namespace FaceComplementIdeal
variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]
theorem faceComplementIdeal_eq (T : ToricFPair p Q c S) (z : Ideal S) [z.IsPrime] :
    letI := algebraMonoidAlgebra T
    faceComplementIdeal T (unitFaceSubmonoid ULiftInt.{w} Q S z) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q S (nonUnitExponents ULiftInt Q S z) := by
  letI := algebraMonoidAlgebra T
  rw [faceComplementIdeal, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal]
  congr 1
  ext s
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, ⟨q.2, hq⟩, (algebraMonoidAlgebra_single T q).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq.2, algebraMonoidAlgebra_single T q⟩
end FaceComplementIdeal

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceComplementIdeal in
theorem flatToricBoundaryHypothesesOfToricChart_of_flat_regular (hL : FlatOfFlatModRegularElement.{w}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, w}) : FlatToricBoundaryHypothesesOfToricChart.{w} := by
  intro p _ r c Q S _ T z _ h
  letI := algebraMonoidAlgebra T.toToricFPair
  have hαn : ((T.α : Q) : Fin r → ℤ) ∈ nonUnitExponents ULiftInt.{w} Q S z := by
    refine ⟨T.α.2, fun ⟨_, hn⟩ => hn ?_⟩
    rw [monomial_eq_character T.toToricFPair]
    exact h.αz
  have hnzd : ∀ s : S, (p : S) * s ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q S (nonUnitExponents ULiftInt Q S z) → s ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q S (nonUnitExponents ULiftInt Q S z) := by
    have hptf := eq_zero_of_natCast_mul_eq_zero_quotient_face (Fact.out : p.Prime).ne_zero (toricFPairFlatOverMonoidAlgebra hL) T.toToricFPair (isFace_unitFaceSubmonoid ULiftInt.{w} Q S z)
    rw [faceComplementIdeal_eq T.toToricFPair z] at hptf
    intro s hs
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hs ⊢
    apply hptf
    rwa [← map_natCast (Ideal.Quotient.mk _), ← map_mul]
  refine ⟨isDomain_uLiftInt, isNoetherianRing_uLiftInt, uLiftInt_natCast_ne_zero p, uLiftInt_span_natCast_isMaximal p, T.toric, T.noeth, toricFPairFlatOverMonoidAlgebra hL Q S T.toToricFPair, ?_, ⟨_, hαn⟩, ?_,
    ?_, isDomain_localization_quotient_faceComplementIdeal hE T.toToricFPair z h.pz⟩
  · rw [ToricChart.definingElement]
    exact z.sub_mem h.pz (z.mul_mem_right _ h.αz)
  · rw [const_natCast, ToricChart.definingElement, show ∀ a b : S, a - b - a = -b from fun a b => by ring]
    refine neg_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨T.α, hαn, ?_⟩))
    rw [monomial_eq_character T.toToricFPair]
    rfl
  · intro x hx
    rw [const_natCast, ← monomialIdeal_map_algebraMap S (LocalizationAt z), ← map_natCast (algebraMap S (LocalizationAt z))] at hx
    rw [← monomialIdeal_map_algebraMap S (LocalizationAt z)]
    exact mem_map_atPrime_of_mul_mem_map z _ (p : S) hnzd x hx
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
