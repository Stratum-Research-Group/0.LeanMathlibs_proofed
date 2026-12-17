import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceComplementIdeal
universe w

namespace MonomialQuotientRegularity
section
variable {p r c : ℕ} [hp : Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]
theorem isRegularLocalRing_localizationAt_quotient_monomialIdeal (hE : RegularOfFlatFormallyEtaleOverRegular.{0, w}) (T : ToricFPair p Q c S) (z : Ideal S) [z.IsPrime] (hpz : (p : S) ∈ z) :
    letI := algebraMonoidAlgebra T
    IsRegularLocalRing (LocalizationAt z ⧸ (Ideal.span {const ULiftInt Q (LocalizationAt z) ((p : ℕ) : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q S z))) := by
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
  exact hreg3
end
end MonomialQuotientRegularity

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialQuotientRegularity in
theorem toricChartBoundaryQuotientIsRegular_of_formallyEtale (hE : RegularOfFlatFormallyEtaleOverRegular.{0, w}) : ToricChartBoundaryQuotientIsRegular.{w} := by
  intro p _ r c Q S _ T z _ h
  letI := algebraMonoidAlgebra T.toToricFPair
  have hB := isRegularLocalRing_localizationAt_quotient_monomialIdeal hE T.toToricFPair z h.pz
  exact ⟨@Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain _ _ hB, exists_sup_span_eq_maximalIdeal_of_isRegularLocalRing _ hB⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
