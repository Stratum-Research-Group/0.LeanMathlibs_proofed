import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.EtaleInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FacePolyProjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceProjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientByFace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotientSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricKrullDimension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientByFaceSupplement
section
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c : ℕ} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_nonUnitExponents_le (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z) ≤ z := by
  refine sup_le ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.monomialIdeal_nonUnitExponents_le z)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.monomialIdeal_nonUnitExponents_le z h.sub_const_mem_monomialIdeal
  have h2 := z.sub_mem h.FFz h1
  simpa using h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.algebraMap_C_single_eq_monomial (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF) (q : Q) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (MvPolynomial.C (AddMonoidAlgebra.single q 1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q S q := by
  have := h.tower
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, IsScalarTower.algebraMap_apply (AddMonoidAlgebra k Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S]
  rfl

end

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c : ℕ} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isRegularLocalRing_quotient_primeMonomialIdeal (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.MonomialFreeLocalizationRegular.{u}) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF) :
    IsRegularLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z)) := by
  have := h.tower
  have := h.etale
  have := h.noethk
  have hmax := h.pmax
  have hPn : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isNoetherianRing_toricPolynomialRing k Q c h.toric.1
  have hSn : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S
  set F := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.unitFaceSubmonoid k Q S z with hFdef
  have hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsFace Q F := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isFace_unitFaceSubmonoid k Q S z
  have hFfg : F.FG := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.fg_of_isFace h.toric.1 hF
  set IP := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ F) with hIP
  set J := IP.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S) with hJdef
  have hJ : J = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S _
  have hJz : J ≤ z := hJ ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_nonUnitExponents_le h
  have hEt : Algebra.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c ⧸ IP) (S ⧸ J) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.etale_quotient _ _ IP
  have hzb := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isPrime_map_quotient_mk z J hJz
  set zb := z.map (Ideal.Quotient.mk J)
  set wb := zb.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c ⧸ IP) (S ⧸ J)) with hwb
  set e := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.quotientFaceEquiv k Q p c F hF
  have hreg1 : IsRegularLocalRing (Localization.AtPrime wb) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isRegularLocalRing_of_ringEquiv e wb
    let _ : Field (k ⧸ Ideal.span {p}) := Ideal.Quotient.field _
    apply hL (k ⧸ Ideal.span {p}) F c hFfg
    intro m hm
    have hmQ : (m : Fin r → ℤ) ∈ Q := hF.1 m.2
    have he : MvPolynomial.C (AddMonoidAlgebra.single m 1) =
        e (Ideal.Quotient.mk IP (MvPolynomial.C (AddMonoidAlgebra.single ⟨m, hmQ⟩ 1))) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.quotientFaceEquiv_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.facePolyProjection, MvPolynomial.map_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.faceProjection_single, dif_pos m.2, map_one]
    rw [he, Ideal.mem_map_of_equiv] at hm
    obtain ⟨y, hy, hye⟩ := hm
    rw [e.injective hye] at hy
    rw [hwb, Ideal.mem_comap, Ideal.Quotient.algebraMap_quotient_map_quotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.mk_mem_map_quotient_mk_iff z J hJz,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.algebraMap_C_single_eq_monomial h] at hy
    exact m.2.2 hy
  have hreg2 : IsRegularLocalRing (Localization.AtPrime zb) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isRegularLocalRing_localization_of_etale _ _ zb hreg1
  have hreg3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isRegularLocalRing_localization_quotient z J hJz hreg2
  have hJS : J.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z) := by
    rw [hJ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_primeMonomialIdeal k Q p S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) _
  rw [hJS] at hreg3
  exact hreg3

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientByFaceSupplement
