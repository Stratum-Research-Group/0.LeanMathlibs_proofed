import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.EtaleInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FacePolyProjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FacePolyProjectionKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceProjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimQuotientSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrimeMonomialIdealHeight
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientByFace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientByFaceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotientSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrimeMonomialIdealHeightSupplement
section
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c : ℕ} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.const_mem_comap (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) p ∈ z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S) := by
  have := h.tower
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q S p ∈ z := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_nonUnitExponents_le h (Ideal.mem_sup_left (Ideal.subset_span rfl))
  rw [Ideal.mem_comap]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const at h1 ⊢
  rw [← IsScalarTower.algebraMap_apply]
  exact h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_le_comap_of_sdiff_subset (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF) (G : AddSubmonoid (Fin r → ℤ))
    (hG : (Q : Set (Fin r → ℤ)) \ G ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ G) ≤ z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S) := by
  have := h.tower
  rw [← Ideal.map_le_iff_le_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_primeMonomialIdeal]
  refine le_trans (sup_le_sup_left ?_ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_nonUnitExponents_le h)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal, Ideal.span_le]
  rintro _ ⟨q, hq, rfl⟩
  exact Ideal.subset_span ⟨q, hG hq, rfl⟩

end

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c : ℕ} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.height_comap_eq_one_add_height_map (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF) :
    (z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S)).height =
      1 + ((z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S)).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.facePolyProjection k Q p Q c (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isFace_self Q))).height := by
  have := h.noethk
  have := h.dom
  have := h.tower
  have hmax := h.pmax
  have hPn : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isNoetherianRing_toricPolynomialRing k Q c h.toric.1
  set w := z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S) with hw
  have hlies : w.LiesOver (Ideal.span {p}) := by
    constructor
    rw [Ideal.under_def]
    refine hmax.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.const_mem_comap h
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Ideal.span {p}) w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.height_span_singleton_eq_one_of_isMaximal h.p0 hmax]
  congr 1
  have hI : (Ideal.span {p}).map (algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ (Q : Set (Fin r → ℤ))) := by
    rw [Ideal.map_span, Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal, Set.sdiff_self]
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) ∅ = ⊥ := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal]
    rw [this, sup_bot_eq]
    rfl
  rw [hI, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_quotientFaceEquiv_map_mk k Q p c Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isFace_self Q) w (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_le_comap_of_sdiff_subset h Q (by simp)), RingEquiv.height_map]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.ringKrullDim_quotient_primeMonomialIdeal_eq_height_map (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF) :
    ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z)) =
      ((z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S)).map
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.facePolyProjection k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.unitFaceSubmonoid k Q S z) c (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isFace_unitFaceSubmonoid k Q S z))).height := by
  have := h.tower
  have := h.etale
  have := h.noethk
  have hPn : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isNoetherianRing_toricPolynomialRing k Q c h.toric.1
  have hSn : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S
  set F := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.unitFaceSubmonoid k Q S z with hFdef
  have hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsFace Q F := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isFace_unitFaceSubmonoid k Q S z
  set w := z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S) with hw
  set IP := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ F) with hIP
  have hIPw : IP ≤ w := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_le_comap_of_sdiff_subset h F (subset_of_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.sdiff_unitFaceSubmonoid_eq_nonUnitExponents S z))
  set J := IP.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S) with hJdef
  have hJ : J = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S _
  have hJz : J ≤ z := hJ ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_nonUnitExponents_le h
  have hEt : Algebra.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c ⧸ IP) (S ⧸ J) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.etale_quotient _ _ IP
  have hzb := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isPrime_map_quotient_mk z J hJz
  have hJS : J.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z) := by
    rw [hJ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_primeMonomialIdeal k Q p S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) _
  rw [← hJS, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.ringKrullDim_localization_quotient z J hJz, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.height_eq_height_comap_of_etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c ⧸ IP) (S ⧸ J) (z.map (Ideal.Quotient.mk J))]
  have hcomap : (z.map (Ideal.Quotient.mk J)).comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c ⧸ IP) (S ⧸ J)) =
      w.map (Ideal.Quotient.mk IP) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, Ideal.Quotient.algebraMap_quotient_map_quotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.mk_mem_map_quotient_mk_iff z J hJz,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.mk_mem_map_quotient_mk_iff w IP hIPw]
    rfl
  rw [hcomap, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_quotientFaceEquiv_map_mk k Q p c F hF w hIPw, RingEquiv.height_map]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrimeMonomialIdealHeightSupplement
