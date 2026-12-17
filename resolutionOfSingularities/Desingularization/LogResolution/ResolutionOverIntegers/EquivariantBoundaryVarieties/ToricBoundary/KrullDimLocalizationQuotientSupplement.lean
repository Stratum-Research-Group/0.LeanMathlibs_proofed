import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.EtaleInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FacePolyProjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FacePolyProjectionKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceProjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimQuotientSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrimeMonomialIdealHeight
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrimeMonomialIdealHeightSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientByFace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricKrullDimension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotientSupplement
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.krullDimLocalizationQuotientFormula_of_monoidPolyDomainKrullDim (k : Type u) [CommRing k] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatHypothesesOfEtaleHypotheses k) (hMD : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.MonoidPolyDomainKrullDim.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.KrullDimLocalizationQuotientFormula k := by
  intro r Q c p S _ _ _ z _ FF h
  have := h.tower
  have := h.etale
  have := h.noethk
  have hmax := h.pmax
  have hPn : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isNoetherianRing_toricPolynomialRing k Q c h.toric.1
  have hSn : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S
  have hA1 := (hA Q p S z FF (hE Q c p S z FF h)).1 ∅ ⟨Set.empty_subset _, fun a ha => ha.elim⟩
  have hMI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) ∅ = ⊥ := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal]
  have hNZD : algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) FF ∈ nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    have := hA1 x (by rw [hMI, hx]; exact Ideal.zero_mem _)
    rwa [hMI, Ideal.mem_bot] at this
  have hFFm : algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) FF ∈ IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ h.FFz
  have h1 : ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z FF) + 1 = ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hNZD hFFm
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height z (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.height_eq_height_comap_of_etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S z, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.height_comap_eq_one_add_height_map h] at h1
  set w := z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S) with hw
  set F := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.unitFaceSubmonoid k Q S z with hFdef
  have hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsFace Q F := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isFace_unitFaceSubmonoid k Q S z
  have hFfg : F.FG := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.fg_of_isFace h.toric.1 hF
  have hQw := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_le_comap_of_sdiff_subset h Q (by simp)
  have hFw := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal_le_comap_of_sdiff_subset h F (subset_of_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.sdiff_unitFaceSubmonoid_eq_nonUnitExponents S z))
  have fQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.ringKrullDim_quotient_map_facePolyProjection hMD k Q p hmax c Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isFace_self Q) h.toric.1 w hQw
  have fF := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.ringKrullDim_quotient_map_facePolyProjection hMD k Q p hmax c F hF hFfg w hFw
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.finrank_span_eq_of_isToric Q h.toric] at fQ
  have hle : Module.finrank ℤ (Submodule.span ℤ (F : Set (Fin r → ℤ))) + c ≤ r + c := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.finrank_span_le (F : Set (Fin r → ℤ)); omega
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.eq_sub_add_of_add_eq_of_add_eq _ _ _ _ _ hle fQ fF
  have e1 : r + c - (Module.finrank ℤ (Submodule.span ℤ (F : Set (Fin r → ℤ))) + c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.rankModSpan (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.unitFace k Q S z) := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.rankModSpan]
    rw [Nat.add_sub_add_right]
    rfl
  rw [e1] at key
  change ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z FF) = _ + ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.primeMonomialIdeal k Q p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.ringKrullDim_quotient_primeMonomialIdeal_eq_height_map h]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.eq_of_add_one_eq_add_one
  rw [h1]
  push_cast
  rw [key]
  abel

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotientSupplement
