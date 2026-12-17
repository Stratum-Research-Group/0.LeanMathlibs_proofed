import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal {V W : Scheme.{u}} [IsLocallyNoetherian V] {K : V.IdealSheafData}
    {ν : W ⟶ V} (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) (O : V.Opens) (hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O)
    (hO : ∀ x ∈ O, x ∉ (K.support : Set V)) : IsIso (ν ∣_ O) := by
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion O.ι ν K hν
  have hJ : K.comap O.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext x
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hO _ x.2 hx
  rw [hJ] at hP
  obtain ⟨B, b, ν', hb, hνb, hfin, -⟩ := hν
  have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have : LocallyOfFiniteType ν := by rw [← hνb]; infer_instance
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian ν
  have : IsLocallyNoetherian (pullback ν O.ι) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd ν O.ι)
  obtain ⟨θ, hθ, hθi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_iso_of_isNormalizedBlowup hP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.isNormalizedBlowup_id_top hOn)
  have hsnd : IsIso (pullback.snd ν O.ι) := by rw [← hθ, Category.comp_id]; exact hθi
  rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict] at hsnd
  exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict ν O).hom (ν ∣_ O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isLocallyNoetherian_idealSubscheme {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) : IsLocallyNoetherian E.I.subscheme := by
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have := E.lft
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (E.I.subschemeι ≫ E.s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.stalksRegularAwayFromBoundary_of_idealSupport {p : ℕ} [Fact p.Prime] (hJS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.DescentIdealSupportInZeroLocus.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.StalksRegularAwayFromBoundary.{u} p := by
  intro Tr hTr κ E hFl _ δ D hD z hz
  have hNBl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.πb ((D.weightZeroIdeal δ).comap E.I.subschemeι) := hD.2.2.2.2.2.2.2.2.2.2.2.2
  have hsupp := hJS Tr hTr κ δ E D hFl hD
  have : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isLocallyNoetherian_idealSubscheme E
  let O : E.I.subscheme.Opens := E.I.subscheme.basicOpen (E.I.subschemeι.appTop E.T)
  have hOT : ∀ x ∈ O, E.I.subschemeι x ∈ E.EE.basicOpen E.T := by
    intro x hx
    have : x ∈ E.I.subschemeι ⁻¹ᵁ E.EE.basicOpen E.T := by rw [Scheme.preimage_basicOpen_top]; exact hx
    exact this
  have hOreg : ∀ x : O, IsRegularLocalRing ((O : Scheme.{u}).presheaf.stalk x) := by
    intro x
    have hx : E.I.subschemeι x.1 ∉ E.EE.zeroLocus (U := ⊤) {E.T} := by
      rw [Scheme.zeroLocus_singleton]
      simpa using hOT _ x.2
    have : IsRegularLocalRing (E.I.subscheme.presheaf.stalk x.1) := E.regOff _ hx
    exact IsRegularLocalRing.of_ringEquiv (O.stalkIso x).symm.commRingCatIsoToRingEquiv
  have hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O := fun x => by
    have := hOreg x
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  have hO : ∀ x ∈ O, x ∉ (((D.weightZeroIdeal δ).comap E.I.subschemeι).support : Set E.I.subscheme) := by
    intro x hx hs
    rw [Scheme.IdealSheafData.support_comap] at hs
    have h1 := hsupp hs
    rw [Scheme.zeroLocus_singleton] at h1
    exact h1 (hOT x hx)
  have hiso := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hNBl O hOn hO
  have hzO : z ∈ D.πb ⁻¹ᵁ O := by
    rw [Scheme.preimage_basicOpen_top]
    have e : D.πb.appTop (E.I.subschemeι.appTop E.T) = D.boundaryFunction := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.boundaryFunction, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [e, Scheme.mem_basicOpen_top]
    exact hz
  let z' : (D.πb ⁻¹ᵁ O : Scheme.{u}) := ⟨z, hzO⟩
  have h1 : IsRegularLocalRing ((D.πb ⁻¹ᵁ O : Scheme.{u}).presheaf.stalk z') := by
    have := hOreg ((D.πb ∣_ O).base z')
    exact IsRegularLocalRing.of_ringEquiv (asIso ((D.πb ∣_ O).stalkMap z')).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv ((D.πb ⁻¹ᵁ O).stalkIso z').commRingCatIsoToRingEquiv

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
