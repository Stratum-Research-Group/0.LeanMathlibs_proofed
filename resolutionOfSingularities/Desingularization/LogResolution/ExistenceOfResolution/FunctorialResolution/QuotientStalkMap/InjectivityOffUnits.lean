import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.SupportInZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.DenseOpenIsomorphism
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.DensePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.GeneralizingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterGerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterNonvanishing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.DomainStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.LocallyNoetherian
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.InjectivityOffUnits
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalk_injective_at_unit_fields (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkInjectiveAtUnitFields.{u} p := by
  intro Tr κ δ E X hX qb hqb η hu hF
  obtain ⟨hTr, hFl, ⟨hD, -⟩, -, hDOK⟩ := hX
  have hup' := hD.1
  have hI : X.D.Er.I = E.I.comap X.D.q := hup'.1.2.2.2.1
  have hq : Flat X.D.q := MorphismProperty.of_isPullback (P := @Flat) hup'.1.1.flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p X.D.Er.r0 X.D.Er.r0_pos).1
  have hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.D.ν ⊤ := hD.2.2.2.2.2.1
  have hπb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.D.πb ((X.D.weightZeroIdeal δ).comap E.I.subschemeι) := hD.2.2.2.2.2.2.2.2.2.2.2.2
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X = (X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι).appTop X.D.Er.boundaryFunction := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.pulledBackParameter, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation E X.D.Er X.D.q X.D.t hup'.1]
  have hgerm : X.FS.presheaf.germ ⊤ η trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X) =
      (X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι).stalkMap η
        (X.D.Er.EE.presheaf.germ ⊤ ((X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι).base η) trivial X.D.Er.boundaryFunction) := by
    rw [hT]
    exact (Scheme.Hom.germ_stalkMap_apply _ ⊤ η trivial _).symm
  rw [hgerm] at hu
  have hu1 := isUnit_of_map_unit ((X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι).stalkMap η).hom _ hu
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow] at hu1
  have hu2 := (isUnit_pow_iff (Nat.one_le_iff_ne_zero.mp X.D.Er.r0_pos)).mp (IsUnit.mul_iff.mp hu1).1
  have hbo : (X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι).base η ∈ X.D.Er.EE.basicOpen X.D.Er.T' :=
    (Scheme.mem_basicOpen_top _ _ _).mpr hu2
  have : IsLocallyNoetherian X.D.Er.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_subscheme _
  have : IsLocallyNoetherian X.D.Nu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_of_isNormalizedBlowup hν
  have hNu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X.D.Nu := by
    obtain ⟨-, -, -, -, -, -, hN, -⟩ := hν
    exact hN
  let O1 : X.D.Nu.Opens := X.D.Nu.basicOpen ((X.D.ν ≫ X.D.Er.I.subschemeι).appTop X.D.Er.T')
  have hO1n : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks O1 (fun x _ => hNu x)
  have hO1s : ∀ x ∈ O1, x ∉ ((X.D.pushforwardWeightedIdeal δ).support : Set X.D.Nu) := by
    intro x hx hs
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.support_centerIdeal_subset_zeroLocus hTr hFl hD hs
    have hx' : x ∈ (X.D.ν ≫ X.D.Er.I.subschemeι) ⁻¹ᵁ X.D.Er.EE.basicOpen X.D.Er.T' := by
      rw [Scheme.preimage_basicOpen_top]; exact hx
    rw [Set.mem_preimage, Scheme.zeroLocus_singleton] at h1
    exact h1 hx'
  have hiso1 : IsIso ((X.σ ≫ X.D.φ) ∣_ O1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hDOK O1 hO1n hO1s
  have haO1 : (X.σ ≫ X.D.φ).base η ∈ O1 := by
    have h2 : (X.σ ≫ X.D.φ).base η ∈ (X.D.ν ≫ X.D.Er.I.subschemeι) ⁻¹ᵁ X.D.Er.EE.basicOpen X.D.Er.T' := hbo
    rwa [Scheme.preimage_basicOpen_top] at h2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict (X.σ ≫ X.D.φ) O1 η haO1
  have hFa := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isField_stalk_of_isIso_stalkMap (X.σ ≫ X.D.φ) η hF
  let O2 : X.D.Er.I.subscheme.Opens := X.D.Er.I.subscheme.basicOpen (X.D.Er.I.subschemeι.appTop X.D.Er.T')
  have hO2n : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O2 := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks O2 (fun x hx => ?_)
    have hx1 : X.D.Er.I.subschemeι x ∈ X.D.Er.EE.basicOpen X.D.Er.T' := by
      have : x ∈ X.D.Er.I.subschemeι ⁻¹ᵁ X.D.Er.EE.basicOpen X.D.Er.T' := by
        rw [Scheme.preimage_basicOpen_top]; exact hx
      exact this
    have hx2 : X.D.Er.I.subschemeι x ∉ X.D.Er.EE.zeroLocus (U := ⊤) {X.D.Er.T'} := by
      rw [Scheme.zeroLocus_singleton]; simpa using hx1
    have := X.D.Er.regOff x hx2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  have hO2s : ∀ x ∈ O2, x ∉ ((⊤ : X.D.Er.I.subscheme.IdealSheafData).support : Set _) := by
    intro x _ hs
    simp at hs
  have hiso2 : IsIso (X.D.ν ∣_ O2) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hν O2 hO2n hO2s
  have haO2 : X.D.ν.base ((X.σ ≫ X.D.φ).base η) ∈ O2 := by
    have h2 : X.D.ν.base ((X.σ ≫ X.D.φ).base η) ∈ X.D.Er.I.subschemeι ⁻¹ᵁ X.D.Er.EE.basicOpen X.D.Er.T' := hbo
    rwa [Scheme.preimage_basicOpen_top] at h2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict X.D.ν O2 _ haO2
  have hFw := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isField_stalk_of_isIso_stalkMap X.D.ν _ hFa
  have hgen := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.generalizingMap_subschemeMap E X.D.Er X.D.q hI hq
  have hgy : ∀ y', y' ⤳ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E X.D.Er X.D.q hI).base (X.D.ν.base ((X.σ ≫ X.D.φ).base η)) →
      y' = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E X.D.Er X.D.q hI).base (X.D.ν.base ((X.σ ≫ X.D.φ).base η)) := by
    intro y' hy'
    obtain ⟨w', hw', rfl⟩ := hgen hy'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.eq_of_specializes_of_isField hFw hw']
  have hpt : X.D.πb.base (qb.base η) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E X.D.Er X.D.q hI).base (X.D.ν.base ((X.σ ≫ X.D.φ).base η)) := by
    apply E.I.subschemeι.isEmbedding.injective
    have e1 := congrArg (fun f => f.base η) hqb
    have e2 := congrArg (fun f => f.base (X.D.ν.base ((X.σ ≫ X.D.φ).base η)))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap_comp_subschemeι E X.D.Er X.D.q hI)
    simp only [Scheme.Hom.comp_apply] at e1 e2 ⊢
    rw [e1, e2]
  have hub : IsUnit (X.D.Fb.presheaf.germ ⊤ (qb.base η) trivial X.D.boundaryFunction) := by
    have hu' := hu
    rw [← hgerm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.germ_boundaryParameter_eq_stalkMap X qb hqb η] at hu'
    exact isUnit_of_map_unit (qb.stalkMap η).hom _ hu'
  have hsupp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.descentIdeal_support_subset_zeroLocus p Tr hTr κ δ E X.D hFl hD
  have : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isLocallyNoetherian_idealSubscheme E
  let O : E.I.subscheme.Opens := E.I.subscheme.basicOpen (E.I.subschemeι.appTop E.T)
  have hOT : ∀ x ∈ O, E.I.subschemeι x ∈ E.EE.basicOpen E.T := by
    intro x hx
    have : x ∈ E.I.subschemeι ⁻¹ᵁ E.EE.basicOpen E.T := by rw [Scheme.preimage_basicOpen_top]; exact hx
    exact this
  have hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks O (fun x _ => E.normal x)
  have hO : ∀ x ∈ O, x ∉ (((X.D.weightZeroIdeal δ).comap E.I.subschemeι).support : Set E.I.subscheme) := by
    intro x hx hs
    rw [Scheme.IdealSheafData.support_comap] at hs
    have h1 := hsupp hs
    rw [Scheme.zeroLocus_singleton] at h1
    exact h1 (hOT x hx)
  have hiso := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hπb O hOn hO
  have hzO : X.D.πb.base (qb.base η) ∈ O := by
    have h3 : qb.base η ∈ X.D.πb ⁻¹ᵁ O := by
      rw [Scheme.preimage_basicOpen_top]
      have e : X.D.πb.appTop (E.I.subschemeι.appTop E.T) = X.D.boundaryFunction := by
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.boundaryFunction, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [e, Scheme.mem_basicOpen_top]
      exact hub
    exact h3
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict X.D.πb O (qb.base η) hzO
  have hFy : IsField (E.I.subscheme.presheaf.stalk (X.D.πb.base (qb.base η))) := by
    rw [hpt]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isField_stalk_of_generic (fun y => (E.normal y).1) hgy
  have hFz : IsField (X.D.Fb.presheaf.stalk (qb.base η)) :=
    MulEquiv.isField hFy (asIso (X.D.πb.stalkMap (qb.base η))).commRingCatIsoToRingEquiv.symm.toMulEquiv
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.injective_of_isField (qb.stalkMap η).hom hFz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalk_injective_off_units (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkInjectiveOffUnits.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalkInjectiveOffUnits_of_germNeZero_atUnitFields p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.boundary_parameter_germ_ne_zero p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalk_injective_at_unit_fields p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.quotientStalk_of_surjective_range (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.SurjectiveOntoNonUnitLocus.{u} p) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkRangeWeightZero.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.QuotientStalkMap.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.quotientStalk_of_surjective_injective_range p hS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalk_injective_off_units p) hR

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.InjectivityOffUnits
