import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.BlowupIsoAwayFromCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDenseDomain.DensePreimage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.SupportInZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.DensePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.EffectiveCartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.FiniteBirationalLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.GeneralizingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.IntegralClosureIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.LiftAlongPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PulledBackClosure
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.comap_closureIdeal_le_pow {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) :
    (D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient D) ≤ D.pushforwardWeightedIdeal δ ^ κ.r0 :=
  Scheme.IdealSheafData.comap_map_le _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.pulledBackClosureIsCartier_of_powCenterIntegralOverClosure {p : ℕ} [Fact p.Prime] (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PowCenterIntegralOverClosure.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PulledBackClosureIsCartier.{u} p := by
  intro Tr κ δ E X hX
  have hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.pushforwardWeightedIdeal δ).comap (X.σ ≫ X.D.φ)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup hX.2.2.2.2
  have hc : X.σ ≫ X.D.φ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D = (X.σ ≫ X.D.φ) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D := by simp only [Category.assoc]
  rw [hc, Scheme.IdealSheafData.comap_comp]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isLocallyPrincipalNonZeroDivisor_of_integral_over_pow _ _ κ.r0 hK ?_ ?_
  · rw [← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    exact Scheme.IdealSheafData.comap_mono _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.comap_closureIdeal_le_pow X.D δ)
  · intro x
    obtain ⟨V, hyV, hV⟩ := hJ Tr κ δ E X hX ((X.σ ≫ X.D.φ) x)
    refine ⟨(X.σ ≫ X.D.φ) ⁻¹ᵁ V.1, hyV, fun U' hU' y hy => ?_⟩
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (X.D.pushforwardWeightedIdeal δ) _ V U' hU', ← Ideal.map_pow] at hy
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE ((X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D)) _ V U' hU']
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_map_of_forall _ hV y hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.quotientMap_of_pulledBackClosureIsCartier {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PulledBackClosureIsCartier.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.QuotientMapExists.{u} p := by
  intro Tr κ δ E X hX
  have hcart := hC Tr κ δ E X hX
  rcases X with ⟨D, W, πs⟩
  obtain ⟨hTr, hF, ⟨hD, h1⟩, -⟩ := hX
  have hsupp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.descentIdeal_support_subset_zeroLocus p Tr hTr κ δ E D hF hD
  obtain ⟨hup', hκ, hr0, hex, hrun, -, heq, -, -, -, -, -, hnb⟩ := hD
  have hI : D.Er.I = E.I.comap D.q := hup'.1.2.2.2.1
  have hq : Flat D.q := MorphismProperty.of_isPullback (P := @Flat) hup'.1.1.flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p D.Er.r0 D.Er.r0_pos).1
  have : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isLocallyNoetherian_idealSubscheme E
  let O : E.I.subscheme.Opens := E.I.subscheme.basicOpen (E.I.subschemeι.appTop E.T)
  have hOT : ∀ x ∈ O, E.I.subschemeι x ∈ E.EE.basicOpen E.T := by
    intro x hx
    have : x ∈ E.I.subschemeι ⁻¹ᵁ E.EE.basicOpen E.T := by rw [Scheme.preimage_basicOpen_top]; exact hx
    exact this
  have hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O := fun x => by
    have hx : E.I.subschemeι x.1 ∉ E.EE.zeroLocus (U := ⊤) {E.T} := by
      rw [Scheme.zeroLocus_singleton]
      simpa using hOT _ x.2
    have : IsRegularLocalRing (E.I.subscheme.presheaf.stalk x.1) := E.regOff _ hx
    have : IsRegularLocalRing ((O : Scheme.{u}).presheaf.stalk x) :=
      IsRegularLocalRing.of_ringEquiv (O.stalkIso x).symm.commRingCatIsoToRingEquiv
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  have hO : ∀ x ∈ O, x ∉ (((D.weightZeroIdeal δ).comap E.I.subschemeι).support : Set E.I.subscheme) := by
    intro x hx hs
    rw [Scheme.IdealSheafData.support_comap] at hs
    have h1 := hsupp hs
    rw [Scheme.zeroLocus_singleton] at h1
    exact h1 (hOT x hx)
  have hiso1 : IsIso (D.πb ∣_ O) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hnb O hOn hO
  obtain ⟨B, b, νb, hbl, hνb, hfin, -, -⟩ := hnb
  have hiso2 : IsIso (b ∣_ O) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.isIso_restrict_of_disjoint_support (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b _ from hbl) O hO
  have hiso3 : IsIso (νb ∣_ (b ⁻¹ᵁ O)) := by
    rw [← hνb, morphismRestrict_comp] at hiso1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (νb ∣_ (b ⁻¹ᵁ O)) (b ∣_ O) hiso2 hiso1
  let g' : W ⟶ E.I.subscheme := πs ≫ D.φ ≫ D.ν ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E D.Er D.q hI
  have hg' : g' ≫ E.I.subschemeι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.toAmbient D πs := by
    simp only [g', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.toAmbient, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap_comp_subschemeι]
  have hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (((D.weightZeroIdeal δ).comap E.I.subschemeι).comap g') := by
    rw [← Scheme.IdealSheafData.comap_comp, hg']; exact hcart
  obtain ⟨h, hh, -⟩ := hbl.2 W g' hc'
  have hhE : h ≫ b ≫ E.I.subschemeι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.toAmbient D πs := by rw [← Category.assoc, hh, hg']
  have d1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.dense_preimage_subschemeMap_basicOpen E D.Er D.q hI hq
  have d2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDenseDomain.dense_preimage_under_descent p Tr hTr κ E D.Er D.q D.t D.U hF hup' hκ hr0 hex hrun (D.φ ≫ D.ν)
    (by rw [Category.assoc]; exact heq) _ d1
  have d3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.dense_preimage_of_isNormalizedBlowup h1 _ d2
  have hd : Dense ((h ⁻¹ᵁ (b ⁻¹ᵁ O) : W.Opens) : Set W) := by
    refine d3.mono ?_
    intro x hx
    show b (h x) ∈ O
    rw [← Scheme.Hom.comp_apply, hh]
    exact hx
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData (D.U.T2.level κ.L').2
  have : IsLocallyNoetherian D.U.Ifff.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.U.Ifff.subschemeι
  have : LocallyOfFiniteType πs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.locallyOfFiniteType_of_isNormalizedBlowup h1
  have hN : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian πs
  obtain ⟨-, -, -, -, -, -, hWn, -⟩ := h1
  obtain ⟨qb, hqb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.liftThroughFiniteBirational B D.Fb W νb (b ⁻¹ᵁ O) h hfin hiso3 hN hWn hd
  refine ⟨qb, ?_⟩
  rw [← hνb]
  simp only [Category.assoc]
  rw [reassoc_of% hqb, hhE]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.quotientMap_of_powCenterIntegralOverClosure {p : ℕ} [Fact p.Prime] (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PowCenterIntegralOverClosure.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.QuotientMapExists.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.quotientMap_of_pulledBackClosureIsCartier (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.pulledBackClosureIsCartier_of_powCenterIntegralOverClosure hJ)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PulledBackClosure
