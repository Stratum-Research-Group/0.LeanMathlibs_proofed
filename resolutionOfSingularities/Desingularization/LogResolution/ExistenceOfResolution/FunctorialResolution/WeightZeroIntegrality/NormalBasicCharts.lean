import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.HomogeneousIdealsOnCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.QuotientMapOfHomogeneous
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.EffectiveCartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedIntegrality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.LocallyNoetherian
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroDescent.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GradingOnNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NormalDomainBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.PreimageOfGeneratorLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.QuotientMapSurjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightedRoots
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NormalBasicCharts
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isAffineOpen_generatorLocusBelow {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) {U : E.EE.affineOpens} {P : X.D.Nu.affineOpens} {hP : P.1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1}
    {h : Γ(X.D.Nu, P.1)} {d : ℤ} {f : Γ(E.EE, U.1)} (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IsWeightedRoot X δ U P hP h d f) : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hπb⟩ := hX.2.2.1.1
  have hfJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_closureIdeal_of_isWeightedRoot hX hQ
  have hπb' := hπb
  obtain ⟨B, b, νb, hb, hνb, hfin, -⟩ := hπb'
  haveI := hfin
  have hLb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup hπb
  have hpb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X = νb ≫ (b ≫ E.I.subschemeι) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient, ← hνb, Category.assoc]
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.weightZeroIdeal δ).comap (b ≫ E.I.subschemeι)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact hb.1
  have hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.weightZeroIdeal δ).comap (νb ≫ b ≫ E.I.subschemeι)) := by
    rw [← hpb]; exact hLb
  let US : E.I.subscheme.affineOpens := ⟨E.I.subschemeι ⁻¹ᵁ U.1, U.2.preimage _⟩
  obtain ⟨DB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.nonempty_blowupAffineCharts hb US
  have ha : E.I.subschemeι.app U.1 f ∈ ((X.D.weightZeroIdeal δ).comap E.I.subschemeι).ideal US := by
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ U US le_rfl, Scheme.Hom.app_eq_appLE]
    exact Ideal.mem_map_of_mem _ hfJ
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f = νb ⁻¹ᵁ DB.Bc (E.I.subschemeι.app U.1 f) := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X) (X.D.weightZeroIdeal δ) U.1 f = _
    rw [hpb, le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_comp_le_preimage νb _ _ U f hfJ hB hY) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_generatorLocus_le_comp νb _ _ U.1 f), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_comp]
    erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_eq_blowupChart DB ha]
  rw [heq]
  exact (DB.aff _ ha).preimage νb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_pow_mul_weightUnit_mem_weight_zero {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) (O : X.D.Nu.Opens) {h : Γ(X.D.Nu, O)} {d : ℤ} (hhd : h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN O d) :
    ∀ W ∈ X.D.gN.St, ∀ hW : W.1 ≤ O, X.D.Nu.presheaf.map (homOfLE hW).op
      (h ^ κ.r0 * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.weightUnit X O ^ d : Γ(X.D.Nu, O)ˣ) : Γ(X.D.Nu, O))) ∈ X.D.gN.wt W 0 := by
  obtain ⟨-, -, hr0, -, -, -, -, hgN, -, hh1, -, -, -⟩ := hX.2.2.1.1
  intro W hW hWle
  have hgm := hgN.2.2.1 W hW
  haveI := hgm.2
  have hh : X.D.Nu.presheaf.map (homOfLE hWle).op h ∈ X.D.gN.wt W d := hhd W hW hWle
  let ψ := (X.D.Nu.presheaf.map (homOfLE hWle).op).hom
  let uW : Γ(X.D.Nu, W.1)ˣ := Units.map ψ.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.weightUnit X O)
  have hu : (uW : Γ(X.D.Nu, W.1)) ∈ X.D.gN.wt W (-(κ.r0 : ℤ)) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.map_globalSection_mem_weight_of_isHom hgN hh1 X.D.Er.w _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.pullbackGrading_unit_mem_weight X.D.Er X.D.q) W hW
    rw [hr0] at this
    show ψ (X.D.Nu.presheaf.map (homOfLE le_top).op ((X.D.ν ≫ X.D.Er.I.subschemeι).appTop X.D.Er.w)) ∈ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom]
    exact this
  have hu' : ((uW⁻¹ : Γ(X.D.Nu, W.1)ˣ) : Γ(X.D.Nu, W.1)) ∈ X.D.gN.wt W (-(-(κ.r0 : ℤ))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inv_mem_of_mem_of_mul_eq_one _ hgm.1 hgm.2 hu (Units.mul_inv uW)
  rw [neg_neg] at hu'
  have hz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.zpow_mem_grade (X.D.gN.wt W) uW hu (by rw [neg_neg]; exact hu') d
  have e1 : ψ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.weightUnit X O ^ d : Γ(X.D.Nu, O)ˣ) : Γ(X.D.Nu, O)) = ((uW ^ d : Γ(X.D.Nu, W.1)ˣ) : Γ(X.D.Nu, W.1)) := by
    rw [← map_zpow]
    rfl
  show ψ (h ^ κ.r0 * _) ∈ _
  rw [map_mul, map_pow, e1]
  have := SetLike.mul_mem_graded (SetLike.pow_mem_graded κ.r0 hh) hz
  convert this using 2
  rw [nsmul_eq_mul]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.existsNormalBasicChart_of_centerIdealHomogeneous (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ExistsNormalBasicChart.{u} p := by
  intro Tr κ δ E X hX qb hqb z
  have hJI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PowCenterIntegralOverClosure.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.powCenterIntegralOverClosure_of_gradedCharts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.normalizationCharts_of_homogeneous_of_weightZero hJ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroDescent.weightZeroDescent p))
  obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.quotientMap_surjective hX qb hqb z
  obtain ⟨hUp, -, -, -, -, hν, -, hgN, -, -, -, -, hπb⟩ := hX.2.2.1.1
  obtain ⟨_, ⟨U0', hU0aff, rfl⟩, hyU, -⟩ :=
    E.EE.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).base x)) isOpen_univ
  let U : E.EE.affineOpens := ⟨U0', hU0aff⟩
  have hPa : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_isAffineOpen hUp.1 hν U).2
  let P : X.D.Nu.affineOpens := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1, hPa⟩
  have hHom := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isHomogeneousIdeal_saturation hgN (hJ Tr κ δ E X hX) P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.exists_chart_le_preimage hX U)
  have hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.pushforwardWeightedIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup hX.2.2.2.2
  have hxP : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ P.1 := hyU
  obtain ⟨W2, hW2P, hxW2, k, hknz, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_affineOpen_principal_of_isEffectiveCartier hK hxP
  let G : Set Γ(X.D.Nu, P.1) := {s | s ∈ (X.D.pushforwardWeightedIdeal δ).ideal P ∧ ∃ l : ℤ, s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1 l}
  have hJP : (X.D.pushforwardWeightedIdeal δ).ideal P = Ideal.span G := le_antisymm hHom (Ideal.span_le.mpr fun s hs => hs.1)
  have hspan : Ideal.span ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 W2.1 hW2P '' G) = Ideal.span {k} := by
    rw [← hk, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ P W2 hW2P, hJP, Ideal.map_span]
  obtain ⟨_, ⟨h, ⟨hhJ, d, hhd⟩, rfl⟩, c, hck, hxc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_generator_unit_at W2 hxW2 _ hknz hspan
  have hxY : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h := by
    have h3 : X.FS.affineBasicOpen c ≤ W2 := X.FS.affineBasicOpen_le c
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mpr ⟨X.FS.affineBasicOpen c, (X.FS.basicOpen_le c).trans hW2P, hxc, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_eq_span_map_of_le _ h3 hk]
    have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 (X.FS.basicOpen c) ((X.FS.basicOpen_le c).trans hW2P) h =
        X.FS.presheaf.map (homOfLE (show (X.FS.affineBasicOpen c).1 ≤ W2.1 from h3)).op c *
          X.FS.presheaf.map (homOfLE (show (X.FS.affineBasicOpen c).1 ≤ W2.1 from h3)).op k := by
      rw [← map_mul, ← hck]
      have e2 := congrArg (fun φ => (ConcreteCategory.hom φ) h)
        (Scheme.Hom.appLE_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) hW2P (homOfLE (show X.FS.basicOpen c ≤ W2.1 from h3)).op)
      exact e2.symm
    have key := (Ideal.span_singleton_mul_left_unit (X.FS.toRingedSpace.isUnit_res_basicOpen c)
      (X.FS.presheaf.map (homOfLE (show (X.FS.affineBasicOpen c).1 ≤ W2.1 from h3)).op k)).symm
    refine key.trans ?_
    congr 2
    exact e1.symm
  obtain ⟨g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroDescent.weightZeroDescent p Tr κ δ E X hX U _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_pow_mul_weightUnit_mem_weight_zero hX P.1 hhd)
  have hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IsWeightedRoot X δ U P rfl h d g := ⟨hhJ, hhd, by rw [← Scheme.Hom.app_eq_appLE]; exact hg⟩
  have hxF : qb.base x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove_le_preimage hJI hX hqb hQ hxY
  have hA := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isAffineOpen_generatorLocusBelow hX hQ
  haveI : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isLocallyNoetherian_idealSubscheme E
  haveI : IsLocallyNoetherian X.D.Fb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_of_isNormalizedBlowup hπb
  have hFbN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X.D.Fb := by
    obtain ⟨-, -, -, -, -, -, hN, -⟩ := hπb
    exact hN
  haveI : IsReduced X.D.Fb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hFbN
  obtain ⟨s, hzs, hdom, hic⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_basicOpen_normal_domain hFbN ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U g, hA⟩ hxF
  exact ⟨U, P, rfl, h, d, g, hQ, hA, s, hzs, hdom, hic⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NormalBasicCharts
