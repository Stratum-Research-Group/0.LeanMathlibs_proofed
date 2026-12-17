import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NowhereDenseSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.CenterIdealSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.SupportOperations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerSupport
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.IdealSupport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.dense_preimage_normalized_blowup {X Y : Scheme.{u}} {ν : Y ⟶ X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) {D : Set X} (hDo : IsOpen D)
    (hD : Dense D) : Dense (ν.base ⁻¹' D) := by
  obtain ⟨B, b, ν', hb, rfl, -, -, U, hU, hiso, hdense⟩ := h
  have : IsIso b := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isIso_of_isBlowup_unitIdeal hb
  have hD2 : Dense (b.base ⁻¹' D) := hD.preimage b.isOpenEmbedding.isOpenMap
  have e : ((ν' ≫ b).base ⁻¹' D) = ν'.base ⁻¹' (b.base ⁻¹' D) := by
    ext y; simp
  rw [e, dense_iff_inter_open]
  rintro W hW ⟨y0, hy0⟩
  obtain ⟨y1, hy1W, hy1O⟩ := hdense.inter_open_nonempty W hW ⟨y0, hy0⟩
  let O := (ν' ⁻¹ᵁ U)
  let W' : Set O := Subtype.val ⁻¹' W
  have hW'o : IsOpen W' := hW.preimage continuous_subtype_val
  have hopen : IsOpenMap (ν' ∣_ U).base := (ν' ∣_ U).isOpenEmbedding.isOpenMap
  have hIm : IsOpen ((ν' ∣_ U).base '' W') := hopen _ hW'o
  have hIm2 : IsOpen (Subtype.val '' ((ν' ∣_ U).base '' W') : Set B) := U.2.isOpenMap_subtype_val _ hIm
  obtain ⟨bb, hbbI, hbbD⟩ := hD2.inter_open_nonempty _ hIm2
    ⟨_, ⟨(ν' ∣_ U).base ⟨y1, hy1O⟩, ⟨⟨y1, hy1O⟩, hy1W, rfl⟩, rfl⟩⟩
  obtain ⟨_, ⟨⟨y2, hy2O⟩, hy2W, rfl⟩, rfl⟩ := hbbI
  refine ⟨y2, hy2W, ?_⟩
  have hc : ((ν' ∣_ U).base ⟨y2, hy2O⟩).1 = ν'.base y2 := morphismRestrict_base_coe ν' U ⟨y2, hy2O⟩
  rw [Set.mem_preimage, ← hc]
  exact hbbD

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.ideal_support_subset_preimage_zeroLocus {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ0 E D) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) :
    ((D.centerIdealProduct δ).support : Set D.U.Ifff.subscheme) ⊆
      (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
  obtain ⟨-, -, -, -, hRun, -⟩ := hD
  obtain ⟨-, -, hπ0, -, -, -, hT1, -, hMorD, -, -, -, hT2, -⟩ := hRun
  have hX0 : (D.U.X0.π.support : Set D.U.X0.V) ⊆ D.U.e0.base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
    rw [hπ0]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.zeroLocus_rootParam]
  have hV1 : (D.U.firstOpen.π.support : Set D.U.firstOpen.V) ⊆
      (D.U.ι ≫ D.U.T1.toBase κ.L ≫ D.U.e0).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
    rw [hMorD.1.2.1]
    intro x hx
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_support_subset hT1 κ.L le_rfl) hx
    exact hX0 h1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.centerIdealProduct
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_mul_subset
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_prod_subset
    intro j
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset
    intro y hy
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_center_support_subset hT1 j j.2) hy
    have h2 := hX0 h1
    have e : (D.U.Ifff.subschemeι ≫ D.U.T2.toBase κ.L' ≫ D.U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T1 κ.L j j.2.le) ≫
        D.U.T1.toBase j ≫ D.U.e0 = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase := by
      simp only [Category.assoc]
      rw [← Category.assoc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T1 κ.L j j.2.le) (D.U.T1.toBase j) D.U.e0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.towerMap_comp_projection]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]
    rw [Set.mem_preimage, ← e]
    simpa only [Scheme.Hom.comp_apply, Set.mem_preimage] using h2
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_prod_subset
    intro j
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset
    intro y hy
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_center_support_subset hT2 j j.2) hy
    have h2 := hV1 h1
    have e : (D.U.Ifff.subschemeι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T2 κ.L' j j.2.le) ≫ D.U.T2.toBase j ≫
        D.U.ι ≫ D.U.T1.toBase κ.L ≫ D.U.e0 = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase := by
      simp only [Category.assoc]
      rw [← Category.assoc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T2 κ.L' j j.2.le) (D.U.T2.toBase j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.towerMap_comp_projection]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]
    rw [Set.mem_preimage, ← e]
    simpa only [Scheme.Hom.comp_apply, Set.mem_preimage] using h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.descent_ideal_support_nowhereDense (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents}
    {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ0 E D) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) :
    IsNowhereDense ((D.pushforwardProductIdeal δ).support : Set D.Nu) := by
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isDescentModel_of_isDescentDatum hD
  have : IsProper D.φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isProper_descentMap hRS hTr h0
  have h0' := h0
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := h0'
  let Z : Set D.Er.EE := D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}
  let S : Set D.Nu := (D.ν ≫ D.Er.I.subschemeι).base ⁻¹' Z
  have hSc : IsClosed S := (D.Er.EE.zeroLocus_isClosed _).preimage (D.ν ≫ D.Er.I.subschemeι).continuous
  have hsub : ((D.pushforwardProductIdeal δ).support : Set D.Nu) ⊆ S := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.pushforwardProductIdeal
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_map_subset _ _ hSc
    intro y hy
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset _ δ.n1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.ideal_support_subset_preimage_zeroLocus hD δ) hy
    rw [← h7] at h1
    simpa [S, Z] using h1
  have : IsReduced D.Er.I.subscheme := D.Er.red
  have hdx := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.dense_basicOpen_of_germ_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.germ_subscheme_parameter_ne_zero D.Er)
  have hdN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.dense_preimage_normalized_blowup h6 (D.Er.I.subscheme.basicOpen (D.Er.I.subschemeι.appTop D.Er.T')).2 hdx
  rw [IsClosed.isNowhereDense_iff (D.pushforwardProductIdeal δ).support.isClosed, interior_eq_empty_iff_dense_compl]
  refine hdN.mono ?_
  intro y hy hyS
  have h2 := hsub hyS
  have h3 : D.ν.base y ∈ D.Er.I.subschemeι ⁻¹ᵁ D.Er.EE.basicOpen D.Er.T' := by
    rw [Scheme.preimage_basicOpen]; exact hy
  have h4 : D.Er.I.subschemeι.base (D.ν.base y) ∈ D.Er.EE.basicOpen D.Er.T' := h3
  have h5 : D.Er.I.subschemeι.base (D.ν.base y) ∈ D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
    simpa [S, Z] using h2
  rw [Scheme.zeroLocus_singleton] at h5
  exact h5 h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.descent_nowhere_dense (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.DescentSupportsNowhereDense.{u} p := by
  intro Tr hTr κ E hF hA δ0 X hX
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.nowhere_dense_support_of_regular_strict p hRS Tr hTr κ E hF hA X.D (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isDescentModel_of_isDescentDatum hX.1),
    fun δ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.descent_ideal_support_nowhereDense hRS hTr hX.1 δ⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.IdealSupport
