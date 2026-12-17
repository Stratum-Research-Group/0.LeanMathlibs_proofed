import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DenseOpensCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.OffCentreDensity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.base_hypotheses_of_run (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hκ : κ.IsAdmissible) (hr0 : Er.r0 = κ.r0) (hrun : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, -, l, m, n⟩ := hrun
  exact ⟨hR, hκ, hr0, a, b, c, d, e, f, g, h, i, j, l, m, n⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.mem_off_centre_of_basicOpen (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) (x : (U.T2.level κ.L').2.V)
    (hx : x ∈ (U.T2.level κ.L').2.V.basicOpen (U.secondTowerToBase.appTop Er.T')) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π := by
  show x ∉ ((U.T2.level κ.L').2.π.support : Set _)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.secondTower_boundary_eq hb, Scheme.IdealSheafData.support_comap]
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
    Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq, not_not]
  have hx' : U.secondTowerToBase.base x ∈ Er.EE.basicOpen Er.T' := by
    rw [← Scheme.preimage_basicOpen_top] at hx
    exact hx
  rw [Scheme.mem_basicOpen_top] at hx' ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow]
  exact (hx'.pow _).mul (Er.w_unit.map (Er.EE.presheaf.germ ⊤ _ trivial).hom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isOpen_image_of_off_centre (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) (h : U.Ifff.subscheme ⟶ Er.I.subscheme)
    (hh : h ≫ Er.I.subschemeι = U.Ifff.subschemeι ≫ U.secondTowerToBase) (A : Set U.Ifff.subscheme) (hA : IsOpen A)
    (hAO : A ⊆ U.Ifff.subschemeι.base ⁻¹' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set (U.T2.level κ.L').2.V)) :
    IsOpen (h.base '' A) := by
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement hb
  have hIeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.saturatedIdeal_comap_boundaryComplement hb
  obtain ⟨A2, hA2o, hA2⟩ := U.Ifff.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.1 hA
  have hA3 : U.Ifff.subschemeι.base ⁻¹' (A2 ∩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set _)) = A := by
    rw [Set.preimage_inter, hA2]
    exact Set.inter_eq_left.2 hAO
  have hopen : IsOpen (U.secondTowerToBase.base '' (A2 ∩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set _))) := by
    have e : U.secondTowerToBase.base '' (A2 ∩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set _)) =
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).base ''
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.base ⁻¹' (A2 ∩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set _))) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.image_comp, Set.image_preimage_eq_inter_range,
        Scheme.Opens.range_ι, Set.inter_eq_left.2 Set.inter_subset_right]
    rw [e]
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).isOpenEmbedding.isOpenMap _
      ((hA2o.inter (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).isOpen).preimage (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.continuous)
  have key : h.base '' A =
      Er.I.subschemeι.base ⁻¹' (U.secondTowerToBase.base '' (A2 ∩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set _))) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨U.Ifff.subschemeι.base a, ?_, ?_⟩
      · rw [← hA3] at ha
        exact ha
      · rw [← Scheme.Hom.comp_apply, ← hh, Scheme.Hom.comp_apply]
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨y', rfl⟩ : y ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hy.2
      have h1 : y' ∈ (U.Ifff.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).support := by
        rw [hIeq, Scheme.IdealSheafData.support_comap]
        show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).base y' ∈ (Er.I.support : Set _)
        rw [Scheme.Hom.comp_apply, hyx, ← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨x, rfl⟩
      rw [Scheme.IdealSheafData.support_comap] at h1
      have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.base y' ∈ (U.Ifff.support : Set _) := h1
      rw [← Scheme.IdealSheafData.range_subschemeι] at h2
      obtain ⟨z, hz⟩ := h2
      refine ⟨z, ?_, ?_⟩
      · rw [← hA3, Set.mem_preimage, hz]
        exact hy
      · apply Er.I.subschemeι.isClosedEmbedding.injective
        rw [← Scheme.Hom.comp_apply, hh, Scheme.Hom.comp_apply, hz, hyx]
  rw [key]
  exact hopen.preimage Er.I.subschemeι.continuous

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.dense_preimage_off_centre (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) :
    Dense (U.Ifff.subschemeι.base ⁻¹' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set (U.T2.level κ.L').2.V)) := by
  have hb' := hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hIf⟩ := hb'
  rw [dense_iff_inter_open]
  intro A0 hA0 ⟨z, hz⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨A2, hA2o, hA2⟩ := U.Ifff.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.1 hA0
  have hzA2 : U.Ifff.subschemeι.base z ∈ A2 := by
    rw [← Set.mem_preimage, hA2]
    exact hz
  obtain ⟨_, ⟨V', hV', rfl⟩, hzV', hV'A2⟩ :=
    (U.T2.level κ.L').2.V.isBasis_affineOpens.exists_subset_of_mem_open hzA2 hA2o
  have hbot : U.Ifff.subscheme.basicOpen (U.Ifff.subschemeι.app V'
      ((U.T2.level κ.L').2.V.presheaf.map (homOfLE le_top).op (U.secondTowerToBase.appTop Er.T'))) = ⊥ := by
    rw [eq_bot_iff]
    intro z' hz'
    have hz'1 : z' ∈ U.Ifff.subschemeι ⁻¹ᵁ V' := U.Ifff.subscheme.basicOpen_le _ hz'
    rw [← Scheme.preimage_basicOpen, Scheme.basicOpen_res] at hz'
    have hz'3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.mem_off_centre_of_basicOpen hb _ hz'.2
    have hmem : z' ∈ A0 ∩ U.Ifff.subschemeι.base ⁻¹' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set _) :=
      ⟨by rw [← hA2]; exact hV'A2 hz'1, hz'3⟩
    rw [hne] at hmem
    exact hmem
  obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact
    ((hV'.preimage U.Ifff.subschemeι).isCompact) _).2 hbot
  have htn : ((U.T2.level κ.L').2.V.presheaf.map (homOfLE le_top).op (U.secondTowerToBase.appTop Er.T')) ^ n ∈
      U.Ifff.ideal ⟨V', hV'⟩ := by
    rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker, map_pow]
    exact hn
  obtain ⟨k, hk⟩ := (hIf ⟨V', hV'⟩ _).1 htn
  have h1 : (1 : Γ((U.T2.level κ.L').2.V, V')) ∈ U.Ifff.ideal ⟨V', hV'⟩ :=
    (hIf ⟨V', hV'⟩ 1).2 ⟨k + n, by rw [mul_one, pow_add]; exact hk⟩
  have hsupp0 : U.Ifff.subschemeι.base z ∈ (U.Ifff.support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  have hsupp : U.Ifff.subschemeι.base z ∈ U.Ifff.support := hsupp0
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V', hV'⟩) hzV',
    Scheme.mem_zeroLocus_iff] at hsupp
  exact hsupp 1 h1 (by rw [Scheme.basicOpen_of_isUnit _ isUnit_one]; exact hzV')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.dense_preimage_under_descent (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentPreservesDenseOpens.{u} p := by
  intro Tr hTr κ E Er q t U hfl hup hκ hr0 hex hrun h hh W hW
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.base_hypotheses_of_run hTr hκ hr0 hrun
  rw [dense_iff_inter_open]
  intro A0 hA0 hne
  obtain ⟨a, haA, haO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.dense_preimage_off_centre hb).inter_open_nonempty A0 hA0 hne
  have hop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isOpen_image_of_off_centre hb h hh
    (A0 ∩ U.Ifff.subschemeι.base ⁻¹' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set _))
    (hA0.inter ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).isOpen.preimage U.Ifff.subschemeι.continuous))
    Set.inter_subset_right
  obtain ⟨x, ⟨a', ha', rfl⟩, hxW⟩ :=
    hW.inter_open_nonempty _ hop ⟨h.base a, a, ⟨haA, haO⟩, rfl⟩
  exact ⟨a', ha'.1, hxW⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.OffCentreDensity
