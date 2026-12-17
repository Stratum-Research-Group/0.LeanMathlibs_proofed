import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.DenseOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.WithBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.OffCentreDensity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NowhereDenseSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Birationality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.ideal_eq_top_of_disjoint_support {X : Scheme.{u}} (I : X.IdealSheafData) (W : X.affineOpens)
    (h : ∀ x ∈ W.1, x ∉ I.support) : I.ideal W = ⊤ := by
  rw [← Ideal.span_eq (I.ideal W), ← W.2.self_le_iSup_basicOpen_iff]
  intro x hx
  have hx' := h x hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff] at hx'
  push Not at hx'
  obtain ⟨f, hf, hxf⟩ := hx'
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f, hf⟩, hxf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.tower_surjective_off_support {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {s0 : ℕ}
    {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {J K : ∀ j, (T.level j).2.V.IdealSheafData} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ j ≤ L, ∀ x : X0.V, x ∉ X0.π.support → ∃ y, y ∉ (T.level j).2.π.support ∧ (T.toBase j).base y = x
  | 0, _ => fun x hx => ⟨x, hx, rfl⟩
  | j + 1, hj => fun x hx => by
    obtain ⟨y, hy, hyx⟩ := tower_surjective_off_support hR hT j (by omega) x hx
    have hiso := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerStepProperIsoOffBoundary p Tr hR s0 X0 I L Θ D T J K hT) j (by omega)).2
    have hπ := (hT j (by omega)).2.2.2.2.2.2.1
    obtain ⟨⟨y', hy'⟩, hy'e⟩ := ((isIso_iff_isOpenImmersion_and_surjective _).1 hiso).2.surj ⟨y, hy⟩
    have hν : (T.ν j).base y' = y := by
      have := congrArg Subtype.val hy'e
      exact (morphismRestrict_base_coe (T.ν j) _ ⟨y', hy'⟩).symm.trans this
    refine ⟨y', ?_, ?_⟩
    · rw [hπ, Scheme.IdealSheafData.support_comap]
      show (T.ν j).base y' ∉ (T.level j).2.π.support
      rw [hν]; exact hy
    · show (T.ν j ≫ T.toBase j).base y' = x
      rw [Scheme.Hom.comp_apply, hν, hyx]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.mem_support_ofIdeal_whole_iff {X : Scheme.{u}} (f : Γ(X, ⊤)) (x : X) :
    x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).support ↔ x ∉ X.basicOpen f := by
  show x ∈ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).support : Set X) ↔ _
  simp only [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.run_surjective_off_support {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) (y : Er.EE) (hy : y ∈ Er.EE.basicOpen Er.boundaryFunction) :
    ∃ w, w ∉ (U.T2.level κ.L').2.π.support ∧ U.secondTowerToBase.base w = y := by
  obtain ⟨hR, -, -, he0, -, hπ, -, -, -, hT1, hιo, hιD, hrange, -, hT2, -⟩ := hb
  have hee : U.e0.base ((inv U.e0).base y) = y := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; simp
  have hx0 : (inv U.e0).base y ∉ U.X0.π.support := by
    rw [hπ, Scheme.IdealSheafData.support_comap]
    show U.e0.base ((inv U.e0).base y) ∉ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).support
    rw [hee, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.mem_support_ofIdeal_whole_iff, not_not]; exact hy
  obtain ⟨y1, hy1, hy1x⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.tower_surjective_off_support hR hT1 κ.L le_rfl _ hx0
  have hW1 : ∀ x, x ∉ (U.T1.level κ.L).2.π.support → U.firstTowerToBase.base x ∈ Er.EE.basicOpen Er.boundaryFunction := by
    intro x hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT1 κ.L le_rfl, hπ, ← Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.support_comap] at hx
    have hx' : (U.T1.toBase κ.L ≫ U.e0).base x ∉
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).support := hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.mem_support_ofIdeal_whole_iff, not_not] at hx'
    exact hx'
  have hy1r : y1 ∈ Set.range U.ι.base := by
    rw [hrange]
    obtain ⟨_, ⟨W, hW, rfl⟩, hy1W, hWc⟩ := (U.T1.level κ.L).2.V.isBasis_affineOpens.exists_subset_of_mem_open
      (show y1 ∈ ((U.T1.level κ.L).2.π.support : Set _)ᶜ from hy1) (U.T1.level κ.L).2.π.support.isClosed.isOpen_compl
    refine ⟨⟨W, hW⟩, hy1W, ?_⟩
    have hTN : ∀ x ∈ W, U.firstTowerToBase.base x ∉ (Er.paramPowIdeal κ.N).support := by
      intro x hx
      have hb1 := hW1 x (hWc hx)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.mem_support_ofIdeal_whole_iff, not_not, Scheme.mem_basicOpen_top, map_pow]
      rw [Scheme.mem_basicOpen_top] at hb1
      exact hb1.pow _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.ideal_eq_top_of_disjoint_support _ ⟨W, hW⟩ (fun x hx => ?_), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.ideal_eq_top_of_disjoint_support _ ⟨W, hW⟩ (fun x hx => ?_)]
    · rw [Scheme.IdealSheafData.support_comap]
      exact hTN x hx
    · rw [Scheme.IdealSheafData.support_comap]
      show U.firstTowerToBase.base x ∉ (Er.idealSupParamPow κ.N).support
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.idealSupParamPow, Scheme.IdealSheafData.support_sup]
      exact fun h => hTN x hx h.2
  obtain ⟨v, rfl⟩ := hy1r
  have hv : v ∉ U.firstOpen.π.support := by
    rw [hιD.1.2.1, Scheme.IdealSheafData.support_comap]; exact hy1
  obtain ⟨w, hw, hwv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.tower_surjective_off_support hR hT2 κ.L' le_rfl v hv
  refine ⟨w, hw, ?_⟩
  show (U.T2.toBase κ.L' ≫ U.ι ≫ U.T1.toBase κ.L ≫ U.e0).base w = y
  rw [Scheme.Hom.comp_apply, hwv, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy1x, hee]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.comparisonMapBirational (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.ComparisonMapBirational.{u} p := by
  intro Tr hTr κ E hfl hadm D h0
  obtain ⟨h1, h2, h3, -, h5, h6, h7, -⟩ := h0
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ D.Er D.U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.base_hypotheses_of_run hTr h2 h3 h5
  let o := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (D.U.T2.level κ.L').2.π
  have hoi : IsOpenImmersion (o.ι ≫ D.U.secondTowerToBase) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement hb
  have hIf : D.U.Ifff.comap o.ι = D.Er.I.comap (o.ι ≫ D.U.secondTowerToBase) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.saturatedIdeal_comap_boundaryComplement hb
  let Iq := D.U.Ifff.comap o.ι
  let j := Scheme.IdealSheafData.subschemeMap Iq D.U.Ifff o.ι (D.U.Ifff.le_map_comap o.ι)
  have hjeq : (D.U.Ifff.comapIso o.ι).hom ≫ pullback.snd _ _ = j :=
    Scheme.IdealSheafData.comapIso_hom_snd _ _
  have : IsOpenImmersion j := by rw [← hjeq]; infer_instance
  have hjι : j ≫ D.U.Ifff.subschemeι = Iq.subschemeι ≫ o.ι :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hh : (D.φ ≫ D.ν) ≫ D.Er.I.subschemeι = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase := by
    rw [Category.assoc]; exact h7
  have hsq : IsPullback Iq.subschemeι (j ≫ D.φ ≫ D.ν) (o.ι ≫ D.U.secondTowerToBase) D.Er.I.subschemeι := by
    refine isPullback_of_isClosedImmersion _ _ _ _ ?_ ?_
    · simp only [Category.assoc]
      rw [h7, ← Category.assoc j, hjι, Category.assoc]
    · rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]; exact hIf.symm
  have hjh : IsOpenImmersion (j ≫ D.φ ≫ D.ν) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq hoi
  have hrj : ∀ z, D.U.Ifff.subschemeι.base z ∈ o → z ∈ Set.range j.base := by
    intro z hz
    obtain ⟨t, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback (f := o.ι) (g := D.U.Ifff.subschemeι)
      ⟨_, hz⟩ z rfl
    refine ⟨(D.U.Ifff.comapIso o.ι).inv.base t, ?_⟩
    rw [← hjeq, ← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, ht2]
  have hjd : Dense (Set.range j.base) := by
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.dense_preimage_off_centre hb).mono ?_
    intro z hz; exact hrj z hz
  have hoff : ∀ w, w ∉ (D.U.T2.level κ.L').2.π.support ↔ D.U.secondTowerToBase.base w ∈ D.Er.EE.basicOpen D.Er.boundaryFunction := by
    intro w
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.secondTower_boundary_eq hb, Scheme.IdealSheafData.support_comap]
    show D.U.secondTowerToBase.base w ∉ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {D.Er.boundaryFunction})).support ↔ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.mem_support_ofIdeal_whole_iff, not_not]
  let G1 : D.Er.I.subscheme.Opens := D.Er.I.subschemeι ⁻¹ᵁ D.Er.EE.basicOpen D.Er.boundaryFunction
  have hG1d : Dense (G1 : Set D.Er.I.subscheme) := by
    obtain ⟨strF, hstrF, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.exists_flat_finiteType_structure_map E D.Er D.q D.t h1.1 hfl
    have : IsReduced D.Er.I.subscheme := D.Er.red
    let P : Γ(D.Er.I.subscheme, ⊤) := ((p : ℕ) : Γ(D.Er.I.subscheme, ⊤))
    have hP : Dense (D.Er.I.subscheme.basicOpen P : Set D.Er.I.subscheme) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.dense_basicOpen_of_germ_ne_zero P (fun y => by
        simp only [P, map_natCast]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_flat p strF y)
    refine hP.mono ?_
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 D.Er.p_mem
    intro y hy
    have hy' : IsUnit (D.Er.I.subscheme.presheaf.germ ⊤ y trivial P) := by
      have hy2 : y ∈ D.Er.I.subscheme.basicOpen P := hy
      rw [Scheme.mem_basicOpen_top] at hy2; exact hy2
    have hPe : P = D.Er.I.subschemeι.appTop a * D.Er.I.subschemeι.appTop D.Er.boundaryFunction := by
      simp only [P]; rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, ha, map_natCast]
    rw [hPe, map_mul] at hy'
    have hu := isUnit_of_mul_isUnit_right hy'
    show y ∈ D.Er.I.subschemeι ⁻¹ᵁ D.Er.EE.basicOpen D.Er.boundaryFunction
    rw [Scheme.preimage_basicOpen_top]
    rw [Scheme.mem_basicOpen_top]; exact hu
  obtain ⟨N0, G0, hN0, hN0i, hG0d, hG0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.exists_dense_opens_of_isNormalizedBlowup h6
  have hGd : Dense ((G0 ⊓ G1 : D.Er.I.subscheme.Opens) : Set D.Er.I.subscheme) :=
    hG0d.inter_of_isOpen_left hG1d G0.isOpen
  have hG : ((G0 ⊓ G1 : D.Er.I.subscheme.Opens) : Set D.Er.I.subscheme) ⊆
      Set.range (j ≫ D.φ ≫ D.ν).base := by
    rintro x ⟨-, hx⟩
    have hx' : D.Er.I.subschemeι.base x ∈ D.Er.EE.basicOpen D.Er.boundaryFunction := hx
    obtain ⟨w, hw, hwx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.run_surjective_off_support hb _ hx'
    let w' : (o : Scheme.{u}) := ⟨w, hw⟩
    have hsupp : w' ∈ Iq.support := by
      show w' ∈ (D.U.Ifff.comap o.ι).support
      rw [hIf, Scheme.IdealSheafData.support_comap]
      show D.U.secondTowerToBase.base w ∈ D.Er.I.support
      rw [hwx]
      have hxr : D.Er.I.subschemeι.base x ∈ Set.range D.Er.I.subschemeι.base := ⟨x, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at hxr
    have hwI : w' ∈ Set.range Iq.subschemeι.base := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hsupp
    obtain ⟨q, hq⟩ := hwI
    have hsqw : (j ≫ D.φ ≫ D.ν) ≫ D.Er.I.subschemeι = Iq.subschemeι ≫ o.ι ≫ D.U.secondTowerToBase := hsq.w.symm
    refine ⟨q, D.Er.I.subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hsqw, Scheme.Hom.comp_apply, hq]
    exact hwx
  have hpre : (D.φ ≫ D.ν).base ⁻¹' ((G0 ⊓ G1 : D.Er.I.subscheme.Opens) : Set D.Er.I.subscheme) ⊆
      Set.range j.base := by
    rintro z ⟨-, hz⟩
    have hz' : D.Er.I.subschemeι.base ((D.φ ≫ D.ν).base z) ∈ D.Er.EE.basicOpen D.Er.boundaryFunction := hz
    rw [← Scheme.Hom.comp_apply, hh, Scheme.Hom.comp_apply, ← hoff] at hz'
    exact hrj z hz'
  obtain ⟨d1, hiso, d2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.birational_of_dense_opens D.φ D.ν N0 hN0 G0 (G0 ⊓ G1) hG0 inf_le_left hGd j hjd hG hpre
  exact ⟨D.ν ⁻¹ᵁ (G0 ⊓ G1), d1, hiso, d2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Birationality
