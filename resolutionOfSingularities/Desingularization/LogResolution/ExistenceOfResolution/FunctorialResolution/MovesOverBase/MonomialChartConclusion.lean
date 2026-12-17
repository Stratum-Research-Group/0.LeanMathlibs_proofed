import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.ChartQuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.ClosedPointsUnderEquivalence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CompatibleCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftsToOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.StalksToIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.UniquenessOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialGermCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkToSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialChartConclusion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.germs_off_support_are_monomial (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.GermsOffSupportAreMonomial.{u} p := by
  intro sB Bs s X ρ hOv _hCl K W ν hK hW UB _ _ _ Kf _ _ _ MB MV MW B hPk w U hw f hV
  have hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB) := hPk.1.2.1
  have hC2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MV MW (ν ∣_ ρ ⁻¹ᵁ UB) := hPk.2
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MW ((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.compatible_comp MB MV MW _ _ hC1 hC2
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominates_of_compatible MB MW _ hC w
  have hXe : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X = MB.pointSpace := hPk.1.2.2.1
  have hπe : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π = MB.idealOfSheaf (Bs.X.π.comap UB.ι) := hPk.1.2.2.2.1
  rw [hXe, hπe]
  have hwι : w ∈ (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ U := hw
  have ht : ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap w).hom ((W.presheaf.germ U _ hw).hom f) =
      ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).presheaf.germ _ w hwι).hom (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.app U).hom f) :=
    Scheme.Hom.germ_stalkMap_apply _ _ _ _ _
  have key : ∀ q : Spec ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).presheaf.stalk w),
      ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap w).hom ((W.presheaf.germ U _ hw).hom f) ∈ q.asIdeal →
      (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).fromSpecStalk w).base q) ∈
        ((X.π.comap ν).support : Set W) := by
    intro q hq
    rw [ht] at hq
    have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.fromSpecStalk_mem_basicOpen_iff w _ hwι _ q).not.mpr (not_not.mpr hq)
    have h1' : (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).fromSpecStalk w).base q) ∉ W.basicOpen f := by
      intro hm
      have hm' : ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).fromSpecStalk w).base q ∈ (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ W.basicOpen f := hm
      rw [Scheme.preimage_basicOpen] at hm'
      exact h1 hm'
    have hsp : ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).fromSpecStalk w).base q ⤳ w := by
      have : ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).fromSpecStalk w).base q ∈
          Set.range ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).fromSpecStalk w).base := ⟨q, rfl⟩
      rw [Scheme.range_fromSpecStalk] at this
      exact this
    exact hV _ (hsp.map (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.continuous) h1'
  have hcomm : ((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)) ≫ UB.ι = (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι ≫ ν ≫ ρ := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  have transfer : ∀ x : (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}),
      (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base x ∈ ((X.π.comap ν).support : Set W) →
      ((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)).base x ∈ ((Bs.X.π.comap UB.ι).support : Set UB) := by
    intro x hx
    rw [Scheme.IdealSheafData.support_comap] at hx ⊢
    have hx' : ν.base ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base x) ∈ (X.π.support : Set X.V) := hx
    rw [hOv.2.1, Scheme.IdealSheafData.support_comap] at hx'
    show UB.ι.base (((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)).base x) ∈ (Bs.X.π.support : Set Bs.X.V)
    have e := congrArg (fun φ => φ.base x) hcomm
    simp only [Scheme.Hom.comp_apply] at e
    simp only [Scheme.Hom.comp_apply]
    rw [e]
    exact hx'
  have hmem_t : ∀ y : (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).presheaf.stalk w, MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom y) ∈ MW.point w :=
    fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.stalkToField_mem_point MW w y
  refine ⟨hmem_t _, ?_, fun h hh => ?_⟩
  · intro h0
    obtain ⟨s', BW, hcrs⟩ := hW
    have hnd : IsNowhereDense (((X.π.comap ν).support : Set W)) := hcrs.2.2.2.2.2.2.1
    have ht0 : ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap w).hom ((W.presheaf.germ U _ hw).hom f) = 0 := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField_injective MW w
      rw [map_zero]; exact h0
    have hgen : genericPoint (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}) ⤳ w :=
      (genericPoint_spec (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u})).specializes (Set.mem_univ w)
    have : genericPoint (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}) ∈
        Set.range ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).fromSpecStalk w).base := by
      rw [Scheme.range_fromSpecStalk]; exact hgen
    obtain ⟨Q, hQ⟩ := this
    have hZ := key Q (by rw [ht0]; exact Q.asIdeal.zero_mem)
    rw [hQ] at hZ
    have hsub : ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : W.Opens) : Set W) ⊆ ((X.π.comap ν).support : Set W) := by
      intro y hy
      have hy' : (⟨y, hy⟩ : (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u})) ∈
          closure {genericPoint (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u})} := by
        rw [(genericPoint_spec (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u})).def]; trivial
      have := (closure_mono (Set.singleton_subset_iff.mpr hZ)).trans_eq
        ((X.π.comap ν).support.isClosed.closure_eq)
      apply this
      have hc := ContinuousWithinAt.mem_closure_image ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.continuous.continuousWithinAt) hy'
      rw [Set.image_singleton] at hc
      exact hc
    have hint := interior_mono hsub
    have hnd' : interior (((X.π.comap ν).support : Set W)) = ∅ := by
      have h := hnd
      unfold IsNowhereDense at h
      rwa [(X.π.comap ν).support.isClosed.closure_eq] at h
    have hw' : (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base w ∈ interior (((X.π.comap ν).support : Set W)) := by
      apply hint
      rw [(ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : W.Opens).isOpen.interior_eq]
      exact w.2
    rw [hnd'] at hw'
    exact hw'
  · obtain ⟨V, hV, U0, hw0, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.exists_affineOpens_le_preimage ((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)) w
    have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.pullback_idealOfSheaf_subset_point MB MW _ hC w hd (Bs.X.π.comap UB.ι) V hV U0 hw0 e
    obtain ⟨y, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.mem_point_iff MW).mp (hsub hh)
    have hy := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.mem_pullback_iff_mem_map_germ MB MW _ hC w hd (Bs.X.π.comap UB.ι) V hV U0 hw0 e y).mp hh
    set t := ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap w).hom ((W.presheaf.germ U _ hw).hom f) with htdef
    have hJ : (((Bs.X.π.comap UB.ι).ideal V).map (((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)).appLE V U0 e).hom).map
        ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).presheaf.germ U0 w hw0).hom ≤ (Ideal.span {t}).radical := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro j hj
      simp only [Ideal.mem_comap]
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro q ⟨hq1, hq2⟩
      let Q : Spec ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).presheaf.stalk w) := ⟨q, hq2⟩
      have htq : t ∈ Q.asIdeal := hq1 (Ideal.mem_span_singleton_self t)
      have hB := transfer _ (key Q htq)
      have hj0 : ((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)).base
          (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u}).fromSpecStalk w).base Q) ∉ (UB : Scheme.{u}).basicOpen j :=
        (Scheme.mem_zeroLocus_iff _ _ _).mp ((Scheme.IdealSheafData.mem_support_iff.mp hB) V) j hj
      by_contra hn
      apply hj0
      have hm := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.fromSpecStalk_mem_basicOpen_iff w U0 hw0 _ Q).mpr hn
      rw [Scheme.basicOpen_appLE] at hm
      exact hm.2
    obtain ⟨n, hn⟩ := hJ hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    refine ⟨hmem_t y, n, ?_⟩
    show (MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom y)) ^ n ∈ (Submodule.span (MW.point w) {MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom t)} : Set Kf)
    have e2 : (MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom y)) ^ n = MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom c) * MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom t) := by
      rw [← map_pow, ← map_pow, ← hc, map_mul, map_mul]
    rw [e2]
    exact Submodule.mem_span_singleton.mpr ⟨⟨_, hmem_t c⟩, by simp [Subalgebra.smul_def]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_norm_matches_monomial_value_local (p : ℕ) [Fact p.Prime] (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateLocallyUnitMultiple.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.GermsOffSupportAreMonomial.{u} p) :
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ →
  ∀ K : X.V.IdealSheafData, ∀ (W : Scheme.{u}) (ν : W ⟶ X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K →
    (∃ (s' : ℕ) (BW : Fin s' → Set W), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p (ν ≫ X.str) (X.π.comap ν) BW) →
  ∀ (UB : Bs.X.V.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)] [IsIntegral (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB)] (Kf : Type u)
    [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.IsCompatibleModelTriple Bs X ρ ν UB MB MV MW B →
  ∀ χW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p, χW.IsStrict (X.π.comap ν) (fun _ : Unit => ((X.π.comap ν).support : Set W)) →
  ∀ (z : Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))) (w : (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : Scheme.{u})),
    χW.c.base z = (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base w →
  ∀ l ∈ χW.C.xs, Ideal.Quotient.mk _ (χW.C.coord l) ∈ z.asIdeal →
    ∃ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π) (MW.point w),
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ jW : χW.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χW jW →
    (∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {jW (χW.C.equation p)})))) →
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χW jW))).base x = z) →
  ∀ P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MW P χW jW →
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jW (χW.C.equation p)) (jW (χW.C.coord l)) : ℝ) = P.seminorm m := by
  intro sB Bs s X ρ hOv hCl K W ν hK hW UB _ _ _ Kf _ _ _ MB MV MW B hPk χW hχW z w hcz l hl hz0
  obtain ⟨s', BW, hcrs⟩ := hW
  obtain ⟨U, f, N, hNU, a, b, hzN, ha, hb, hV, hid⟩ :=
    hX W (ν ≫ X.str) (X.π.comap ν) s' BW hcrs χW hχW z l hl hz0
  have hwU : (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base w ∈ U := by rw [← hcz]; exact hNU hzN
  have hV' : ∀ x' : W, x' ⤳ (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base w → x' ∉ W.basicOpen f →
      x' ∈ ((X.π.comap ν).support : Set W) := by
    rw [← hcz]; exact hV
  refine ⟨_, hM sB Bs s X ρ hOv hCl K W ν hK ⟨s', BW, hcrs⟩ UB Kf MB MV MW B hPk w U hwU f hV', ?_⟩
  intro O _ _ _ Vp _ hAC hF1 jW hjW hcl P hPr
  obtain ⟨h, hR⟩ := hPr
  have hlocR : IsLocalRing (WittVector p O ⧸ Ideal.span {jW (χW.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hjW.2
  have hlocP : IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ P.dist
  have : IsLocalRing (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) :=
    inferInstanceAs (IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}))
  let φ : CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}) ⟶ CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}) :=
    CommRingCat.ofHom ((Ideal.quotEquivOfEq h).toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χW jW))
  have hA : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χW jW =
      Spec.map φ ≫ χW.c := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← Category.assoc, ← Spec.map_comp]; rfl
  have hcl' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χW jW))).base
      (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {jW (χW.C.equation p)})) = z :=
    hcl _ (IsLocalRing.isClosed_singleton_closedPoint _)
  have hAz : (Spec.map φ).base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) = z := by
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.specMap_ringEquiv_closedPoint (Ideal.quotEquivOfEq h)
    exact (congrArg (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χW jW))).base e1).trans hcl'
  have hgU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen_comp hR
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominatesAt_of_isRealPoint hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR) hgU
  have t1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR ≫ (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι = Spec.map φ ≫ χW.c := hgU.trans hA
  have hzU : χW.c.base z ∈ U := hNU hzN
  have hx' : (Spec.map φ ≫ χW.c).base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) ∈ U := by
    show χW.c.base ((Spec.map φ).base _) ∈ U
    rw [hAz]; exact hzU
  have hx : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR ≫ (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι).base
      (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) ∈ U := by
    rw [t1]; exact hx'
  obtain ⟨hmt, et⟩ := hD (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap _).hom ((W.presheaf.germ U _ hx).hom f))
  have hφ : MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap _).hom ((W.presheaf.germ U _ hx).hom f))) =
      MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap w).hom ((W.presheaf.germ U _ hwU).hom f))) := by
    have k1 := Scheme.Hom.germ_stalkMap_apply (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι U _ hx f
    have k2 := Scheme.Hom.germ_stalkMap_apply (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι U w hwU f
    refine (congrArg (fun t => MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom t)) k1).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom t)) k2).symm
    exact (congrArg MW.φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq_genericPoint _ _ _ _)).trans (congrArg MW.φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq_genericPoint _ _ _ _)).symm
  have hv : P.seminorm (MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap w).hom ((W.presheaf.germ U _ hwU).hom f)))) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ ((Scheme.stalkClosedPointTo (Spec.map φ ≫ χW.c)).hom ((W.presheaf.germ U _ hx').hom f)) := by
    rw [← hφ]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.pointValuation_eq P hmt).trans ?_
    rw [et, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normC_algebraMap Vp P.dist]
    congr 2
    have s1 : (Scheme.stalkClosedPointTo (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR)).hom
        (((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.stalkMap _).hom ((W.presheaf.germ U _ hx).hom f)) =
        (Scheme.stalkClosedPointTo (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR ≫ (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι)).hom ((W.presheaf.germ U _ hx).hom f) := by
      rw [Scheme.stalkClosedPointTo_comp]; rfl
    exact s1.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkClosedPointTo_congr t1 U hx hx' f)
  rw [hv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkClosedPointTo_comp_germ (Spec.map φ) χW.c U hx' f]
  have hzN' : (Spec.map φ).base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) ∈ N := by
    rw [hAz]; exact hzN
  have hid' := congrArg (fun y => (Scheme.stalkClosedPointTo (Spec.map φ)).hom
    (((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ N _ hzN').hom y)) hid
  simp only [map_mul] at hid'
  have cs : ∀ s0 : χW.S, (Scheme.stalkClosedPointTo (Spec.map φ)).hom
      (((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ N _ hzN').hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.chartSection χW N s0)) =
      Ideal.Quotient.mk (Ideal.span {P.ξ}) (jW s0) := by
    intro s0
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.chartSection
    rw [TopCat.Presheaf.germ_res_apply]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkClosedPointTo_specMap_germ_top φ _
  have cf : (Scheme.stalkClosedPointTo (Spec.map φ)).hom
      (((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ N _ hzN').hom
        (((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE hNU).op).hom
          ((χW.c.app U).hom f))) =
      (Scheme.stalkClosedPointTo (Spec.map φ)).hom
        (((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ (χW.c ⁻¹ᵁ U) _ hx').hom
          ((χW.c.app U).hom f)) := by
    rw [TopCat.Presheaf.germ_res_apply]
    rfl
  rw [cs, cs, cs, cf] at hid'
  have ub : IsUnit (Ideal.Quotient.mk (Ideal.span {P.ξ}) (jW b)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isUnit_chartQuotientMap χW jW z hcl' _ hb).map (Ideal.quotEquivOfEq h)
  have ua : IsUnit (Ideal.Quotient.mk (Ideal.span {P.ξ}) (jW a)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isUnit_chartQuotientMap χW jW z hcl' _ ha).map (Ideal.quotEquivOfEq h)
  have hn := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ) hid'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_mul Vp P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_mul Vp P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_of_isUnit Vp P.dist ub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_of_isUnit Vp P.dist ua, mul_one,
    one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_mk Vp P.dist] at hn
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.uNorm_congr Vp h, hn]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_norm_matches_monomial_value_of_germs (p : ℕ) [Fact p.Prime] (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateLocallyUnitMultiple.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.GermsOffSupportAreMonomial.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartNormMatchesMonomialValue.{u} p := by
  intro sB Bs s X ρ hOv hCl K W ν hK hW UB _ _ _ Kf _ _ _ MB MV MW B hPk χW hχW z w hcz l hl
  by_cases hz0 : Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) (χW.C.coord l) ∈ z.asIdeal
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_norm_matches_monomial_value_local p hX hM sB Bs s X ρ hOv hCl K W ν hK hW UB Kf MB MV MW B hPk χW hχW z w hcz l hl hz0
  · refine ⟨1, ⟨(MW.point w).one_mem, one_ne_zero, fun f hf => ?_⟩, ?_⟩
    · have hfR : f ∈ MW.point w := by
        apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.spanIn_subset_of_subset _ hf
        rintro g ⟨R0, -, hd, hg⟩
        apply hd.1
        obtain ⟨x, hx, hgx⟩ := (show g ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π R0 from hg) |> fun h => by
          have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π = MB.idealOfSheaf (Bs.X.π.comap UB.ι) := hPk.1.2.2.2.1
          rw [e] at h; exact h
        subst hx
        apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.spanIn_subset_of_subset _ hgx
        rintro y ⟨_, ⟨U, rfl⟩, _, ⟨hU, rfl⟩, ⟨a, -, rfl⟩⟩
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.stalkToField_mem_point MB x _
      refine ⟨hfR, 1, ?_⟩
      rw [pow_one]
      show f ∈ (Submodule.span (MW.point w) {(1 : Kf)} : Set Kf)
      exact Submodule.mem_span_singleton.mpr ⟨⟨f, hfR⟩, by simp [Subalgebra.smul_def]⟩
    · intro O _ _ _ Vp _ hAC hF1 jW hjW hcl P hPr
      have hlocR : IsLocalRing (WittVector p O ⧸ Ideal.span {jW (χW.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hjW.2
      have hcl' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χW jW))).base
          (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {jW (χW.C.equation p)})) = z :=
        hcl _ (IsLocalRing.isClosed_singleton_closedPoint _)
      have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isUnit_chartQuotientMap χW jW z hcl' _ hz0
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_of_isUnit Vp hjW.2 hu
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_mk Vp hjW.2] at h1
      rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp)]
      rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.equal_monomial_values_give_chart_conclusion_of_center_lift (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CenterLifts.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartNormMatchesMonomialValue.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.EqualMonomialValuesGiveChartConclusion.{u} p := by
  intro sB Bs s X ρ hOv hCl K W ν hK hW UB _ _ _ Kf _ _ _ MB MV MW B hPk O _ _ _ Vp _ hAC hF1 χ L γ hχ χ' L' γ' hχ'
    j j' hj hj' hM hz P Q hPr hQr hPt hB2
  obtain ⟨R, hR, hSG, hMono⟩ := hB2
  obtain ⟨w0, rfl⟩ := hR
  obtain ⟨hP, hPR⟩ := hPr
  obtain ⟨hQ, hQR⟩ := hQr
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MV MW (ν ∣_ ρ ⁻¹ᵁ UB) := hPk.2
  have AP := hA X.V W ν (ρ ⁻¹ᵁ UB) Kf MV MW hC O Vp P _ hPR w0 hSG.1
  have AQ := hA X.V W ν (ρ ⁻¹ᵁ UB) Kf MV MW hC O Vp Q _ hQR w0 hSG.2.1
  refine ⟨(ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base w0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isCenter_of_ringEquiv ν _ _ _ AP.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isCenter_of_ringEquiv ν _ _ _ AQ.1, ?_⟩
  intro χW hχW jW jW' hjW hjW' hIP hIQ hSC l hl
  obtain ⟨h1, e1⟩ := hIP
  obtain ⟨h1', e1'⟩ := hIQ
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hjW.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hjW'.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ P.dist
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ Q.dist
  have liftP : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (h1.trans hP)).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χW jW) ≫ ν =
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hP).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.specMap_quotEquivOfEq_comp h1 hP, ← e1]
    simp only [Category.assoc]
  have liftQ : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (h1'.trans hQ)).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χW jW') ≫ ν =
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hQ).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.specMap_quotEquivOfEq_comp h1' hQ, ← e1']
    simp only [Category.assoc]
  obtain ⟨hRP, hclP⟩ := AP.2 _ liftP
  obtain ⟨hRQ, hclQ⟩ := AQ.2 _ liftQ
  set z := (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χW jW))).base
    (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {jW (χW.C.equation p)})) with hzdef
  have hzz : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χW jW'))).base
      (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {jW' (χW.C.equation p)})) = z :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.specMap_closedPoint_eq_of_sameCentre Vp hAC χW jW jW' hjW hjW' hSC).symm
  have hcz : χW.c.base z = (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι.base w0 := by
    have h := hclP (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))
      (IsLocalRing.isClosed_singleton_closedPoint _)
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.specMap_ringEquiv_closedPoint (Ideal.quotEquivOfEq (h1.trans hP))
    refine Eq.trans ?_ h
    rw [hzdef, ← hc]
    rfl
  obtain ⟨m, hm, hv⟩ := hB sB Bs s X ρ hOv hCl K W ν hK hW UB Kf MB MV MW B hPk χW hχW z w0 hcz l hl
  have vP := hv O Vp hAC hF1 jW hjW (fun x hx => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.eq_closedPoint_of_isClosed x hx]) P ⟨h1.trans hP, hRP⟩
  have vQ := hv O Vp hAC hF1 jW' hjW' (fun x hx => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.eq_closedPoint_of_isClosed x hx, hzz]) Q ⟨h1'.trans hQ, hRQ⟩
  have := hMono m hm
  rw [← vP, ← vQ] at this
  exact_mod_cast this.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.equal_monomial_values_give_chart_conclusion_of_unit (p : ℕ) [Fact p.Prime] (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateLocallyUnitMultiple.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.EqualMonomialValuesGiveChartConclusion.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.equal_monomial_values_give_chart_conclusion_of_center_lift p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.center_lift p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_norm_matches_monomial_value_of_germs p hX (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.germs_off_support_are_monomial p))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialChartConclusion
