import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.OffCentreDensity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NowhereDenseSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.ReducedMapDetermination
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.basicOpen_le_complement_support {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er}
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) :
    (U.T2.level κ.L').2.V.basicOpen (U.secondTowerToBase.appTop Er.T') ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π := by
  intro y hy
  show y ∉ ((U.T2.level κ.L').2.π.support : Set _)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.secondTower_boundary_eq hb, Scheme.IdealSheafData.support_comap]
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
    Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq, not_not]
  rw [← Scheme.preimage_basicOpen_top] at hy
  have hy' : U.secondTowerToBase.base y ∈ Er.EE.basicOpen Er.T' := hy
  rw [Scheme.mem_basicOpen_top] at hy' ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow]
  exact (hy'.pow _).mul (Er.w_unit.map _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.reduced_maps_determined_of_regular_strict (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.ReducedMapsDetermined.{u} p := by
  intro Tr hTr κ E hE hAd D hD Z b1 b2 hZ hp hb
  obtain ⟨-, h2, h3, h4, h5, -⟩ := hD
  obtain ⟨hpr, -, -⟩ := hRS Tr hTr κ D.Er D.U h2 h3 h4 h5
  have hbase : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ D.Er D.U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.base_hypotheses_of_run hTr h2 h3 h5
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp D.Er.p_mem
  have hne : ∀ z : Z, Z.presheaf.germ ⊤ z trivial
      ((b1 ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).appTop D.Er.T') ≠ 0 := by
    intro z hz
    apply hp z
    have := congrArg (fun s => Z.presheaf.germ ⊤ z trivial ((b1 ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).appTop s)) hc
    simp only [map_mul, map_pow, map_natCast] at this
    rw [← this, hz, zero_pow (by have := D.Er.r0_pos; omega), zero_mul, mul_zero]
  let Y1 := Z.basicOpen ((b1 ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).appTop D.Er.T')
  have hd : Dense (Y1 : Set Z) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.dense_basicOpen_of_germ_ne_zero _ hne
  have : IsDominant Y1.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hd⟩
  refine ext_of_isDominant_of_isSeparated (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) hb Y1.ι ?_
  let O := D.U.secondTowerToBase ⁻¹ᵁ D.Er.EE.basicOpen D.Er.T'
  let OY := (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) ⁻¹ᵁ D.Er.EE.basicOpen D.Er.T'
  have hpre : ∀ c' : Z ⟶ D.U.Ifff.subscheme,
      c' ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase = b1 ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase → c' ⁻¹ᵁ OY = Y1 := by
    intro c' hc'
    simp only [OY, Y1]
    rw [← Scheme.Hom.comp_preimage, hc', Scheme.preimage_basicOpen_top]
  have ha := hpre b1 rfl
  have hb' := hpre b2 hb.symm
  have hOle : O ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (D.U.T2.level κ.L').2.π := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.basicOpen_le_complement_support hbase
    rwa [← Scheme.preimage_basicOpen_top] at this
  have hOim : IsOpenImmersion (O.ι ≫ D.U.secondTowerToBase) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement hbase
    rw [← Scheme.homOfLE_ι _ hOle, Category.assoc]
    infer_instance
  have hOY : OY = D.U.Ifff.subschemeι ⁻¹ᵁ O := by simp only [OY, O, Scheme.Hom.comp_preimage]
  have hk : Mono (D.U.Ifff.subschemeι ∣_ O) := by
    have hm : Mono ((D.U.Ifff.subschemeι ∣_ O) ≫ O.ι) := by
      rw [morphismRestrict_ι]; infer_instance
    exact mono_of_mono _ O.ι
  have hm : Mono (OY.ι ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) := by
    have e : OY.ι ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase =
        (D.U.Ifff.subscheme.isoOfEq hOY).hom ≫ (D.U.Ifff.subschemeι ∣_ O) ≫ O.ι ≫ D.U.secondTowerToBase := by
      rw [← Category.assoc (D.U.Ifff.subschemeι ∣_ O), morphismRestrict_ι]
      simp only [← Category.assoc]
      rw [Scheme.isoOfEq_hom_ι]
    rw [e]; infer_instance
  have hr : b1.resLE OY Y1 ha.ge = b2.resLE OY Y1 hb'.ge := by
    rw [← cancel_mono (OY.ι ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase), Scheme.Hom.resLE_comp_ι_assoc,
      Scheme.Hom.resLE_comp_ι_assoc, hb]
  calc Y1.ι ≫ b1 = b1.resLE OY Y1 ha.ge ≫ OY.ι := (Scheme.Hom.resLE_comp_ι _ _).symm
    _ = b2.resLE OY Y1 hb'.ge ≫ OY.ι := by rw [hr]
    _ = Y1.ι ≫ b2 := Scheme.Hom.resLE_comp_ι _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.ReducedMapDetermination
