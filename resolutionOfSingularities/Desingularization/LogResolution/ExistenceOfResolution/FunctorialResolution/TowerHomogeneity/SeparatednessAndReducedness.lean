import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NowhereDenseSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.ReducedMapDetermination
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.SeparatednessAndReducedness
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.basicOpen_param_le_off_boundary (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {V : Scheme.{u}} (a : V ⟶ Er.EE) (πV : V.IdealSheafData)
    (hπ : πV = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap a) :
    V.basicOpen (a.appTop Er.T') ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement πV := by
  intro y hy
  show y ∉ (πV.support : Set _)
  rw [hπ, Scheme.IdealSheafData.support_comap]
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
    Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq, not_not]
  rw [← Scheme.preimage_basicOpen_top] at hy
  have hy' : a.base y ∈ Er.EE.basicOpen Er.T' := hy
  rw [Scheme.mem_basicOpen_top] at hy' ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow]
  exact (hy'.pow _).mul (Er.w_unit.map _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.eq_of_comp_eq_of_reduced (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {V : Scheme.{u}} (a : V ⟶ Er.EE) [IsSeparated a] (πV : V.IdealSheafData)
    (hπ : πV = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap a)
    (hO : IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement πV).ι ≫ a)) (Z : Scheme.{u}) (b1 b2 : Z ⟶ V) (hZ : IsReduced Z)
    (hp : ∀ z : Z, ((p : ℕ) : Z.presheaf.stalk z) ≠ 0) (hb : b1 ≫ a = b2 ≫ a) : b1 = b2 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp Er.p_mem
  have hne : ∀ z : Z, Z.presheaf.germ ⊤ z trivial ((b1 ≫ a).appTop Er.T') ≠ 0 := by
    intro z hz
    apply hp z
    have := congrArg (fun s => Z.presheaf.germ ⊤ z trivial ((b1 ≫ a).appTop s)) hc
    simp only [map_mul, map_pow, map_natCast] at this
    rw [← this, hz, zero_pow (by have := Er.r0_pos; omega), zero_mul, mul_zero]
  let Y1 := Z.basicOpen ((b1 ≫ a).appTop Er.T')
  have hd : Dense (Y1 : Set Z) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.dense_basicOpen_of_germ_ne_zero _ hne
  have : IsDominant Y1.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hd⟩
  refine ext_of_isDominant_of_isSeparated a hb Y1.ι ?_
  let OY := a ⁻¹ᵁ Er.EE.basicOpen Er.T'
  have hpre : ∀ c' : Z ⟶ V, c' ≫ a = b1 ≫ a → c' ⁻¹ᵁ OY = Y1 := by
    intro c' hc'
    simp only [OY, Y1]
    rw [← Scheme.Hom.comp_preimage, hc', Scheme.preimage_basicOpen_top]
  have ha := hpre b1 rfl
  have hb' := hpre b2 hb.symm
  have hOle : OY ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement πV := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.basicOpen_param_le_off_boundary Er a πV hπ
    rwa [← Scheme.preimage_basicOpen_top] at this
  have hm : Mono (OY.ι ≫ a) := by
    rw [← Scheme.homOfLE_ι _ hOle, Category.assoc]
    infer_instance
  have hr : b1.resLE OY Y1 ha.ge = b2.resLE OY Y1 hb'.ge := by
    rw [← cancel_mono (OY.ι ≫ a), Scheme.Hom.resLE_comp_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc, hb]
  calc Y1.ι ≫ b1 = b1.resLE OY Y1 ha.ge ≫ OY.ι := (Scheme.Hom.resLE_comp_ι _ _).symm
    _ = b2.resLE OY Y1 hb'.ge ≫ OY.ι := by rw [hr]
    _ = Y1.ι ≫ b2 := Scheme.Hom.resLE_comp_ι _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.tower_map_isSeparated {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {s0 : ℕ}
    {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {J K : ∀ j, (T.level j).2.V.IdealSheafData} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ j ≤ L, IsSeparated (T.toBase j)
  | 0, _ => by show IsSeparated (𝟙 _); infer_instance
  | j + 1, hj => by
    have := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerStepProperIsoOffBoundary p Tr hR s0 X0 I L Θ D T J K hT) j (by omega)).1
    have := tower_map_isSeparated hR hT j (by omega)
    show IsSeparated (T.ν j ≫ T.toBase j)
    infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerHomogeneity.SeparatednessAndReducedness
