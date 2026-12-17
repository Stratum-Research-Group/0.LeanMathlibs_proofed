import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.SupportOfRegularSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NowhereDenseSupport
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.dense_basicOpen_of_germ_ne_zero {Y : Scheme.{u}} [IsReduced Y] (f : Γ(Y, ⊤))
    (hf : ∀ y : Y, Y.presheaf.germ ⊤ y trivial f ≠ 0) : Dense (Y.basicOpen f : Set Y) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hx⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  let O' : Y.Opens := ⟨O, hO⟩
  have h0 : Y.basicOpen (Y.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op f) = ⊥ := by
    rw [Scheme.basicOpen_res]
    ext z
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, TopologicalSpace.Opens.coe_bot,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hzb
    have hmem : z ∈ O ∩ (Y.basicOpen f : Set Y) := ⟨hz, hzb⟩
    rw [hne] at hmem
    exact hmem
  rw [AlgebraicGeometry.basicOpen_eq_bot_iff] at h0
  apply hf x
  rw [← Y.presheaf.germ_res (homOfLE (le_top : O' ≤ ⊤)) x hx, CommRingCat.comp_apply, h0, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.nowhere_dense_support_of_regular_strict (p : ℕ) [Fact p.Prime] (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.SupportNowhereDenseAlongDescent.{u} p := by
  intro Tr hTr κ E hF hA D h0
  have h0' := h0
  obtain ⟨-, h2, h3, h4, h5, -, h7, -⟩ := h0'
  obtain ⟨-, hreg, -⟩ := hRS Tr hTr κ D.Er D.U h2 h3 h4 h5
  have : ∀ x : D.U.Ifff.subscheme, IsDomain (D.U.Ifff.subscheme.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (D.U.Ifff.subscheme.presheaf.stalk x) := hreg x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1
  have : IsReduced D.U.Ifff.subscheme := isReduced_of_isReduced_stalk _
  have hsatc := h5.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsat : ∀ (V : (D.U.T2.level κ.L').2.V.affineOpens) (g : Γ((D.U.T2.level κ.L').2.V, V.1)),
      (D.U.T2.level κ.L').2.V.presheaf.map (homOfLE le_top).op (D.U.secondTowerToBase.appTop D.Er.T') * g ∈ D.U.Ifff.ideal V →
        g ∈ D.U.Ifff.ideal V := by
    intro V g hg
    obtain ⟨k, hk⟩ := (hsatc V _).mp hg
    exact (hsatc V g).mpr ⟨k + 1, by rw [pow_succ, mul_assoc]; exact hk⟩
  have htY : D.φ.appTop ((D.ν ≫ D.Er.I.subschemeι).appTop D.Er.T') =
      D.U.Ifff.subschemeι.appTop (D.U.secondTowerToBase.appTop D.Er.T') := by
    have := congrArg (fun g => g.appTop D.Er.T') h7
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this
  have hne : ∀ y : D.U.Ifff.subscheme, D.U.Ifff.subscheme.presheaf.germ ⊤ y trivial
      (D.φ.appTop ((D.ν ≫ D.Er.I.subschemeι).appTop D.Er.T')) ≠ 0 := by
    rw [htY]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.germ_ne_zero_of_regular_section _ _ hsat
  have hdense := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.dense_basicOpen_of_germ_ne_zero _ hne
  rw [IsClosed.isNowhereDense_iff D.weightIdealProduct.support.isClosed, interior_eq_empty_iff_dense_compl]
  refine hdense.mono ?_
  intro z hz hzS
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.notMem_support_of_isUnit_germ D h0 z ((Scheme.mem_basicOpen D.U.Ifff.subscheme _ z
    (show z ∈ (⊤ : D.U.Ifff.subscheme.Opens) from trivial)).mp hz) hzS

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NowhereDenseSupport
