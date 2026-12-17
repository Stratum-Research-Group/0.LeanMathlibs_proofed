import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.CenterIdealSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.SupportOperations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.WeightIdealSupport
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.map_app_map_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U0 : Y.Opens) (W : X.Opens) (h : W ≤ f ⁻¹ᵁ U0) (a : Γ(Y, ⊤)) :
    X.presheaf.map (homOfLE h).op (f.app U0 (Y.presheaf.map (homOfLE (le_top : U0 ≤ ⊤)).op a)) =
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (f.appTop a) := by
  have e1 : f.app U0 (Y.presheaf.map (homOfLE (le_top : U0 ≤ ⊤)).op a) = f.appLE ⊤ (f ⁻¹ᵁ U0) (show f ⁻¹ᵁ U0 ≤ f ⁻¹ᵁ ⊤ from le_top) a := by
    rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  rw [e1, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.rootParam_pow_mem_weight {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) (U : D.Nu.affineOpens) (hU : U ∈ D.gN.St) (l : ℕ) :
    D.Nu.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (((D.ν ≫ D.Er.I.subschemeι).appTop D.Er.T') ^ l) ∈
      D.gN.wt U (l : ℤ) := by
  obtain ⟨-, -, -, -, -, -, -, hgN, -, hhN, -, -, -⟩ := hD
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.mem_weight_of_local D.gN hgN hU _ (l : ℤ)
  intro x hx
  obtain ⟨U1, hU1, U0, hU0, hxU1, hU1le⟩ := hhN.1 x
  obtain ⟨W, hW, hxW, hWU, hWU1⟩ := hgN.2.1 U hU U1 hU1 x hx hxU1
  refine ⟨W, hW, hxW, hWU, ?_⟩
  have hmem : D.Er.EE.presheaf.map (homOfLE (le_top : U0.1 ≤ ⊤)).op (D.Er.T' ^ l) ∈
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q).wt U0 (l : ℤ) := by
    obtain ⟨Ue, hUe⟩ := hU0
    apply AddSubgroup.subset_closure
    refine ⟨Ue, hUe, 1, l, 0, by simp, ?_⟩
    simp
  have h2 := hhN.2 U0 hU0 W hW (hWU1.trans hU1le) (l : ℤ) _ hmem
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.map_app_map_top, map_pow] at h2
  convert h2 using 1
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_weightIdeal_subset {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) (l : ℕ) :
    ((D.Il l).support : Set D.U.Ifff.subscheme) ⊆
      (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, hsq, -, -, -, hhY, hwt, -⟩ := hD'
  intro y hy
  by_contra hyZ
  set tN := (D.ν ≫ D.Er.I.subschemeι).appTop D.Er.T' with htN
  have hb : D.φ.base y ∈ D.Nu.basicOpen tN := by
    rw [htN, ← Scheme.preimage_basicOpen_top]
    have e : (D.ν ≫ D.Er.I.subschemeι).base (D.φ.base y) = (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).base y := by
      rw [← hsq]; simp
    show (D.ν ≫ D.Er.I.subschemeι).base (D.φ.base y) ∈ D.Er.EE.basicOpen D.Er.T'
    rw [e]
    rw [Set.mem_preimage, Scheme.zeroLocus_singleton] at hyZ
    simpa using hyZ
  obtain ⟨U', hU', U, hU, hyU', hle⟩ := hhY.1 y
  have hw := hhY.2 U hU U' hU' hle (l : ℤ) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.rootParam_pow_mem_weight hD U hU l)
  have hmem : D.U.Ifff.subscheme.presheaf.map (homOfLE hle).op (D.φ.app U.1
      (D.Nu.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (tN ^ l))) ∈ (D.Il l).ideal U' := by
    rw [hwt l U' hU']
    exact Ideal.subset_span hw
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U') hyU', Scheme.mem_zeroLocus_iff] at hy
  apply hy _ hmem
  rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen, Scheme.basicOpen_res]
  refine ⟨hyU', hle hyU', ?_⟩
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0; simp
  · rw [Scheme.basicOpen_pow (X := D.Nu) (f := tN) h0]; exact hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_weightIdealProduct_subset {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) :
    ((D.weightIdealProduct).support : Set D.U.Ifff.subscheme) ⊆
      (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_prod_subset _ _ (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_weightIdeal_subset hD l)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.WeightIdealSupport
