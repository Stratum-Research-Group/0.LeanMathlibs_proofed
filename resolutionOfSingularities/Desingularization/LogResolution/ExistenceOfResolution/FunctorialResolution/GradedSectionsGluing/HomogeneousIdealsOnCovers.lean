import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.DirectSumDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.HomogeneousIdealsOnCovers
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_ideal_of_forall_mem_ideal_restrict {Y : Scheme.{u}} (I : Y.IdealSheafData) (U : Y.affineOpens) (a : Γ(Y, U.1))
    (h : ∀ y ∈ U.1, ∃ (W : Y.affineOpens) (hW : W.1 ≤ U.1), y ∈ W.1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom hW a ∈ I.ideal W) : a ∈ I.ideal U := by
  rw [← I.ker_subschemeι_app U, RingHom.mem_ker]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq _ _ 0 fun y hy => ?_
  have hy' : I.subschemeι y ∈ U.1 := hy
  obtain ⟨W, hWU, hyW, hmem⟩ := h _ hy'
  have hO : I.subschemeι ⁻¹ᵁ W.1 ≤ I.subschemeι ⁻¹ᵁ U.1 := fun x hx => hWU hx
  refine ⟨I.subschemeι ⁻¹ᵁ W.1, hO, hyW, ?_⟩
  rw [map_zero]
  rw [← I.ker_subschemeι_app W, RingHom.mem_ker] at hmem
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map I.subschemeι hWU a).symm.trans hmem

section
variable {X : Scheme.{u}} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_mem_ideal (hg : g.IsGradedCover) {I : X.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I) {W : X.affineOpens}
    (hW : W ∈ g.St) {a : Γ(X, W.1)} (ha : a ∈ I.ideal W) (m : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW a m ∈ I.ideal W := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem_ideal (g.wt W) (I.ideal W) (hI W hW) ha m
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent
  rwa [GradedRing.proj_apply] at key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.decompose_mem_ideal_of_isHomogeneous (hg : g.IsGradedCover) {I : X.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I) (P : X.affineOpens)
    (hcov : ∀ z ∈ P.1, ∃ W ∈ g.St, z ∈ W.1 ∧ W.1 ≤ P.1) [GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P.1)] {r : Γ(X, P.1)}
    (hr : r ∈ I.ideal P) (i : ℤ) : (decompose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P.1) r i : Γ(X, P.1)) ∈ I.ideal P := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_ideal_of_forall_mem_ideal_restrict I P
  intro z hz
  obtain ⟨W, hW, hzW, hWP⟩ := hcov z hz
  refine ⟨W, hWP, hzW, ?_⟩
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_restrictHom_coe hg (decompose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P.1) r) hW hWP i
  have hco : DirectSum.coeAddMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P.1) (decompose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P.1) r) = r :=
    DirectSum.Decomposition.left_inv r
  rw [hco] at e
  rw [← e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_mem_ideal hg hI hW (I.ideal_le_comap_ideal (U := W) (V := P) hWP hr) i

end

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.exists_chart_le_preimage {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) (U0 : E.EE.affineOpens) :
    ∀ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U0.1, ∃ W ∈ X.D.gN.St, z ∈ W.1 ∧ W.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U0.1 := by
  intro z hz
  obtain ⟨-, -, -, -, -, -, -, hgN, -, hh1, -, -, -⟩ := hX.2.2.1.1
  obtain ⟨U', hU', U, ⟨U1, hU1⟩, hzU', hle⟩ := hh1.1 z
  have hz1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).base z ∈ U1.1 := by
    have h2 := hle hzU'
    rw [hU1] at h2
    exact h2
  obtain ⟨f, hfle, hxf⟩ := U1.2.exists_basicOpen_le (V := U0.1) ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).base z, hz⟩ hz1
  let s0 : Γ(X.D.Er.EE, U.1) := X.D.Er.EE.presheaf.map (homOfLE hU1.le).op (X.D.q.app U1.1 f)
  have hs0 : s0 ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading X.D.Er X.D.q).wt U 0 := by
    apply AddSubgroup.subset_closure
    refine ⟨U1, hU1, f, 0, 0, by simp, ?_⟩
    simp [s0]
  have hmem := hh1.2 U ⟨U1, hU1⟩ U' hU' hle 0 s0 hs0
  refine ⟨X.D.Nu.affineBasicOpen _, hgN.2.2.2.2 U' hU' 0 _ hmem, ?_, ?_⟩
  · show z ∈ X.D.Nu.basicOpen _
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    refine ⟨hzU', ?_⟩
    show (X.D.ν ≫ X.D.Er.I.subschemeι).base z ∈ X.D.Er.EE.basicOpen s0
    rw [Scheme.basicOpen_res]
    refine ⟨hle hzU', ?_⟩
    rw [← Scheme.preimage_basicOpen]
    exact hxf
  · intro w hw
    change w ∈ X.D.Nu.basicOpen _ at hw
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen] at hw
    have hw2 : (X.D.ν ≫ X.D.Er.I.subschemeι).base w ∈ X.D.Er.EE.basicOpen s0 := hw.2
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen] at hw2
    exact hfle hw2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.HomogeneousIdealsOnCovers
