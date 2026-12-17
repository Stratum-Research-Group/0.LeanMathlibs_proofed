import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.DirectSumDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.HomogeneousIdealsOnCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedIntegrality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.QuotientMapOfHomogeneous
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.normalizationCharts_of_homogeneous_of_weightZero (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightZeroSectionsDescend.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedChartsOfNormalization.{u} p := by
  intro Tr κ δ E X hX y
  obtain ⟨hUp, -, hr0, -, -, hν, -, hgN, -, hh1, -, -, -⟩ := hX.2.2.1.1
  obtain ⟨_, ⟨U0', hU0aff, rfl⟩, hyU, -⟩ :=
    E.EE.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).base y)) isOpen_univ
  let U0 : E.EE.affineOpens := ⟨U0', hU0aff⟩
  have hPa : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U0.1) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_isAffineOpen hUp.1 hν U0).2
  let P : X.D.Nu.affineOpens := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U0.1, hPa⟩
  have hcov := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.exists_chart_le_preimage hX U0
  have hI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_isInternal hgN hPa.isCompact hcov
  have hM := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_gradedMonoid hgN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U0.1)
  letI : GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal _ hI hM
  let 𝒜 : ℤ → Submodule ℤ Γ(X.D.Nu, P.1) := fun l => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1 l).toIntSubmodule
  have h1' : DirectSum.IsInternal 𝒜 := hI
  have h2' : SetLike.GradedMonoid 𝒜 :=
    { one_mem := hM.toGradedOne.one_mem, mul_mem := fun _ _ _ _ ha hb => hM.toGradedMul.mul_mem ha hb }
  letI g𝒜 : GradedRing 𝒜 := { h1'.chooseDecomposition, h2' with }
  let w : Γ(X.D.Nu, P.1) :=
    X.D.Nu.presheaf.map (homOfLE le_top).op ((X.D.ν ≫ X.D.Er.I.subschemeι).appTop X.D.Er.w)
  have hw : IsUnit w := (X.D.Er.w_unit.map _).map _
  have hw0 : w ∈ 𝒜 (-(κ.r0 : ℤ)) := by
    show ∀ W ∈ X.D.gN.St, ∀ h : W.1 ≤ P.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h w ∈ X.D.gN.wt W (-(κ.r0 : ℤ))
    intro W hWs h
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.map_globalSection_mem_weight_of_isHom hgN hh1 X.D.Er.w _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.pullbackGrading_unit_mem_weight X.D.Er X.D.q) W hWs
    rw [hr0] at this
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom le_top _) ∈ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom]
    exact this
  refine ⟨P, 𝒜, g𝒜, w, hyU, hw, hw0, ?_, ?_⟩
  · classical
    have hJ := hH Tr κ δ E X hX
    have heq : (X.D.pushforwardWeightedIdeal δ).ideal P =
        Ideal.span {s | s ∈ (X.D.pushforwardWeightedIdeal δ).ideal P ∧ ∃ l : ℤ, s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1 l} := by
      refine le_antisymm (fun r hr => ?_) (by rw [Ideal.span_le]; exact fun s hs => hs.1)
      rw [← DirectSum.sum_support_decompose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1) r]
      exact Ideal.sum_mem _ fun i _ =>
        Ideal.subset_span ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.decompose_mem_ideal_of_isHomogeneous hgN hJ P hcov hr i, i, SetLike.coe_mem _⟩
    rw [heq]
    exact Ideal.homogeneous_span 𝒜 _ (by rintro s ⟨-, l, hl⟩; exact ⟨l, hl⟩)
  · rw [Ideal.span_le]
    rintro s ⟨hs, hs0⟩
    obtain ⟨g, hg⟩ := hW Tr κ δ E X hX U0 s hs0
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isNormalizedBlowup hν
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf hUp.1
    haveI : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient; infer_instance
    have hgJ : g ∈ (X.D.weightZeroIdeal δ).ideal U0 := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.weightZeroIdeal Scheme.IdealSheafData.map
      have : QuasiCompact (((X.D.pushforwardWeightedIdeal δ) ^ κ.r0).subschemeι ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q) := by
        have : QuasiCompact (X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q) := by
          change QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D); infer_instance
        infer_instance
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
      change ((X.D.pushforwardWeightedIdeal δ) ^ κ.r0).subschemeι.app P.1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).app U0.1 g) = 0
      rw [hg, ← RingHom.mem_ker, ((X.D.pushforwardWeightedIdeal δ) ^ κ.r0).ker_subschemeι_app P]
      exact hs
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine E.EE X.D.Nu (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) (X.D.weightZeroIdeal δ) U0 P le_rfl
    rw [hc, ← hg, Scheme.Hom.app_eq_appLE]
    exact Ideal.mem_map_of_mem _ hgJ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.quotientMap_of_homogeneous_of_weightZero (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightZeroSectionsDescend.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.QuotientMapExists.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.quotientMap_of_gradedChartsOfNormalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.normalizationCharts_of_homogeneous_of_weightZero hH hW)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.QuotientMapOfHomogeneous
