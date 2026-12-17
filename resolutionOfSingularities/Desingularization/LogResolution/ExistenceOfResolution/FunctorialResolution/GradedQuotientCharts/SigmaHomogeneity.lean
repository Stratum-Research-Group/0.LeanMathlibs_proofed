import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IntegralityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.RestrictionIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.TransferredGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.WeightsOfSigma
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.SaturatedGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.SigmaHomogeneity
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
  {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_preserves_weight (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) (U : X.D.U.Ifff.subscheme.affineOpens)
    (hU : U ∈ X.D.gY.St) (U' : X.FS.affineOpens) (h : U'.1 ≤ X.σ ⁻¹ᵁ U.1) (l : ℤ) (g : Γ(X.D.U.Ifff.subscheme, U.1))
    (hg : g ∈ X.D.gY.wt U l) :
    X.FS.presheaf.map (homOfLE h).op (X.σ.app U.1 g) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ U'.1 l := by
  obtain ⟨-, -, -, -, -, -, -, -, hgY, -, -, -, -⟩ := hX.2.2.1.1
  have Hσ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_hypotheses hRS hX).1
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.mem_weight_of_sigma hRS hX
  intro V'' hV'' h1 h2
  have hV''U : V''.1 ≤ U.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.le_of_preimage_le Hσ (h1.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.preimage_complement_le X δ)) (h2.trans h)
  refine ⟨X.D.U.Ifff.subscheme.presheaf.map (homOfLE hV''U).op g, hgY.2.2.2.1 U hU V'' hV'' hV''U l g hg, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict X.σ hV''U]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict h h2 _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_homogeneous_cover (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) (y : X.FS) :
    ∃ V ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberGrading X δ).St, ∃ U ∈ X.D.gY.St, y ∈ V.1 ∧ V.1 ≤ X.σ ⁻¹ᵁ U.1 := by
  obtain ⟨-, -, -, -, -, -, -, hgN, hgY, -, hφ, -, -⟩ := hX.2.2.1.1
  obtain ⟨-, hcovσ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_hypotheses hRS hX
  have hJs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal X.D.gN (X.D.pushforwardWeightedIdeal δ) := hJ Tr κ δ E X hX
  obtain ⟨U0, hU0, WN, hWN, hzU0, hU0W⟩ := hφ.1 (X.σ.base y)
  obtain ⟨C, hC, hyC, hCU0⟩ := hcovσ U0 hU0 y hzU0
  obtain ⟨-, hCcov, hCspan⟩ := hC
  have hC1 : ∃ U ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading X.D.gN).St, C.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ U.1 :=
    ⟨WN, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_saturateGrading_charts_of_mem hWN, fun y' hy' => hU0W (hCU0 hy')⟩
  have hC3 : ∀ c : Γ(X.FS, C.1), c ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ C.1 m := by
    have hle : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace X.σ X.D.gY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement X.D.weightIdealProduct) C.1 m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ C.1 m := by
      intro m c' hc'
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.mem_weight_of_sigma hRS hX
      intro V'' hV'' h1 h2
      exact hc' V'' hV'' (h1.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.preimage_complement_le X δ)) h2
    intro c
    exact iSup_mono hle (hCspan c)
  have hC2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsCoveredByPreimages (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading X.D.gN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ)) C.1 := by
    intro y' hy'C hy'O
    have hy'OY : y' ∈ X.σ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement X.D.weightIdealProduct := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.preimage_complement_le X δ hy'O
    obtain ⟨V3, hV3, -, hV3C, hy'V3⟩ := hCcov y' hy'C hy'OY
    obtain ⟨W0, hW0, hzW0⟩ := hgN.1 (X.D.φ.base (X.σ.base y'))
    obtain ⟨l0, a, haJ, haw, hza⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.exists_homogeneous_of_mem_complement hJs hW0 hzW0 hy'O
    have hW1 : X.D.Nu.affineBasicOpen a ∈ X.D.gN.St := hgN.2.2.2.2 W0 hW0 l0 a haw
    have hW1O : X.D.Nu.basicOpen a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_le_supportComplement haJ
    obtain ⟨V4, hV4, W1', -, hzV4, hV4V3, hW1'W1, hV4W1'⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_graded_cover hgN hgY hφ hW1 hV3 (X.σ.base y') hza hy'V3
    have hV4W1 : V4.1 ≤ X.D.φ ⁻¹ᵁ X.D.Nu.basicOpen a := hV4W1'.trans (X.D.φ.preimage_mono hW1'W1)
    have hiso := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.isIso_restrict_of_le hRS hX hW1O
    have hPa : IsAffineOpen (X.D.φ ⁻¹ᵁ X.D.Nu.basicOpen a) := by
      haveI : IsAffine (X.D.Nu.basicOpen a) := (X.D.Nu.affineBasicOpen a).2
      exact IsAffine.of_isIso (X.D.φ ∣_ X.D.Nu.basicOpen a)
    let P1 : X.D.U.Ifff.subscheme.affineOpens := ⟨_, hPa⟩
    let e : Γ(X.D.Nu, X.D.Nu.basicOpen a) ≃+* Γ(X.D.U.Ifff.subscheme, P1.1) :=
      RingEquiv.ofBijective (X.D.φ.app (X.D.Nu.basicOpen a)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.app_bijective_of_isIso_restrict _ hiso)
    have hi := hgN.2.2.1 _ hW1
    haveI := hi.2
    let _ : GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading e (X.D.gN.wt (X.D.Nu.affineBasicOpen a))) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading_isInternal e _ hi.1 hi.2) (@_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading_gradedMonoid _ _ _ _ e _ hi.2)
    let _ : GradedRing (X.D.gY.wt V4) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal _ (hgY.2.2.1 V4 hV4).1 (hgY.2.2.1 V4 hV4).2
    obtain ⟨l, s, hs, hzs, hsV4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.exists_homogeneous_basicOpen (U := P1) (V := V4) hV4W1
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading e (X.D.gN.wt (X.D.Nu.affineBasicOpen a))) (X.D.gY.wt V4) (fun m b hb => by
        have hb' : e.symm b ∈ X.D.gN.wt (X.D.Nu.affineBasicOpen a) m := hb
        have h3 := hφ.2 _ hW1 V4 hV4 hV4W1 m _ hb'
        have hb2 : X.D.φ.app (X.D.Nu.affineBasicOpen a).1 (e.symm b) = b := e.apply_symm_apply b
        rw [hb2] at h3
        exact h3) (X.σ.base y') hzV4
    have hs' : e.symm s ∈ X.D.gN.wt (X.D.Nu.affineBasicOpen a) l := hs
    have hes : X.D.φ.app (X.D.Nu.basicOpen a) (e.symm s) = s := e.apply_symm_apply s
    have hpre : X.D.φ ⁻¹ᵁ X.D.Nu.basicOpen (e.symm s) = X.D.U.Ifff.subscheme.basicOpen s := by
      rw [Scheme.preimage_basicOpen, hes]
    refine ⟨X.D.Nu.affineBasicOpen (e.symm s),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_saturateGrading_charts_of_mem (hgN.2.2.2.2 _ hW1 l _ hs'), (X.D.Nu.basicOpen_le _).trans hW1O, ?_, ?_⟩
    · intro y'' hy''
      have h1 : X.σ.base y'' ∈ X.D.φ ⁻¹ᵁ X.D.Nu.basicOpen (e.symm s) := hy''
      rw [hpre] at h1
      exact hV3C (hV4V3 (hsV4 h1))
    · have h1 : X.σ.base y' ∈ X.D.φ ⁻¹ᵁ X.D.Nu.basicOpen (e.symm s) := by rw [hpre]; exact hzs
      exact h1
  have hCπ : C ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading X.D.gN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ)) := ⟨hC1, hC2, hC3⟩
  exact ⟨C, hCπ, U0, hU0, hyC, hCU0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_homogeneous_of (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.SigmaHomogeneous.{u} p := by
  intro Tr κ δ E X hX
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_homogeneous_cover hJ hRS hX, fun U hU U' _ h l g hg => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_preserves_weight hRS hX U hU U' h l g hg⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.SigmaHomogeneity
