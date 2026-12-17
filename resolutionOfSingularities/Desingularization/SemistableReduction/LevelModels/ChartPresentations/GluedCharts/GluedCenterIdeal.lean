import Desingularization.SemistableReduction.SncBlowups.GluedStarIdeal
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.LocalPrincipalGeneration
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.ClosureAndGluingProperties
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.CenterOnNormalizedBlowup
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.GluedChartSnc
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable IsNormalizedBlowupCenterChart IsUniqueCenterInTube IsUniqueCenterInTube.isLogRegular_of_modelBoundsTaylorNorm IsUniqueCenterInTube.le_of_isCenterInBlowup IsUniqueCenterInTube.le_of_isPrincipalSubmodule IsUniqueCenterInTube.isMonomialSubmodule_span_of_le IsUniqueCenterInTube.isMonomialSubmodule_of_isPrincipalSubmodule IsUniqueCenterInTube.exists_eq_idealNorm_and_pos_and_le IsUniqueCenterInTube.isPrincipalSubmodule_of_isCenterInBlowup IsUniqueCenterInTube.pullback_eq_span IsUniqueCenterInTube.isLogRegular_of_le_of_isMonomialSubmodule IsUniqueCenterInTube.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe IsUniqueCenterInTube.modelBoundsTaylorNorm_of_isMonomialSubmodule ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_eq_spanIn_of_generated (hB : SubalgebraSpectrumProperties k) (hId : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K}
    {B : Subalgebra k K} (hBW : Desingularization.LogRegularModels.spec B ⊆ W) {S : Set K} (hg : ∀ R ∈ Desingularization.LogRegularModels.spec B, J R = Desingularization.LogRegularModels.spanIn R S)
    {T : Subalgebra k K} (hT : IsLocalSubalgebra T) (hBT : B ≤ T) : Desingularization.LogRegularModels.pullback W J T = Desingularization.LogRegularModels.spanIn T S := by
  obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre hT hBT
  rw [hId.pull_at hW (hBW hR) hT hdom, hg R hR, spanIn_spanIn_of_le hdom.1]

theorem isGeneratedOn_sumIdeal {r : ℕ} {E : Fin r → Desingularization.LogRegularModels.IdealSheaf k K} {O : Subalgebra k K} {x : Fin r → K} (hx : ∀ i, x i ∈ O)
    (hE : ∀ i, IsGeneratedOn O (E i) {x i}) : IsGeneratedOn O (sumIdeal E) (Set.range x) := by
  refine ⟨Set.range_subset_iff.2 hx, fun R hR => ?_⟩
  show Desingularization.LogRegularModels.spanIn R (⋃ i, E i R) = _
  apply Set.Subset.antisymm
  · apply Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_spanIn_of_le le_rfl
    refine Set.iUnion_subset fun i => ?_
    rw [(hE i).2 R hR]
    exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_spanIn_of_le le_rfl (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨i, rfl⟩))
  · apply Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_spanIn_of_le le_rfl
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span (Set.mem_iUnion.2 ⟨i, ?_⟩)
    rw [(hE i).2 R hR]
    exact Submodule.subset_span rfl

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def gluedCenterIdeal (A : UniformizerFrame k) {ξ : Subalgebra k A.K} {r : ℕ} (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) {K' : Type u} [Field K'] [Algebra k K']
    (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (ρ : ξ →ₐ[k] K') (a : Desingularization.LogRegularModels.IdealSheaf k K') (s d e : ℕ) : Desingularization.LogRegularModels.IdealSheaf k A.K :=
  weightedBlowupIdeal (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d)))) (sumIdeal E) (closureIdeal ξ) e (2 * e)

set_option maxHeartbeats 800000 in
theorem eventually_isRegularWithNormalCrossings_on_chart (hB : SubalgebraSpectrumProperties k) (hI : IntegralClosureProperties k) (hId : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hRB : NormalizedClosureProperties k) (hCS : ExistsChartBlowupSnc k)
    {A : UniformizerFrame k} {ξ : Subalgebra k A.K} {r c : ℕ} {E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K} {φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {K' : Type u} [Field K'] [Algebra k K'] {F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j} {c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X} {ρ : ξ →ₐ[k] K'}
    {a : Desingularization.LogRegularModels.IdealSheaf k K'} (hS : ClosureSncHypotheses A ξ r c E φ σ) (hR : IsRestriction A.F F' A.c c' ρ φ) (ha : F'.IsAdmissibleIdeal F'.X a)
    (hsnc : ∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T)
    (hc : c = 0 ∨ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, IsPrincipalAt (Desingularization.LogRegularModels.pullback F'.X (mulInvMinorsIdeal A.space ρ y)) T) ∧
      Desingularization.LogRegularModels.IsCoherentIdeal F'.X (mulInvMinorsIdeal A.space ρ y) ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
      IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y) (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))))
    {O : Subalgebra k A.K} (hO : Desingularization.LogRegularModels.IsAffineChart O) (hOX : Desingularization.LogRegularModels.spec O ⊆ A.space) (hOξ : O ≤ ξ) {φ₀ p : A.K}
    (hφ₀O : φ₀ ∈ O) (hpO : p ∈ O) (x : Fin r → A.K) (hxO : ∀ i, x i ∈ O) (gφ : IsGeneratedOn O φ {φ₀})
    (gπ : IsGeneratedOn O A.F.π {p}) (gE : ∀ i, IsGeneratedOn O (E i) {x i}) :
    ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (gluedCenterIdeal A E F' ρ a s d e),
      O ≤ R → R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.piIdeal R := by
  have RB := hRB A.space ξ ρ A.F.var hS.mem hR.res
  obtain ⟨hξO, hNc, hNspec, hNgen⟩ := RB.2.2.2.1 O hO hOX hOξ
  have hNX : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ⊆ F'.X := fun R' hR' => by
    rw [hR.X_eq]; exact ((hNspec R').1 hR').1
  set φ' : ξ := ⟨φ₀, hOξ hφ₀O⟩ with hφ'
  have hU : Desingularization.LogRegularModels.IsUnitIn ξ φ₀ := isUnitIn_of_one_mem_spanIn (hOξ hφ₀O) (by rw [← gφ.2 ξ hξO]; exact hS.unit)
  have hρ0 : ρ φ' ≠ 0 := fun h => (hR.res.2 φ').1 h hU
  have hπN : ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)), F'.π R' = Desingularization.LogRegularModels.spanIn R' {ρ φ'} := by
    intro R' hR'
    rw [hR.π_eq R' (hNX hR'), (hNgen φ {φ₀} gφ).2 R' hR']
    congr 1; ext z; constructor
    · rintro ⟨f, hf, rfl⟩
      have : f = φ' := Subtype.ext hf
      rw [this]; rfl
    · intro hz; rw [Set.mem_singleton_iff.1 hz]; exact ⟨φ', rfl, rfl⟩
  obtain ⟨S, hSf, hSN, -, haS⟩ := ha.1 _ hNc hNX
  have hrad : ρ φ' ∈ Desingularization.LogRegularModels.radical (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S := by
    refine mem_radical_of_forall_mem_spec hB hSN fun R' hR' => ?_
    rw [← haS R' hR']
    apply ha.2.2 R' (hNX hR')
    rw [hId.pull_self F'.var F'.idl (hNX hR'), hπN R' hR']
    exact Submodule.subset_span rfl
  have hbl : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S a₀),
      T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a ∧ Desingularization.LogRegularModels.normalization (residueImage ρ O) ≤ T ∧ IsLocalSubalgebra T := fun a₀ ha₀ hne T hT =>
    ⟨((hN.charts F'.var hNX ⟨hSN, haS⟩).2 ⟨a₀, ha₀, hne, hT⟩).1,
      ((hN.charts F'.var hNX ⟨hSN, haS⟩).2 ⟨a₀, ha₀, hne, hT⟩).2, (hB.spec_iff.1 hT).1⟩
  have hsncN : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S a₀),
      Desingularization.LogRegularModels.IsRegularWithNormalCrossings (fun _ => {ρ φ'}) T := by
    intro a₀ ha₀ hne T hT
    obtain ⟨hTn, hNormalizationLe, hTl⟩ := hbl a₀ ha₀ hne T hT
    refine isRegularWithNormalCrossings_of_radical_eq ?_ (hsnc T hTn)
    rw [pullback_eq_spanIn_of_generated hB hId F'.var hNX hπN hTl hNormalizationLe, radical_spanIn]
  have hdel : c = 0 ∨ (r = 0 ∧ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ ∀ a₀ ∈ S, a₀ ≠ 0 →
      ∀ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S a₀), ∃ g, g ≠ 0 ∧
        Desingularization.LogRegularModels.spanIn T (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) = Desingularization.LogRegularModels.spanIn T {g}) := by
    rcases hc with hc0 | ⟨y, hy, hpr, hidl, hgen⟩
    · exact Or.inl hc0
    rcases hS.rc with hc0 | hr0
    · exact Or.inl hc0
    refine Or.inr ⟨hr0, y, hy, fun a₀ ha₀ hne T hT => ?_⟩
    obtain ⟨hTn, hNormalizationLe, hTl⟩ := hbl a₀ ha₀ hne T hT
    obtain ⟨g, hg⟩ := hpr T hTn
    have e := pullback_eq_spanIn_of_generated hB hId F'.var hNX (hgen O hO hOX hOξ).2 hTl hNormalizationLe
    refine ⟨g, ?_, e.symm.trans hg⟩
    rintro rfl
    obtain ⟨S', -, -, ⟨f, hfS', hf0⟩, hS'g⟩ := hidl _ hNc hNX
    obtain ⟨R', ⟨hR', hdom⟩, -⟩ := hB.centre hTl hNormalizationLe
    have hf : f ∈ Desingularization.LogRegularModels.pullback F'.X (mulInvMinorsIdeal A.space ρ y) T := by
      rw [hId.pull_at F'.var (hNX hR') hTl hdom, hS'g R' hR']
      exact Submodule.subset_span (Submodule.subset_span hfS')
    rw [hg] at hf; exact hf0 (eq_zero_of_mem_spanIn_zero hf)
  have hcut : ∀ R ∈ Desingularization.LogRegularModels.spec O, R ≤ ξ → Desingularization.LogRegularModels.IsUnitIn R ((φ' : ξ) : A.K) →
      CutWithBoundaryIdeals (fun _ => {p}) ξ R (fun i R => Desingularization.LogRegularModels.spanIn R {x i}) c := by
    intro R hR hRξ hUR
    refine exceptionalCut_congr ?_ (fun i => (gE i).2 R hR) (hS.cut R (hOX hR) hRξ ?_)
    · show Desingularization.LogRegularModels.radical R (A.F.π R) = Desingularization.LogRegularModels.radical R {p}; rw [gπ.2 R hR, radical_spanIn]
    · rw [gφ.2 R hR]; exact one_mem_spanIn_of_isUnitIn hUR
  have hpR : ∀ R ∈ Desingularization.LogRegularModels.spec O, p ∈ A.F.π R := fun R hR => by
    rw [gπ.2 R hR]; exact Submodule.subset_span rfl
  have hpφ : p ∈ Desingularization.LogRegularModels.radical O {φ₀} := by
    refine mem_radical_of_forall_mem_spec hB (Set.singleton_subset_iff.2 hφ₀O) fun R hR => ?_
    rw [← gφ.2 R hR]
    apply hS.phi.1.1.2.2 R (hOX hR)
    rw [hId.pull_self A.F.var A.F.idl (hOX hR)]; exact hpR R hR
  have hpx : ∀ i, p ∈ Desingularization.LogRegularModels.radical O {x i} := fun i => by
    refine mem_radical_of_forall_mem_spec hB (Set.singleton_subset_iff.2 (hxO i)) fun R hR => ?_
    rw [← (gE i).2 R hR]
    apply (hS.E_st i).1.1.2.2 R (hOX hR)
    rw [hId.pull_self A.F.var A.F.idl (hOX hR)]; exact hpR R hR
  obtain ⟨s₀, d₀, H⟩ := hCS O ξ ρ r c x φ' p S hO hξO hR.res hφ₀O hU hxO hpO hpφ hpx hcut hSf hSN hrad
    hsncN hdel
  refine ⟨s₀, d₀, fun s hs d hd => ?_⟩
  obtain ⟨e₀, He⟩ := H s hs d hd
  refine ⟨e₀, fun e he R hRn hOR hRξ => ?_⟩
  have hJ' : Desingularization.LogRegularModels.IsCoherentIdeal (restrictSpace A.space ρ) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d))) := by
    rw [← hR.X_eq]
    exact hI.idl (hId.ops ((hId.ops F'.idl F'.idl).2.2.1 s) ((hId.ops ha.1 ha.1).2.2.1 d)).1
  have gpre := isGeneratedOn_preimageIdeal_integralClosureIdeal hB hI hRB A.F.var hS.mem hR.res hJ' hO hOX hOξ φ' hρ0 hπN haS
  have gcl : IsGeneratedOnChart O (closureIdeal ξ) (closureIdeal ξ) := isGeneratedOn_closure hId A.F.var hS.mem hS.ne hO hOX hOξ hξO
  have gJ := isGeneratedOn_of_agreesOn (agreesOn_starIdeal (agreesOn_of_isGeneratedOn gpre) (agreesOn_of_isGeneratedOn (isGeneratedOn_sumIdeal hxO gE))
    gcl e (2 * e))
  obtain ⟨g, hgJ, hg0, hRg⟩ := (hN.charts A.F.var hOX gJ).1 ⟨hRn, hOR⟩
  have hsncR := He e he g hg0 R hgJ hRg hRξ
  refine isRegularWithNormalCrossings_of_radical_eq ?_ hsncR
  show Desingularization.LogRegularModels.radical R {p} = Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback A.F.X A.F.π R)
  rw [pullback_eq_spanIn_of_generated hB hId A.F.var hOX gπ.2 (hB.spec_iff.1 hRg).1 hOR, radical_spanIn]

end
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.GluedChartSnc
