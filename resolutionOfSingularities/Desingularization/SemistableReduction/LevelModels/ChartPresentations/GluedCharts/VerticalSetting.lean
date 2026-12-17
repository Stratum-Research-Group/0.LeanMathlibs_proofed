import Desingularization.SemistableReduction.LevelModels.StableIdeals.VerticalResolutionIdeal
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.CutOutByBoundary
import Desingularization.SemistableReduction.SncBlowups.StarredIdeal
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.ClosureAndGluingProperties
import Desingularization.SemistableReduction.SncBlowups.CutStratumFrameDefs
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses IsStableUnderIdealOps
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
universe u

namespace VerticalSetting
section
variable {k : Type u} [Field k]

theorem toChartFamily_isStable_iff {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}
    (c : Desingularization.SemistableReduction.BallPresentations.PresentationChain F V) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} : c.toChartFamily.IsStable W J ↔ c.IsStable W J := by
  constructor
  · rintro ⟨hq, hm⟩
    exact ⟨hq, fun m hm0 => hm _ (List.mem_map.2 ⟨m, hm0, rfl⟩)⟩
  · rintro ⟨hq, hm⟩
    refine ⟨hq, fun m hm0 => ?_⟩
    obtain ⟨m₀, h₀, rfl⟩ := List.mem_map.1 hm0
    exact hm m₀ h₀

theorem uniformizer_ne_zero (hV : NormalVarietyProperties k) (B : UniformizerFrame k) {ξ : Subalgebra k B.K} (hξ : ξ ∈ B.space) : B.ϖ ≠ 0 := by
  intro h0
  obtain ⟨A, hA, hξA, hAX⟩ := hV.pt B.F.var hξ
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := B.F.idl A hA hAX
  have h1 : f ∈ B.F.π ξ := by rw [hS ξ hξA]; exact Submodule.subset_span hfS
  rw [B.hπ] at h1
  change f ∈ (Submodule.span ξ {B.ϖ} : Set B.K) at h1
  rw [h0, Submodule.span_zero_singleton] at h1
  exact hf0 ((Submodule.mem_bot _).1 h1)

theorem ne_top_of_uniformizer_mem_nonUnits (hV : NormalVarietyProperties k) {B : UniformizerFrame k} {ξ : Subalgebra k B.K} (hξ : ξ ∈ B.space) (hv : B.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ) : ξ ≠ ⊤ := by
  rintro rfl
  exact hv.2 ⟨Algebra.mem_top, uniformizer_ne_zero hV B hξ, Algebra.mem_top⟩

theorem cutWithBoundaryIdeals_of_isSncCutWithBoundaryIdeals {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {ϖ : K} {ξ R : Subalgebra k K} {r : ℕ}
    {E : Fin r → Desingularization.LogRegularModels.IdealSheaf k K} (h : Desingularization.SemistableReduction.LevelSubrings.IsSncCutWithBoundaryIdeals π ϖ ξ R E) : CutWithBoundaryIdeals π ξ R E 0 := by
  obtain ⟨C, hr, h1, h2, h3, -⟩ := h
  refine ⟨C, ⟨Fin.elim0, fun a => Fin.elim0 a⟩, hr, h1, ?_, h3⟩
  simp only [Set.range_eq_empty, Set.union_empty]
  exact h2

theorem closureSncHypotheses_of_verticalSetting (hV : NormalVarietyProperties k) {B : UniformizerFrame k} {ξ : Subalgebra k B.K} {r : ℕ} {E : Fin r → Desingularization.LogRegularModels.IdealSheaf k B.K}
    {φ σ : Desingularization.LogRegularModels.IdealSheaf k B.K} (h : Desingularization.SemistableReduction.LevelSubrings.VerticalSetting B ξ r E φ σ) : ClosureSncHypotheses B ξ r 0 E φ σ where
  mem := h.mem
  ne := ne_top_of_uniformizer_mem_nonUnits hV h.mem h.vert
  inv := h.inv
  phi := h.phi
  unit := h.unit
  sig := h.sig
  le := h.le
  E_st := h.E_st
  cut := fun R hR hle hu => cutWithBoundaryIdeals_of_isSncCutWithBoundaryIdeals (h.cut R hR hle hu)
  rc := Or.inl rfl
  snc := fun R hR hu => ⟨h.snc R hR hu, rfl⟩

end
end VerticalSetting
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.VerticalSetting

theorem restrictionIdealIsStablePrincipal_of_goodNearSigma {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hRS : RestrictionPreservesStability k)
    (hSG : GoodNearSigma k) : Desingularization.SemistableReduction.LevelSubrings.RestrictionIdealIsStablePrincipal k := by
  intro B ξ r E φ σ K' _ _ F' c' ρ h hres
  have hS := closureSncHypotheses_of_verticalSetting hV h
  have hX : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hσI : Desingularization.LogRegularModels.IsCoherentIdeal B.space σ := h.sig.1.1.1
  have hRS' := hRS B K' F' c'.toChartFamily ξ ρ φ hres h.phi.1 h.inv
  have hσst := hRS'.1 σ h.sig.1 fun R hR f hf =>
    mem_radical_of_mem (subset_of_isCoherentIdeal hV hI hX hσI hR (h.le R hR hf)) (h.le R hR hf)
  have hSG' := hSG B ξ r 0 E φ σ K' F' c'.toChartFamily ρ hS hres
  exact ⟨(toChartFamily_isStable_iff c').1 hσst, fun R hR => (hSG'.1 R hR).1, fun R hR hu => ((hSG'.1 R hR).2 hu).1⟩

theorem existsVerticalDilatation_of_monomialIdealProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k)
    (hN2 : NormalizedBlowupProperties k) (hSO : StableUnderAddMulPow k) (hRS : RestrictionPreservesStability k) (hSG : GoodNearSigma k) (hGS : GluedChartSnc k) (hStrictStability : StrictStabilityProperties k)
    (hMonomialIdeal : MonomialIdealProperties k) (hStrictlyStable : Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties k) (hMonoF : Desingularization.SemistableReduction.SingularLocusIdeals.MonomialIdealProperties k) : Desingularization.SemistableReduction.LevelSubrings.ExistsVerticalDilatation k := by
  intro B ξ r E φ σ K' _ _ F' c' ρ a h hres pp ha hanbl hamono
  have hS := closureSncHypotheses_of_verticalSetting hV h
  have hX : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hRS' := hRS B K' F' c'.toChartFamily ξ ρ φ hres h.phi.1 h.inv
  have hSG' := hSG B ξ r 0 E φ σ K' F' c'.toChartFamily ρ hS hres
  let T : Desingularization.SemistableReduction.Cubes.LocalizedFrame k := ⟨K', B.j, F', c', pp⟩
  have hXB : Desingularization.LogRegularModels.IsNormalVariety F'.X := F'.var
  have haI : Desingularization.LogRegularModels.IsCoherentIdeal F'.X a := ha.1.1
  have ha1 : T.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) := ((hStrictlyStable T).2.1 a ha).1
  have hnbl : Desingularization.LogRegularModels.normalizedBlowup F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) = Desingularization.LogRegularModels.normalizedBlowup F'.X a :=
    hN2.icl hXB (hIc.idl haI) haI fun R _ => (hIc.span (R := R) (I := a R)).2.2.2
  obtain ⟨s₁, d, e, hsnc⟩ := hGS B ξ r 0 E φ σ K' F' c'.toChartFamily ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) hS hres ha1.1
    (by rw [hnbl]; exact hanbl) (Or.inl rfl)
  have ha1' : c'.toChartFamily.IsStable F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) := (toChartFamily_isStable_iff c').2 ha1
  have hSO' := hSO K' B.j F' c'.toChartFamily
  have hπ'st : c'.toChartFamily.IsStable F'.X F'.π := hSO'.1
  have hPst : c'.toChartFamily.IsStable F'.X (mulIdeal (powIdeal F'.π s₁) (powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) d)) :=
    (hSO'.2 _ _ ((hSO'.2 _ _ hπ'st hπ'st).2.2 s₁) ((hSO'.2 _ _ ha1' ha1').2.2 d)).2.1
  obtain ⟨hJ0st, hJ0sst, hJ0cl⟩ := hRS'.2 _ hPst
  set P := mulIdeal (powIdeal F'.π s₁) (powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) d) with hPdef
  set J0 := preimageIdeal B.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal P) with hJ0def
  have hJ0I : Desingularization.LogRegularModels.IsCoherentIdeal B.space J0 := hJ0st.1.1
  have hclI : Desingularization.LogRegularModels.IsCoherentIdeal B.space (closureIdeal ξ) := (hI.closure hX hS.mem hS.ne).1
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal B.space φ := hS.phi.1.1.1
  have hECoherent : ∀ i, Desingularization.LogRegularModels.IsCoherentIdeal B.space (E i) := fun i => (hS.E_st i).1.1.1
  have hX2I : Desingularization.LogRegularModels.IsCoherentIdeal B.space (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) :=
    (hI.ops (hI.ops ((hI.ops hJ0I hJ0I).2.2.1 e) hclI).1 ((hI.ops hJ0I hJ0I).2.2.1 (e + 2 * e))).2.1
  have hX1I := isCoherentIdeal_add_sum hV hI hX E hECoherent hX2I
  have hJI : Desingularization.LogRegularModels.IsCoherentIdeal B.space (weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := (hI.ops hJ0I hX1I).1
  have hSBA := hStrictStability B
  have hJ0ss : IsStrictlyStable B.c J0 := hJ0sst
  have hsst : IsStrictlyStable B.c (weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := by
    have hops := hSBA.2.2.2.2.1
    have hEs : IsStrictlyStable B.c (sumIdeal E) := hSBA.2.2.2.2.2.1 r E fun i => hSBA.2.2.1 _ (hS.E_st i)
    have h2 : IsStrictlyStable B.c (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) :=
      (hops _ _ (hops _ _ ((hops _ _ hJ0ss hJ0ss).2.2 e) hS.inv).1 ((hops _ _ hJ0ss hJ0ss).2.2 (e + 2 * e))).2.1
    exact (hops _ _ hJ0ss (hops _ _ hEs h2).2.1).1
  have hπφ : ∀ R ∈ B.space, B.F.π R ⊆ Desingularization.LogRegularModels.radical R (J0 R) := by
    intro R hR f hf
    have hpull : Desingularization.LogRegularModels.pullback B.space B.F.π R = B.F.π R := hI.pull_self hX B.F.idl hR
    have h1 : f ∈ Desingularization.LogRegularModels.radical R (φ R) := hS.phi.1.1.2.2 R hR (by rw [hpull]; exact hf)
    obtain ⟨hfR, n, hn⟩ := h1
    rw [spanIn_eq_self_of_isCoherentIdeal hV hI hX hφI hR] at hn
    obtain ⟨-, n', hn'⟩ := (hJ0cl R hR).2 hn
    refine ⟨hfR, n * n', ?_⟩
    rw [pow_mul]; exact hn'
  have hcos := isCosupportedIn_weightedBlowupIdeal hV hI hX (E := sumIdeal E) e (2 * e) hJ0I hπφ hclI hX1I
  have hJst : B.IsStableIdeal (weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := hSBA.1 _ hJI hcos hsst
  have hone : ∀ R ∈ B.space, (1 : B.K) ∈ J0 R → (1 : B.K) ∈ weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e) R :=
    fun R _ h => one_mem_weightedBlowupIdeal e (2 * e) h
  have hφ1 : ∀ R ∈ B.space, (1 : B.K) ∈ φ R → (1 : B.K) ∈ J0 R := fun R hR h =>
    one_mem_of_one_mem_radical (spanIn_eq_self_of_isCoherentIdeal hV hI hX hJ0I hR) ((hJ0cl R hR).2 h)
  have hmono1 : ∀ R ∈ B.space, (1 : B.K) ∈ J0 R → Desingularization.LogRegularModels.IsMonomialIdeal B.F.π (weightedBlowupIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) R :=
    fun R hR h => isMonomialIdeal_of_one_mem (subset_of_isCoherentIdeal hV hI hX B.F.idl hR) (subset_of_isCoherentIdeal hV hI hX hJI hR)
      (spanIn_eq_self_of_isCoherentIdeal hV hI hX hJI hR) (hone R hR h)
  refine ⟨s₁, d, e, hJst, hsst, fun R hR h => hone R hR (hφ1 R hR h), hsnc, ?_⟩
  intro R hR hle
  by_cases hσ1 : (1 : B.K) ∈ σ R
  · exact hmono1 R hR (hφ1 R hR (hle hσ1))
  by_cases hRξ : R ≤ ξ
  swap
  · exact hmono1 R hR ((hJ0cl R hR).1 ⟨R.one_mem, fun h => absurd h hRξ⟩)
  obtain ⟨hR'X, hclM, hsumM, hσπ, hpre⟩ := hSG'.2 R hR hRξ hσ1
  have hσ' := hσπ hle
  have hgoodR' : Desingularization.LogRegularModels.IsLogRegular F'.π (residueImage ρ R) := by
    by_cases h' : (1 : K') ∈ restrictIdeal B.space ρ σ (residueImage ρ R)
    · exact F'.reg _ hR'X (hσ' h')
    · exact ((hSG'.1 _ hR'X).2 h').1
  have hMB := hMonoF T
  have haM : Desingularization.LogRegularModels.IsMonomialIdeal F'.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) (residueImage ρ R) := hamono _ hR'X hσ'
  have hπM : Desingularization.LogRegularModels.IsMonomialIdeal F'.π F'.π (residueImage ρ R) := hMB.2.2.2.2.1 F'.π hπ'st.1 _ hR'X (pp _ hR'X)
  have hops' := hMB.2.2.2.1 _ hR'X
  have hPM : Desingularization.LogRegularModels.IsMonomialIdeal F'.π P (residueImage ρ R) :=
    (hops' _ _ ((hops' _ _ hπM hπM).2.2 s₁) ((hops' _ _ haM haM).2.2 d)).1
  have hiPM : Desingularization.LogRegularModels.IsMonomialIdeal F'.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal P) (residueImage ρ R) := (hMB.2.2.1 P hPst.1 _ hR'X hgoodR' hPM).1
  have hJ0M : Desingularization.LogRegularModels.IsMonomialIdeal B.F.π J0 R := hpre _ (hIc.idl hPst.1.1) hiPM
  have hopsA := (hMonomialIdeal B).2.2.2.1 R hR
  have h2 : Desingularization.LogRegularModels.IsMonomialIdeal B.F.π (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) R :=
    (hopsA _ _ (hopsA _ _ ((hopsA _ _ hJ0M hJ0M).2.2 e) hclM).1 ((hopsA _ _ hJ0M hJ0M).2.2 (e + 2 * e))).2.1
  exact (hopsA _ _ hJ0M (hopsA _ _ hsumM h2).2.1).1

end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
