import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfProperIdeal
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.NonUnitsSpanInRange
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.WeightedBlowupIdeal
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
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ExistsStableBlowupSncAlongClosure
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
universe u

theorem eq_zero_and_exists_sncLogCoord_of_one_not_mem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hSncLogCoordProperties : SncLogCoordProperties k)
    (hCB : ConsequencesOfCut k) (hTS : StratumSncForTrace k) {A : UniformizerFrame k} {ξ : Subalgebra k A.K} {r c : ℕ} {E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K}
    {φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K} {K' : Type u} [Field K'] [Algebra k K'] {ρ : ξ →ₐ[k] K'} (hS : ClosureSncHypotheses A ξ r c E φ σ)
    (hρ : IsResidueMap ξ ρ) {R : Subalgebra k A.K} (hR : R ∈ A.space) (hRξ : R ≤ ξ) (h1 : (1 : A.K) ∉ σ R) :
    c = 0 ∧ ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (φ0 : ξ), IsSncLogCoord C ∧ φ R = Desingularization.LogRegularModels.spanIn R {(φ0 : A.K)} ∧
      (∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.monomials A.F.π R) ∧ (∀ i, ∃ x ∈ Desingularization.LogRegularModels.monomials A.F.π R, E i R = Desingularization.LogRegularModels.spanIn R {x}) ∧
      closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : A.K)) ∧ IsNormal (residueImage ρ R) ∧
      (∃ C' : Desingularization.LogRegularModels.LogCoordinates (residueImage ρ R) {ρ φ0}, IsSncLogCoord C') ∧
      ∀ m' ∈ Desingularization.LogRegularModels.monomials (fun _ => {ρ φ0}) (residueImage ρ R), ∃ m : ξ, (m : A.K) ∈ R ∧ (m : A.K) ≠ 0 ∧
        A.F.π R ⊆ Desingularization.LogRegularModels.radical R {(m : A.K)} ∧ ρ m = m' := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  obtain ⟨⟨C, hsnc⟩, hc⟩ := hS.snc R hR h1
  have essOf : ∀ {R₁ : Subalgebra k A.K}, R₁ ∈ A.space → IsEssentiallyFiniteType R₁ := fun hR₁ => by
    obtain ⟨affineChart, hA0, hRA0, -⟩ := hV.pt hX hR₁
    exact ⟨affineChart, hA0.1, hA0.2.1, hRA0⟩
  have hess := essOf hR
  have hξR : ξ ∈ Desingularization.LogRegularModels.spec R := (hV.gen hX hR).2 ⟨hS.mem, hRξ⟩
  have hπR : A.F.π R ⊆ R := subset_of_isCoherentIdeal hV hI hX A.F.idl hR
  have hpull : ∀ {R₁ : Subalgebra k A.K}, R₁ ∈ A.space → Desingularization.LogRegularModels.pullback A.space A.F.π R₁ = A.F.π R₁ :=
    fun hR₁ => hI.pull_self hX A.F.idl hR₁
  obtain ⟨g, hg⟩ := hS.phi.2 R hR
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hS.phi.1.1.1
  have hgR : g ∈ R := subset_of_isCoherentIdeal hV hI hX hφI hR (by rw [hg]; exact Submodule.subset_span rfl)
  have hφξ : φ ξ = Desingularization.LogRegularModels.spanIn ξ {g} := by rw [hI.gen hX hφI hR hS.mem hRξ, hg, spanIn_spanIn_of_le hRξ]
  have hgU : Desingularization.LogRegularModels.IsUnitIn ξ g := isUnitIn_of_one_mem_spanIn (hφξ ▸ hS.unit) (hRξ hgR)
  have hπg : A.F.π R ⊆ Desingularization.LogRegularModels.radical R {g} := by
    intro f hf
    have := hS.phi.1.1.2.2 R hR (by rw [hpull hR]; exact hf)
    rw [hg, radical_spanIn (Set.singleton_subset_iff.2 hgR)] at this
    exact this
  obtain ⟨heN, -, -, -, hrad⟩ := hSncLogCoordProperties.mem C hess hsnc
  have heR : ∀ i, (C.e i : A.K) ∈ R := fun i => (heN i).1
  have heM : ∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.monomials A.F.π R := by
    intro i
    refine ⟨heR i, Units.ne_zero _, fun f hf => ?_⟩
    have h1' : f ∈ Desingularization.LogRegularModels.radical R {∏ i, (C.e i : A.K)} := by rw [← hrad]; exact subset_radical_of_subset hπR hf
    refine radical_subset_of_subset_radical (fun y hy => ?_) h1'
    rw [Set.mem_singleton_iff.1 hy]
    refine ⟨prod_mem fun j _ => heR j, 1, ?_⟩
    rw [pow_one, ← Finset.mul_prod_erase Finset.univ (fun j => (C.e j : A.K)) (Finset.mem_univ i)]
    show (C.e i : A.K) * ∏ j ∈ Finset.univ.erase i, (C.e j : A.K) ∈ Submodule.span R {(C.e i : A.K)}
    exact Submodule.mem_span_singleton.2 ⟨⟨∏ j ∈ Finset.univ.erase i, (C.e j : A.K), prod_mem fun j _ => heR j⟩,
      by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  have hxE : ∀ i, ∃ x ∈ Desingularization.LogRegularModels.monomials A.F.π R, E i R = Desingularization.LogRegularModels.spanIn R {x} := by
    intro i
    obtain ⟨x, hx⟩ := (hS.E_st i).2 R hR
    have hECoherent : Desingularization.LogRegularModels.IsCoherentIdeal A.space (E i) := (hS.E_st i).1.1.1
    have hxR : x ∈ R := subset_of_isCoherentIdeal hV hI hX hECoherent hR (by rw [hx]; exact Submodule.subset_span rfl)
    refine ⟨x, ⟨hxR, ?_, ?_⟩, hx⟩
    · rintro rfl
      obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenSubspace_self hV hX) hECoherent hR
      have hf : f ∈ E i R := by rw [hT]; exact Submodule.subset_span hfT
      rw [hx] at hf
      have hf' : f ∈ Submodule.span R {(0 : A.K)} := hf
      rw [Submodule.span_zero_singleton, Submodule.mem_bot] at hf'
      exact hf0 hf'
    · intro f hf
      have := (hS.E_st i).1.1.2.2 R hR (by rw [hpull hR]; exact hf)
      rw [hx, radical_spanIn (Set.singleton_subset_iff.2 hxR)] at this
      exact this
  choose x hxM hxE' using hxE
  have hξloc : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξR).1
  obtain ⟨Cξ, b, hr, hsξ, hclξ, hEξ⟩ := hS.cut ξ hS.mem le_rfl hS.unit
  have hEξ' : ∀ i, E i ξ = Desingularization.LogRegularModels.spanIn ξ {x i} := fun i => by
    rw [hI.gen hX (hS.E_st i).1.1.1 hR hS.mem hRξ, hxE' i, spanIn_spanIn_of_le hRξ]
  have hxN : ∀ i, x i ∈ Desingularization.LogRegularModels.nonUnits ξ := by
    intro i
    have h1 : x i ∈ E i ξ := by rw [hEξ' i]; exact Submodule.subset_span rfl
    rw [hEξ i] at h1
    have heξ := (hSncLogCoordProperties.mem Cξ (essOf hS.mem) hsξ).1 (Fin.cast hr i)
    rw [← hB.nonU_add hξloc]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 heξ) h1
  have hxS : ∀ i, x i ∈ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : A.K)) := by
    intro i
    obtain ⟨a, ha⟩ := hSncLogCoordProperties.mono C hess hsnc (x i) (hxM i).1 (hxM i).2.1 (hxM i).2.2
    exact mem_spanIn_nonUnits_inter_range hRξ C.e heR a ha (hxN i)
  have hclξξ : closureIdeal ξ ξ = Desingularization.LogRegularModels.nonUnits ξ := by
    ext f
    simp only [closureIdeal, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
  have hN : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : A.K)) := by
    apply Set.Subset.antisymm
    · intro f hf
      rw [← hclξξ, hclξ] at hf
      have hyb : Set.range (fun l => Cξ.y (b l)) = ∅ := Set.range_eq_empty_iff.2 (by rw [hc]; infer_instance)
      rw [hyb, Set.union_empty] at hf
      refine Submodule.span_le.2 (fun y hy => ?_) hf
      obtain ⟨j, rfl⟩ := hy
      have hj : (Cξ.e j : A.K) ∈ E (Fin.cast hr.symm j) ξ := by
        rw [hEξ (Fin.cast hr.symm j)]
        have hjj : Fin.cast hr (Fin.cast hr.symm j) = j := Fin.ext rfl
        rw [hjj]
        exact Submodule.subset_span rfl
      rw [hEξ'] at hj
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (hxS _)) hj
    · intro f hf
      rw [← hB.nonU_add hξloc]
      exact Submodule.span_mono Set.inter_subset_left hf
  have hcond : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (C.e i : A.K) → ∀ ξ' ∈ Desingularization.LogRegularModels.spec R, ξ' ≤ ξ → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' (C.e i : A.K) →
      ¬ Desingularization.LogRegularModels.IsUnitIn ξ' (((⟨g, hRξ hgR⟩ : ξ)) : A.K) := by
    intro i hiU ξ' hξ' hξ'ξ hni hgu
    obtain ⟨hξ'X, hRξ'⟩ := (hV.gen hX hR).1 hξ'
    have hφ' : (1 : A.K) ∈ φ ξ' := by
      rw [hI.gen hX hφI hR hξ'X hRξ', hg, spanIn_spanIn_of_le hRξ']
      show (1 : A.K) ∈ Submodule.span ξ' {g}
      exact Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hgu.2.2⟩, by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hgu.2.1⟩
    have hcut' := isCutOutByBoundary_of_cutWithBoundaryIdeals (hS.cut ξ' hξ'X hξ'ξ hφ')
    have hξsp : ξ ∈ Desingularization.LogRegularModels.spec ξ' := (hV.gen hX hξ'X).2 ⟨hS.mem, hξ'ξ⟩
    have hM := (hCB A.F.π ξ ξ' ρ r c (essOf hξ'X) hξsp hρ hcut').2.2.2.2.1
    have hπξ' : A.F.π ξ' ⊆ ξ' := subset_of_isCoherentIdeal hV hI hX A.F.idl hξ'X
    have heM' : (C.e i : A.K) ∈ Desingularization.LogRegularModels.monomials A.F.π ξ' := by
      refine ⟨hRξ' (heR i), Units.ne_zero _, ?_⟩
      rw [hI.gen hX A.F.idl hR hξ'X hRξ']
      exact spanIn_subset_radical_of_subset (fun f hf => radical_subset_radical_of_le hRξ' ((heM i).2.2 hf))
    have h2 := hM _ heM' 1 (one_mem_monomials hπξ') (by rw [div_one]; exact hiU)
    rw [div_one] at h2
    exact hni h2
  obtain ⟨hT1, hT2, hT3, hT4⟩ :=
    hTS ξ R ρ (A.F.π R) C ⟨g, hRξ hgR⟩ hess hξR hρ hsnc hN hgR hgU hπg hcond
  exact ⟨hc, C, ⟨g, hRξ hgR⟩, hsnc, hg, heM, fun i => ⟨x i, hxM i, hxE' i⟩, hT1, hT2, hT3, hT4⟩

end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ExistsStableBlowupSncAlongClosure
