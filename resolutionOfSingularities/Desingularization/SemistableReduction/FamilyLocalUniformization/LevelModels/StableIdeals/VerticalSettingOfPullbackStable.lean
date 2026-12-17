import Desingularization.SemistableReduction.LevelModels.StableIdeals.SeparatingBlowup
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.InvariantOpenLevelFrame
import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.StratumGenericPoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.Strata.StratumClosureCutOverAlgClosed
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open scoped BigOperators
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
universe u

def SigmaPullbackStable (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (l : List (Subalgebra kk B.K))
    (ξ : Subalgebra kk B.K) (r : ℕ) (I₂ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F')
    (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ) (fx : Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' B.ϖ) (uv : Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' B.ϖ) (α : Fin r → Fin N),
    Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → 0 < r →
    (∀ ξ' ∈ l, ∃ r', 0 < r' ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r') → (∀ ξ' r', r < r' → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r' → ξ' ∈ l) →
    Desingularization.SemistableReduction.LevelSubrings.IsSeparatingBlowup B φ I l ξ I₂ → F'.X = Desingularization.SemistableReduction.LevelSubrings.phiLeClosureLocus B φ I l I₂ → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I₂ →
    Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) (fun m => Desingularization.LogRegularModels.pullback B.space (E m)) →
    B.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) →
    (∀ R ∈ B.space, R ≤ ξ → (1 : B.K) ∈ φ R → (∀ ξ' r', r < r' → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r' → ¬ R ≤ ξ') →
      Desingularization.SemistableReduction.LevelSubrings.IsSncCutWithBoundaryIdeals B.F.π B.ϖ ξ R (fun i => E (α i))) →
    (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv).IsStableIdeal (Desingularization.SemistableReduction.LevelSubrings.pullbackClosureIdealProd B I l)

theorem verticalSettingOnPhiLeClosureLocus_of_sigmaPullbackStable (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (hSig : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SigmaPullbackStable kk) :
    Desingularization.SemistableReduction.LevelSubrings.VerticalSettingOnPhiLeClosureLocus kk := by
  intro B φ N E I l ξ r I₂ F' c' pp hπ fx uv α hG hI hIso hstr hr hl hdeep hS hX hLoc hG' hv hss hcut
  have hξX : ξ ∈ F'.X := hX ▸ hS.familyProperties
  have hπe : F'.π = B.F.π := hπ.trans B.hπ.symm
  have hone : ∀ R ∈ F'.X, (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ R ↔ R ∈ B.space ∧ (1 : B.K) ∈ φ R := fun R hR =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_pullback_iff p kk B φ E I₂ (Desingularization.SemistableReduction.LevelSubrings.phiLeClosureLocus B φ I l I₂) hG hS.st hS.iso hS.openP.1 R (hX ▸ hR)
  refine
    { mem := (show ξ ∈ F'.X from hX ▸ hS.familyProperties)
      vert := hv
      pos := hr
      inv := ?_
      phi := ⟨hG'.set.1.phi, fun R hR => (hG'.set.2 R hR).1⟩
      unit := ?_
      sig := ⟨hSig B φ N E I l ξ r I₂ F' c' pp hπ fx uv α hG hI hIso hstr hr hl hdeep hS hX hLoc hG' hv hss hcut,
        fun R hR => (hS.fd R (hX ▸ hR)).1⟩
      le := fun R hR => (hX ▸ hR : R ∈ Desingularization.SemistableReduction.LevelSubrings.phiLeClosureLocus B φ I l I₂).2
      E_st := fun i => ⟨hG'.set.1.st (α i), fun R hR => (hG'.set.2 R hR).2 (α i)⟩
      cut := ?_
      snc := ?_
      noUnitRadius := ?_ }
  · have hst' : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) ξ r := by
      refine ⟨hξX, (hone ξ hξX).2 ⟨hstr.1, hstr.2.1⟩, ?_⟩
      show ∃ C : Desingularization.LogRegularModels.LogCoordinates ξ (F'.π ξ), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧ C.c = 0 ∧ C.r = r
      rw [hπe]
      exact hstr.2.2
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumClosureCut_of_isAlgClosed p kk (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) N (fun m => Desingularization.LogRegularModels.pullback B.space (E m)) ξ r hG' hst' hr).2.1
  · exact (hone ξ (show ξ ∈ F'.X from hX ▸ hS.familyProperties)).2 ⟨hstr.1, hstr.2.1⟩
  · intro R hR hle h1
    obtain ⟨hRX, h1'⟩ := (hone R hR).1 h1
    have hRA : R ∈ Desingularization.SemistableReduction.LevelSubrings.phiLeClosureLocus B φ I l I₂ := hX ▸ hR
    have hno : ∀ ξ' r', r < r' → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r' → ¬ R ≤ ξ' := fun ξ' r' hrr hst hR' =>
      hS.fb R hRA.1 ξ' (hdeep ξ' r' hrr hst) hR' hRA
    have hc := hcut R hRX hle h1' hno
    have hpe : ∀ i, Desingularization.LogRegularModels.pullback B.space (E (α i)) R = E (α i) R := fun i =>
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).pull_self B.F.var (hG.set.1.st (α i)).1.1 hRX
    show Desingularization.SemistableReduction.LevelSubrings.IsSncCutWithBoundaryIdeals F'.π B.ϖ ξ R (fun i => Desingularization.LogRegularModels.pullback B.space (E (α i)))
    rw [hπ, ← B.hπ]
    obtain ⟨C, h, h1, h2, h3, h4⟩ := hc
    exact ⟨C, h, h1, h2, fun i => by show Desingularization.LogRegularModels.pullback B.space (E (α i)) R = _; rw [hpe]; exact h3 i, h4⟩
  · intro R hR h1
    have h2 := (hS.fd R (hX ▸ hR)).2 h1
    have hRA : R ∈ Desingularization.SemistableReduction.LevelSubrings.phiLeClosureLocus B φ I l I₂ := hX ▸ hR
    have he : F'.π R = Desingularization.LogRegularModels.pullback B.F.X B.F.π R := by
      rw [hπ]
      show Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ R = Desingularization.LogRegularModels.pullback B.F.X B.F.π R
      rw [B.hπ]
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hRA.1
      exact (Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B.F.X B.ϖ R ⟨R₀, hR₀, hd⟩).symm
    show Desingularization.LogRegularModels.IsRegularWithNormalCrossings F'.π R
    unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings at *
    rw [he]
    exact h2
  · intro R hR hle h1 m hm q hq hu
    have hRA : R ∈ Desingularization.SemistableReduction.LevelSubrings.phiLeClosureLocus B φ I l I₂ := hX ▸ hR
    have hϖm : B.ϖ ∈ R := by
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hRA.1
      have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
      have hV := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.varietyProperties kk p 0 hE
      have hI' := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties kk p 0 hE
      have h0 : B.F.π R₀ ⊆ R₀ := Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.subset_of_mem_space hV hI' B B.F.idl hR₀
      have h1 : B.ϖ ∈ B.F.π R₀ := by rw [B.hπ]; exact Submodule.subset_span (Set.mem_singleton _)
      exact hd.1 (h0 h1)
    have hϖR : B.ϖ ∈ Desingularization.LogRegularModels.nonUnits R := ⟨hϖm, fun hu' => hv.2 ⟨hle hu'.1, hu'.2.1, hle hu'.2.2⟩⟩
    exact h1 (hG'.rad R hR hϖR m hm q hq hu)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
