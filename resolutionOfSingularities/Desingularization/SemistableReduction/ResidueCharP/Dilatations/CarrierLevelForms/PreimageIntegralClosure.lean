import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealPrincipalityConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsInImageSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.SncBlowups.StablePreimageIntegralClosure
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

theorem preimageIntegralClosureGood_of_levelModelStrictStability [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hLevelModelStrictStability : LevelModelStrictStability g) (hPreimageIntClosure : PreimageIdealIsCoherent g) : PreimageIntegralClosureGood g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' c' J' h hρ hres hJ'
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have aV := ChartAxioms.normalVarietyProperties kk
  have aI := ChartAxioms.idealSheafAxioms kk
  have aIc := ChartAxioms.integralClosureAxioms kk
  have aT := ChartAxioms.hasTorusPresentations kk
  have aK := ChartAxioms.coeffPreservationProperties kk
  have hJ'idl : Desingularization.LogRegularModels.IsCoherentIdeal F'.X J' := hJ'.1.1
  have hJicl : ∀ R' : Subalgebra kk K', J' R' ⊆ Desingularization.LogRegularModels.integralClosureIdeal R' (J' R') :=
    fun R' x hx => aIc.span.2.2.1 (Submodule.subset_span hx)
  refine ⟨hPreimageIntClosure A L 𝔰 G Y ξ φ K' ρ F' c' _ h hρ hres (aIc.idl hJ'idl), ⟨1, fun S _ => ?_⟩, ?_⟩
  · rw [pow_one]
    refine ⟨VerticalResolutionHypotheses.uniformizerForm_mem S, fun hm R' _ _ => ?_⟩
    have h0 : ρ ⟨L.uniformizerForm, hm⟩ = 0 := (hρ.ker _).2 h.str.1
    show ρ ⟨L.uniformizerForm, hm⟩ ∈ Desingularization.LogRegularModels.integralClosureIdeal R' (J' R')
    rw [h0]
    exact Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.zero_mem_integralClosureIdeal _ _
  · intro S hS p hp f hf e
    obtain ⟨hfS, hfP⟩ := hf
    obtain ⟨c, hcS, hce⟩ := (hLevelModelStrictStability A L 𝔰 h.ok h.mod).1 S (h.op.1 hS) p hp f hfS e
    refine ⟨c, ⟨hcS, fun hcξ R' hR' hBel => ?_⟩, hce⟩
    have hR'F : R' ∈ F'.X := hres.X_eq ▸ hR'
    have hfξ : f ∈ ξ := hBel.2.1 hfS
    obtain ⟨q', hq', hind⟩ := hres.down R' S hR'F hBel p hp
    have hkR' : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q'.τ (R' : Set K') := by
      rcases hq' with rfl | ⟨m', -, hq'⟩
      · exact aT.keeps_sp c'.isTor F'.inv R' hR'F
      · exact Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.preservesCoeffs_of_mem_presentationsAt aB aV aK F'.var m' hR'F hq'
    have hkicl : (∀ g ∈ J' R', Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R' (J' R')) (q'.τ g)) →
        Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q'.τ (Desingularization.LogRegularModels.integralClosureIdeal R' (J' R')) := by
      intro hg
      obtain ⟨O', hO', hR'O', -⟩ := aV.pt F'.var hR'F
      obtain ⟨-, hnorm, -, hnoeth, -⟩ := aB.pt ⟨O', hO', hR'O'⟩
      exact aK.kicl q'.τ hnoeth hnorm hkR' (Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.subset_and_spanIn_eq_of_isCoherentIdeal aV aI F'.var hJ'idl hR'F).1 hg
    have hkeep : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q'.τ (Desingularization.LogRegularModels.integralClosureIdeal R' (J' R')) := by
      rcases hq' with rfl | ⟨m', hm', hq'⟩
      · exact hkicl fun g hg d => hJicl R' ((aT.invIdl_iff c'.isTor F'.inv hJ'idl).1 hJ'.1.2.1 R' hR'F g hg d)
      · exact hkicl (hJ'.2 m' hm' R' hR'F q' hq')
    obtain ⟨hN, -, -, hco⟩ := hind
    obtain ⟨c₁, hc₁, hc₁'⟩ := hco ⟨f, hfξ⟩ e
    have hc : (⟨c, hcξ⟩ : ξ) = c₁ := Subtype.ext (L.incl.injective (by rw [hc₁]; exact hce))
    show ρ ⟨c, hcξ⟩ ∈ Desingularization.LogRegularModels.integralClosureIdeal R' (J' R')
    rw [hc, ← hc₁']
    exact hkeep _ (hfP hfξ R' hR' hBel) _

end Desingularization.SemistableReduction.LevelIdeals
