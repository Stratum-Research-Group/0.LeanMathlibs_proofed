import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedBlowupLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
theorem span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  have hle : Submodule.span R S ≤ 1 :=
    Submodule.span_le.mpr (fun s hs => Submodule.mem_one.mpr ⟨⟨s, h hs⟩, rfl⟩)
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp (hle hx)
  exact y.2
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem chainLiftsToBlowup (hChF : ChainProperties vk) (hStabilityProperties : StabilityProperties vk) (hModel : ModelProperties vk) (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hIcl : IntegralClosureOfIdealProperties vk)
    (hBase : SpecLocalizationProperties vk) (hCoeffSpanProperties : CoeffSpanProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) (hNormBlowupUniversalProp : NormalizedBlowupUniversalProperty vk) (hMM : LogDerivativeClosureMonomial vk) (hST : LogSubmersiveTaylorSubstitution vk)
    (hLift : ChainLiftsToEquivariant vk) : ChainLiftsToBlowup vk := by
  intro K _ _ j F V W c hW hVW hVi J V' hJ hV'
  have hgood := fun R (hR : R ∈ V') =>
    hasLogCoordinates_of_mem_normalizedBlowup vk hChF hStabilityProperties hModel hVar hIdealSheafProperties hIcl hBase hCoeffSpanProperties hNormalizedBlowupProperties hNormBlowupUniversalProp hMM hST c hW hVW hVi J hJ R (hV'.1 hR)
  refine ⟨hgood, ?_⟩
  by_cases hne : V.Nonempty
  swap
  · have hV'e : ∀ R, R ∉ V' := fun R hR => by
      obtain ⟨R₀, hR₀, -⟩ := hV'.1 hR; exact hne ⟨R₀, hR₀⟩
    exact hLift (W := W) F V' c hW hVW hVi ⟨subset_rfl, hV'.2⟩ (fun ⟨R, hR⟩ => absurd hR (hV'e R))
      (fun R hR => absurd hR (hV'e R)) (fun R hR => absurd hR (hV'e R)) rfl (fun R hR => absurd hR (hV'e R))
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenSubspace_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hInvJ : IsStable c V J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  obtain ⟨hNvar, -, -, hNinv⟩ := hNormalizedBlowupProperties.var hVvar hJ.1.1
  have hNi := hNinv F.G hVi hJ.1.2.1
  have hEqv := hChF.isEquivariant_and_isEquivariant_blowup c hVvar hVi hInvJ
  have hOverN : CommutativeAlgebra.IsOver (normalizedBlowup V J) V := fun R hR => by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR; exact ⟨R₀, hR₀, hd⟩
  have hpullI := (hStabilityProperties.pullI c hVvar hVi hNvar hNi hOverN hEqv.2).1 (hChF.pi c hW hVW hVi).1
  have hOverVX : CommutativeAlgebra.IsOver V F.X := fun R hR => hWv.2.2.1.1 R (hVW.1 hR)
  refine hLift (W := W) F V' c hW hVW hVi ⟨subset_rfl, hV'.2⟩
    (fun hne' => hVar.openVar K V' (normalizedBlowup V J) hNvar hV' hne') (fun R hR => hOverN R (hV'.1 hR))
    (fun R hR => hEqv.2 R (hV'.1 hR)) rfl ?_
  intro R hR m hm p hp
  have hRN := hV'.1 hR
  obtain ⟨R₀, hR₀V, -, -, -, A, -, hRA, hdom⟩ := id hRN
  have hRloc : IsLocalSubalgebra R := (hBase.spec_iff.mp hRA).1
  have hpp : pullback V (pullback F.X F.π) R = pullback F.X F.π R :=
    hIdealSheafProperties.pull_pull F.var hVvar hOverVX hRloc ⟨R₀, hR₀V, hdom⟩
  have hpa : pullback V (pullback F.X F.π) R = span R (pullback F.X F.π R₀) := hIdealSheafProperties.pull_at hVvar hR₀V hRloc hdom
  have hat := hIdealSheafProperties.at_pt hVV hQV.1 hR₀V
  have hsubR : pullback F.X F.π R ⊆ R := by
    rw [← hpp, hpa]; exact span_subset_of_subset (fun x hx => hdom.1 (hat.1 hx))
  have hrad : pullback F.X F.π R ⊆ radical R (pullback F.X F.π R) := fun f hf =>
    ⟨hsubR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  refine ⟨?_, hrad, ?_, fun hU => ⟨hgood R hR m hm p hp hU, hrad⟩⟩
  · have := hpullI.2.2 m hm R hRN p hp
    rw [hpp] at this
    exact this
  · obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
    refine ⟨f, ?_, hf0⟩
    rw [← hpp, hpa]
    exact Submodule.subset_span (hT ▸ Submodule.subset_span hfT)

theorem chainLiftsToBlowupOfStableIdeal_of_chainLiftsToBlowup (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) (hVar : VarietyProperties vk) (hModel : ModelProperties vk) (h : ChainLiftsToBlowup vk) : GlobalPrincipalization.ChainLiftsToBlowupOfStableIdeal vk := by
  intro K _ _ j F W V c J hW hVW hVi hJ
  have hNN : IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup V J) := by
    by_cases hne : V.Nonempty
    · exact isOpenSubspace_self hVar (hNormalizedBlowupProperties.var (hVar.openVar K V W (hModel.var hW).1 hVW hne) hJ.1.1).1
    · refine ⟨subset_rfl, fun R hR => ?_⟩
      obtain ⟨R₀, hR₀, -⟩ := hR
      exact absurd ⟨R₀, hR₀⟩ hne
  obtain ⟨-, c', h1, h2⟩ := h c hW hVW hVi J (normalizedBlowup V J) hJ hNN
  exact ⟨c', h1, h2.imp (fun _ _ H R hR => (H R hR).le)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
