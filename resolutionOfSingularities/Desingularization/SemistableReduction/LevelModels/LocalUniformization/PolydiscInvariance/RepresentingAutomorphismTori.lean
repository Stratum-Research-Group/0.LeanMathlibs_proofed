import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenameBoundedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem representingAutomorphismPreservesTori_of_existsIsometricEvaluation (hEv : ExistsIsometricEvaluation vk) : RepresentingAutomorphismPreservesTori vk := by
  intro K _ _ Ω _ _ _ _ N j η P L a K₀ χ i₀ p e Φ hEmb hBig hP hL hfin hg hT hRep
  have hR : η.R = ⊤ := hP.1
  obtain ⟨ιN, hιN⟩ := hEv η P L a hEmb hBig hP hL hfin hg
  let ι : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ιN.comp (renameAlgHom e η)
  have hι : IsIsometricEvaluation η P (fun i => a (e i)) ι := by
    refine ⟨fun f' hf' => ?_, fun i hi => ?_, fun F => ?_⟩
    · have : renameAlgHom e η ⟨C f', hf'⟩ = ⟨C f', C_mem_boundedAlgebraicSeriesAlgebra hR hP f'⟩ := Subtype.ext (rename_C _ _)
      simp only [ι, AlgHom.comp_apply, this]; exact hιN.1 _ _
    · have : renameAlgHom e η ⟨X i, hi⟩ = ⟨X (e i), X_mem_boundedAlgebraicSeriesAlgebra hR hP (e i)⟩ := Subtype.ext (rename_X _ _)
      simp only [ι, AlgHom.comp_apply, this]; exact hιN.2.1 _ _
    · simp only [ι, AlgHom.comp_apply]
      rw [hιN.2.2, coe_renameAlgHom_apply, gaussNorm_rename e (isBoundedCoeff_of_mem hP F.2)]
  obtain ⟨l, h0, hχ⟩ := hT
  have key : ∀ f, Φ.g (P f) = ι ⟨p.τ f, hRep.1 f⟩ := fun f => hRep.2 ι hι f _
  refine ⟨e l, ?_, fun i' => ?_⟩
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [key]
    have : (⟨p.τ f, hRep.1 f⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) = ⟨C f, C_mem_boundedAlgebraicSeriesAlgebra hR hP f⟩ := Subtype.ext (h0 f hf)
    rw [this]; exact hι.1 _ _
  · show Φ.g (P (χ i')) = if i' = i₀ then P (χ i') * (1 + a (e l)) else P (χ i')
    rw [key]
    split_ifs with h
    · have : (⟨p.τ (χ i'), hRep.1 _⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) =
          ⟨C (χ i'), C_mem_boundedAlgebraicSeriesAlgebra hR hP _⟩ * (1 + ⟨X l, X_mem_boundedAlgebraicSeriesAlgebra hR hP l⟩) :=
        Subtype.ext ((hχ i').trans (if_pos h))
      rw [this, map_mul, map_add, map_one, hι.1, hι.2.1]
    · have : (⟨p.τ (χ i'), hRep.1 _⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) = ⟨C (χ i'), C_mem_boundedAlgebraicSeriesAlgebra hR hP _⟩ :=
        Subtype.ext ((hχ i').trans (if_neg h))
      rw [this]; exact hι.1 _ _

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
