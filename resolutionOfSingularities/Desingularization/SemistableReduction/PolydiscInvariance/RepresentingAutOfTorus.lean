import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.RenameBoundedSeries
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem representingAutOfTorusIsTorus_of_isometricEvaluationExists (hEv : IsometricEvaluationExists k) : RepresentingAutOfTorusIsTorus k := by
  intro K _ _ Ω _ _ _ _ N j η P L a K₀ χ i₀ p e Φ hEmb hBig hP hL hfin hg hT hRep
  have hR : η.R = ⊤ := hP.1
  obtain ⟨ιN, hιN⟩ := hEv η P L a hEmb hBig hP hL hfin hg
  let ι : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ιN.comp (renameBounded e η)
  have hι : IsIsometricEvaluation η P (fun i => a (e i)) ι := by
    refine ⟨fun f' hf' => ?_, fun i hi => ?_, fun F => ?_⟩
    · have hC : renameBounded e η ⟨C f', hf'⟩ = ⟨C f', C_mem_boundedAlgebraicSeriesAlgebra hR hP f'⟩ :=
        Subtype.ext (rename_C _ _)
      simp only [ι, AlgHom.comp_apply, hC]
      exact hιN.1 _ _
    · have hX : renameBounded e η ⟨X i, hi⟩ = ⟨X (e i), X_mem_boundedAlgebraicSeriesAlgebra hR hP (e i)⟩ :=
        Subtype.ext (rename_X _ _)
      simp only [ι, AlgHom.comp_apply, hX]
      exact hιN.2.1 _ _
    · simp only [ι, AlgHom.comp_apply]
      rw [hιN.2.2, coe_renameBounded, gaussNorm_rename e (boundedCoeffs_of_mem hP F.2)]
  obtain ⟨l, h0, hχ⟩ := hT
  have key : ∀ f, Φ.g (P f) = ι ⟨p.τ f, hRep.1 f⟩ := fun f => hRep.2 ι hι f _
  refine ⟨e l, ?_, fun i' => ?_⟩
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [key]
    have hτ : (⟨p.τ f, hRep.1 f⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) = ⟨C f, C_mem_boundedAlgebraicSeriesAlgebra hR hP f⟩ :=
      Subtype.ext (h0 f hf)
    rw [hτ]
    exact hι.1 _ _
  · show Φ.g (P (χ i')) = if i' = i₀ then P (χ i') * (1 + a (e l)) else P (χ i')
    rw [key]
    split_ifs with h
    · have hτ : (⟨p.τ (χ i'), hRep.1 _⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) =
          ⟨C (χ i'), C_mem_boundedAlgebraicSeriesAlgebra hR hP _⟩ * (1 + ⟨X l, X_mem_boundedAlgebraicSeriesAlgebra hR hP l⟩) :=
        Subtype.ext ((hχ i').trans (if_pos h))
      rw [hτ, map_mul, map_add, map_one, hι.1, hι.2.1]
    · have hτ : (⟨p.τ (χ i'), hRep.1 _⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) =
          ⟨C (χ i'), C_mem_boundedAlgebraicSeriesAlgebra hR hP _⟩ :=
        Subtype.ext ((hχ i').trans (if_neg h))
      rw [hτ]
      exact hι.1 _ _

end Desingularization.SemistableReduction.CubeTranslations
