import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianActionSubring
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : AbsorbingWords.RealHahnSeriesField κ} {e : AbsorbingWords.RealHahnSeriesField κ} {θ : AbsorbingWords.RealHahnSeriesField κ} {G : Polynomial (AbsorbingWords.RealHahnSeriesField κ)}
  [CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)]

theorem exists_henselianFunction_startingAction_eq_mul (hO : HenselianFunctionOverconvergent.{u}) (hgp : ∃ s₀ : Fin 1 → AbsorbingWords.RealHahnSeriesField κ,
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val (adjoinValuation K u).integer) s₀)
    (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ParamPolyRing K u) (AbsorbingWords.RealHahnSeriesField κ) (maxIdealExtension K u))
    (f : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) (hf : f ≠ 0) :
    ∃ c : (adjoinValuation K u).integer, adjoinValuation K u c.1 = 1 ∧
      ∃ g : (ParamPolyRing K u →+* AbsorbingWords.RealHahnSeriesField κ) → AbsorbingWords.RealHahnSeriesField κ, IsHenselianFunctionWithResidue (maxIdealExtension K u) g (C c) ∧
        ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ),
          IsIsometricPoint (adjoinValuation K u) P → (∀ i, ‖s i‖ ≤ 1) →
          startingAction (C := Ch) (j := j) (r := r) P (e * s 0) f = P f * g (evalPoint (restrictPoint P (adjoinValuation K u).integer) s) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (mem_closure_henselianActionSubring H he hstd hS f.2)
  rw [Subring.closure_eq] at hy hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hf
    apply Subtype.ext
    rw [← hyz, div_zero]
    rfl
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hf
    apply Subtype.ext
    rw [← hyz, zero_div]
    rfl
  obtain ⟨hy1, gy, hgy, hgy'⟩ := exists_henselianFunction_residue_one_of_ne_zero hO hgp H he hy hy0
  obtain ⟨hz1, gz, hgz, hgz'⟩ := exists_henselianFunction_residue_one_of_ne_zero hO hgp H he hz hz0
  have hfyz : f = ⟨y, hy1⟩ / ⟨z, hz1⟩ :=
    Subtype.ext (by rw [IntermediateField.coe_div]; exact hyz.symm)
  refine ⟨1, by simp, fun π => gy π * (gz π)⁻¹, ?_, fun P s hP hs => ?_⟩
  · have := IsHenselianFunction.isHenselianFunctionWithResidue_mul hgy (IsHenselianFunction.isHenselianFunctionWithResidue_inv (u := 1) hgz (by simp))
    rw [map_one]
    simpa using this
  · rw [hfyz, map_div₀, map_div₀, hgy' P s hP (hs 0), hgz' P s hP (hs 0), div_eq_mul_inv, mul_inv,
      div_eq_mul_inv]
    ring

noncomputable def shiftLetter (hO : HenselianFunctionOverconvergent.{u}) (hgp : ∃ s₀ : Fin 1 → AbsorbingWords.RealHahnSeriesField κ,
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val (adjoinValuation K u).integer) s₀)
    (H : StandingHypotheses Ch j r u) (e : AbsorbingWords.RealHahnSeriesField κ) (he : e = 1 ∨ e = -1)
    (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ParamPolyRing K u) (AbsorbingWords.RealHahnSeriesField κ) (maxIdealExtension K u)) : EntireLetter k (adjoinValuation K u) (AbsorbingWords.RealHahnSeriesField κ) 1 where
  act := fun P s => startingAction (C := Ch) (j := j) (r := r) P (e * s 0)
  hf := fun f hf => by
    obtain ⟨c, hc, g, hg, hg'⟩ := exists_henselianFunction_startingAction_eq_mul hO hgp H he hstd hS f hf
    exact ⟨c, hc, g, hg, hg'⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
