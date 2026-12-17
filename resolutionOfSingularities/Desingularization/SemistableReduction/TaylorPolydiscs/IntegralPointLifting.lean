import Desingularization.SemistableReduction.TaylorPolydiscs.FiberThroughOrigin
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {E : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  {H : Type u} [NormedField H] [IsUltrametricDist H]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] {j : ℕ}

theorem exists_evalAt_map_eq_of_isIntegral (T : E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) (ξ : E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
    (z : Fin j → H) (hz : ∀ m, @IsIntegral E H _ _ T.toAlgebra (z m)) :
    ∃ z' : Fin j → Q, (∀ m, ‖z' m‖ = ‖z m‖) ∧ ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (c : E),
      HasSum (fun I => T (coeff I f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I) (T c) → Desingularization.NonarchimedeanAnalysis.evalTsum z' (map ξ f) = ξ c := by
  letI : Algebra E H := T.toAlgebra
  letI : Algebra E Q := ξ.toAlgebra
  set K := IntermediateField.adjoin E (Set.range z)
  haveI : Algebra.IsAlgebraic E K :=
    IntermediateField.isAlgebraic_adjoin (fun x ⟨m, hm⟩ => hm ▸ hz m)
  let κ : K →ₐ[E] Q := IsAlgClosed.lift
  have hK : ∀ c : E, ‖algebraMap E K c‖ = ‖c‖ := fun c => hT c
  have hκ : ∀ y : K, ‖κ y‖ = ‖y‖ := fun y =>
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_eq_of_minpoly_eq hK hξ y (κ y) (Algebra.IsIntegral.isIntegral y)
      (minpoly.algHom_eq κ κ.injective y)
  let zK : Fin j → K := fun m => ⟨z m, IntermediateField.subset_adjoin E _ ⟨m, rfl⟩⟩
  refine ⟨fun m => κ (zK m), fun m => hκ (zK m), fun f c hs => ?_⟩
  have hind : Topology.IsInducing K.val :=
    (AddMonoidHomClass.isometry_of_norm K.val (fun _ => rfl)).isEmbedding.isInducing
  have h1 : HasSum (fun I => algebraMap E K (coeff I f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval zK I) (algebraMap E K c) := by
    rw [← hind.hasSum_iff]
    convert hs using 1
    · funext I
      simp only [Function.comp_apply, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]
      rfl
    · rfl
  have hc : Continuous κ := (AddMonoidHomClass.isometry_of_norm κ hκ).continuous
  have h2 := h1.map κ hc
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  have e3 : κ (algebraMap E K c) = ξ c := κ.commutes c
  rw [← e3]
  refine Eq.trans ?_ h2.tsum_eq
  congr 1; funext I
  simp only [Function.comp_apply, map_mul, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]
  rw [κ.commutes]; rfl

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
