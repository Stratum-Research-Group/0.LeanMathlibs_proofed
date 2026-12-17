import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiniteFibers
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {E : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  {H : Type u} [NormedField H] [IsUltrametricDist H]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] {j : ℕ}

theorem mem_fiber_transport (T : E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) (ξ : E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
    (z : Fin j → H) (hz : ∀ m, @_root_.IsIntegral E H _ _ T.toAlgebra (z m)) :
    ∃ z' : Fin j → Q, (∀ m, ‖z' m‖ = ‖z m‖) ∧ ∀ (f : series j E) (c : E),
      HasSum (fun I => T (coeff I f) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial z I) (T c) → evalAt z' (map ξ f) = ξ c := by
  letI : Algebra E H := T.toAlgebra
  letI : Algebra E Q := ξ.toAlgebra
  set K := IntermediateField.adjoin E (Set.range z)
  haveI : Algebra.IsAlgebraic E K :=
    IntermediateField.isAlgebraic_adjoin (fun x ⟨m, hm⟩ => hm ▸ hz m)
  let κ : K →ₐ[E] Q := IsAlgClosed.lift
  have hK : ∀ c : E, ‖algebraMap E K c‖ = ‖c‖ := fun c => hT c
  have hκ : ∀ y : K, ‖κ y‖ = ‖y‖ := fun y =>
    DerivationExpansions.norm_eq_of_minpoly hK hξ y (κ y) (Algebra.IsIntegral.isIntegral y)
      (minpoly.algHom_eq κ κ.injective y)
  let zK : Fin j → K := fun m => ⟨z m, IntermediateField.subset_adjoin E _ ⟨m, rfl⟩⟩
  refine ⟨fun m => κ (zK m), fun m => hκ (zK m), fun f c hs => ?_⟩
  have hind : Topology.IsInducing K.val :=
    (AddMonoidHomClass.isometry_of_norm K.val (fun _ => rfl)).isEmbedding.isInducing
  have h1 : HasSum (fun I => algebraMap E K (coeff I f) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial zK I) (algebraMap E K c) := by
    rw [← hind.hasSum_iff]
    convert hs using 1
    · funext I
      simp only [Function.comp_apply, map_mul, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]
      rfl
    · rfl
  have hc : Continuous κ := (AddMonoidHomClass.isometry_of_norm κ hκ).continuous
  have h2 := h1.map κ hc
  rw [eval_eq_tsum]
  have e3 : κ (algebraMap E K c) = ξ c := κ.commutes c
  rw [← e3]
  refine Eq.trans ?_ h2.tsum_eq
  congr 1
  funext I
  simp only [Function.comp_apply, map_mul, coeff_map, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]
  rw [κ.commutes]
  rfl

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
