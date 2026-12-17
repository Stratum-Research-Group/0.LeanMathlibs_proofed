import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.JacobianCut
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinatesOffBoundary
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
def ofFieldSubalgebra (vk : Valuation k NNReal) (S : Subalgebra k K) : Subalgebra vk.integer K :=
  { S.toSubsemiring with algebraMap_mem' := fun r => S.algebraMap_mem (r : k) }
theorem containsConstants_ofFieldSubalgebra (S : Subalgebra k K) : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.ofFieldSubalgebra vk S) := S.algebraMap_mem
theorem toSubalgebraOfConstants_ofFieldSubalgebra (S : Subalgebra k K) : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.ofFieldSubalgebra vk S) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.containsConstants_ofFieldSubalgebra S) = S := rfl
end

theorem semistableCoordinatesPropertiesOffBoundary_of_sncLogCoordProperties {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hBa : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k)
    (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.SemistableCoordinatesPropertiesOffBoundary vk where
  mem := by
    intro K _ _ R πR C hess _ h1
    obtain ⟨hk, hm, hr⟩ := Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.hasConstants_and_ranks_eq_zero_of_one_mem C h1
    have : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
    have A := hS.mem (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord C hk hm hr h1) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.isEssentialPoint_toFieldSubalgebra hBo hBa hk hess)
      (fun a => ⟨fun _ i => i.elim0, fun _ => AddSubmonoid.mem_bot.2 (Subsingleton.elim (α := Fin 0 → ℤ) _ _)⟩)
    refine ⟨fun i => isEmptyElim i, A.2.1, A.2.2.1, C.maxl, fun _ => ?_⟩
    rw [Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.radical_eq_of_one_mem_spanIn_over_integer (Submodule.subset_span h1)]
    exact (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.radical_eq_of_one_mem_spanIn_over_integer (Submodule.subset_span (by simp))).symm
  face := by
    intro K _ _ R πR C hess _ h1 A B
    obtain ⟨hk, hm, hr⟩ := Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.hasConstants_and_ranks_eq_zero_of_one_mem C h1
    have : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
    obtain ⟨ξk, hξk, hcl, -, hy, htr⟩ := hS.face (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord C hk hm hr h1) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.isEssentialPoint_toFieldSubalgebra hBo hBa hk hess)
      (fun a => ⟨fun _ i => i.elim0, fun _ => AddSubmonoid.mem_bot.2 (Subsingleton.elim (α := Fin 0 → ℤ) _ _)⟩) ∅ B
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.ofFieldSubalgebra vk ξk, hBo.spec_iff.2 (hBa.spec_iff.1 hξk), ?_, fun i => isEmptyElim i, hy, fun K' _ _ ρ hρ => ?_⟩
    · have h2 : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.ofFieldSubalgebra vk ξk) R = Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξk (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants R hk) := rfl
      rw [h2, hcl, Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.spanIn_toFieldSubalgebra, hA]
      simp only [Finset.coe_empty, Set.image_empty]
      rfl
    · have h2 := htr K' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.residueMapOverConstants (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.containsConstants_ofFieldSubalgebra ξk) ρ) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.isResidueMap_toFieldSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.containsConstants_ofFieldSubalgebra ξk) hρ)
      rw [hA]; exact h2
  coord := by
    intro K _ _ R πR C hess _ h1
    rcases C with ⟨r, c, d, m, e, t, y, W, hor, sharp, maxl, res, sep, dim, bdry⟩
    obtain ⟨hk, hm, hr⟩ := Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.hasConstants_and_ranks_eq_zero_of_one_mem (⟨r, c, d, m, e, t, y, W, hor, sharp, maxl, res, sep, dim, bdry⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) h1
    change m = 0 at hm
    change r = 0 at hr
    subst hr
    obtain ⟨D, hD⟩ := hS.coord (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord (⟨0, c, d, m, e, t, y, W, hor, sharp, maxl, res, sep, dim, bdry⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) hk hm rfl h1)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.isEssentialPoint_toFieldSubalgebra hBo hBa hk hess)
      (fun a => ⟨fun _ i => i.elim0, fun _ => AddSubmonoid.mem_bot.2 (Subsingleton.elim (α := Fin 0 → ℤ) _ _)⟩)
    refine ⟨D, ?_⟩
    have hf : (fun i : Fin 0 => ((e i : Kˣ) : K)) = (fun i : Fin 0 => (((fun i : Fin 0 => (i.elim0 : Kˣ)) i : Kˣ) : K)) := funext fun i => i.elim0
    show Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEtaleCoordinates R (Fin.append (Fin.append (fun i : Fin 0 => ((e i : Kˣ) : K)) y) W) D
    rw [hf]
    exact hD

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u
theorem semistableCoordinatesPropertiesOffBoundary_valuation (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.SemistableCoordinatesPropertiesOffBoundary g.vE := by
  have : IsAlgClosed g.Eb := g.ground.1
  have : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization g.Eb p 0
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.semistableCoordinatesPropertiesOffBoundary_of_sncLogCoordProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties g.Eb p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties g.Eb p 0 hE)
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
