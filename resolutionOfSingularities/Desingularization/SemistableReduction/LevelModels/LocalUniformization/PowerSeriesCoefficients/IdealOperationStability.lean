import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralClosureCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
open scoped Pointwise
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem idealMul_eq (I J : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    idealMul I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  show span R _ = _
  unfold span
  congr 2
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem stableUnderIdealOperations (hChF : ChainProperties vk) (hModel : ModelProperties vk) (hVar : VarietyProperties vk) (hKeep : CoeffPreservationProperties vk) (hIcl : IntegralClosureOfIdealProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) :
    ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations vk := by
  intro K _ _ j F c
  have hX := hModel.self F
  have hXX := isOpenSubspace_self hVar F.var
  have hkeep : ∀ R ∈ F.X, ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, MapsCoeffsInto p.τ R := fun R hR m hm p hp =>
    (hChF.mapsCoeffsInto_of_isMember c F.var F.inv hR (Or.inr ⟨m, hm, hp⟩)).1
  refine ⟨⟨hX.2, fun m hm R hR p hp f hf => ?_⟩, fun I J hI hJ => ?_⟩
  · have := c.πst m hm R hR p hp
    rw [hIdealSheafProperties.pull_self F.var F.idl hR] at this
    exact this f hf
  have hq := hModel.qops hX.1 hXX hI.1 hJ.1
  have hCoeffsI : ∀ m ∈ c.M, ∀ R ∈ F.X, ∀ p ∈ m.presentationsAt R, SeriesCoeffsInIntegralClosure R p.τ (Submodule.span R (I R)) := fun m hm R hR p hp =>
    seriesCoeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) (hI.2 m hm R hR p hp)
  have hPJ : ∀ m ∈ c.M, ∀ R ∈ F.X, ∀ p ∈ m.presentationsAt R, SeriesCoeffsInIntegralClosure R p.τ (Submodule.span R (J R)) := fun m hm R hR p hp =>
    seriesCoeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) (hJ.2 m hm R hR p hp)
  refine ⟨⟨hq.2.1, fun m hm R hR p hp f hf => ?_⟩, ⟨hq.1, fun m hm R hR p hp f hf => ?_⟩,
    fun n => ⟨hq.2.2.1 n, fun m hm R hR p hp f hf => ?_⟩⟩
  · refine seriesCoeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) ?_ f hf
    have hsub : ∀ S : Set K, S ⊆ I R ∪ J R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R ∪ J R) := fun S hS =>
      hIcl.mono le_rfl (fun x hx => hIcl.span.2.2.1 (Submodule.subset_span (hS hx)))
    rintro g (hg | hg) d
    · exact hsub _ Set.subset_union_left (hI.2 m hm R hR p hp g hg d)
    · exact hsub _ Set.subset_union_right (hJ.2 m hm R hR p hp g hg d)
  · rw [idealMul_eq] at hf ⊢
    exact seriesCoeffsInIntegralClosure_mul hIcl hKeep (hkeep R hR m hm p hp) (hCoeffsI m hm R hR p hp) (hPJ m hm R hR p hp) f hf
  · exact seriesCoeffsInIntegralClosure_pow hIcl hKeep (hkeep R hR m hm p hp) (hCoeffsI m hm R hR p hp) n f hf

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
