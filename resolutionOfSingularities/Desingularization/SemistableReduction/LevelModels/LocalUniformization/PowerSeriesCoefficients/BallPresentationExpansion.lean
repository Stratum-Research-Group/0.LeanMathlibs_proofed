import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BoundaryIdealValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma hasCoeffsIn_expansion_of_isBallPresentation (hF : BallPresentationProperties vk) (i : K →ₐ[k] K') (π : IdealSheaf vk K) (y : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') (T : K')
    (p : LocalPresentation vk K') (hy : IsPoint y) (hπ : π y ⊆ y) (hπ0 : ∃ f ∈ π y, f ≠ 0) (hp : IsBallPresentation i π y ![T] T p)
    (hyz : y.map (i.restrictScalars vk.integer) ≤ z) (hT : T ∈ z) :
    (∀ f ∈ y, HasCoeffsIn (z : Set K') (p.τ (i f))) ∧
    ∀ m ∈ monomials π y, ∃ U : MvPowerSeries (Fin p.N) K', HasCoeffsIn (z : Set K') U ∧ constantCoeff U = 1 ∧
      p.τ (i m) = C (i m) * U := by
  obtain ⟨c, e, hb⟩ := (hF.pres_iff i T π y p).mp hp
  obtain ⟨⟨τ₀, hL⟩, -⟩ := hF.pt π y c hy hπ hπ0
  have hcoef := hF.coef i T _ _ τ₀ p e hL.move hL.tr hL.sep hb
  refine ⟨fun f hf d => ?_, fun m hm => ?_⟩
  · rw [hcoef]
    exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.mpr ⟨_, hL.keeps f hf _, rfl⟩))
  · obtain ⟨u, hu, hu1, hτm⟩ := hL.scales m hm
    let U : MvPowerSeries (Fin p.N) K' := fun d => T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u)
    have hUd : ∀ d, coeff d U = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u) := fun d => rfl
    refine ⟨U, fun d => ?_, ?_, ?_⟩
    · rw [hUd]
      exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.mpr ⟨_, hu _, rfl⟩))
    · rw [← coeff_zero_eq_constantCoeff_apply]
      rw [hUd, map_zero, pow_zero, one_mul, Finsupp.equivMapDomain_zero, coeff_zero_eq_constantCoeff_apply, hu1, map_one]
    · ext d
      rw [coeff_C_mul, hcoef, hτm, coeff_C_mul, map_mul]
      rw [hUd]
      ring

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
