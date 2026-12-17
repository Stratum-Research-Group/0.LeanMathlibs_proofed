import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableIdealLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Mathlib
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem one_mem_integralClosureIdeal_iff (hB : SpecLocalizationProperties vk) (hIc : IntegralClosureOfIdealProperties vk) {X : ModelSpace vk K} {J : IdealSheaf vk K} (hX : IsSeparatedVariety X) (hJ : IsCoherentIdealSheaf X J)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) ↔ (1 : K) ∈ J R := by
  obtain ⟨A₀, S, -, -, hRA, -, hSA, hS⟩ := exists_isAffineChart_finite_span_eq hX hJ hR
  have hloc : IsLocalSubalgebra R := (hB.spec_iff.1 hRA).1
  have hAR : A₀ ≤ R := (hB.spec_iff.1 hRA).2.1
  rw [hIc.val_dom hloc]
  constructor
  · intro h
    by_contra h1
    obtain ⟨O, hO, hd⟩ := hB.val_ex hloc
    have hSN : S ⊆ nonunitsIn R := by
      intro s hs
      refine ⟨hAR (hSA hs), fun hU => h1 ?_⟩
      rw [hS]
      have := Submodule.smul_mem (Submodule.span R S) (⟨s⁻¹, hU.2.2⟩ : R) (Submodule.subset_span hs)
      rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hU.2.1] at this
      exact this
    have h2 : J R ⊆ nonunitsIn O := by
      rw [hS]
      refine Set.Subset.trans ?_ hd.2
      rw [← hB.nonU_add hloc]
      exact Submodule.span_mono hSN
    have h3 : (1 : K) ∈ nonunitsIn O := by
      rw [← hB.nonU_add (hB.val hO).1]
      exact Submodule.span_mono h2 (h O hO hd)
    exact h3.2 ⟨O.one_mem, one_ne_zero, by rw [inv_one]; exact O.one_mem⟩
  · intro h O _ _
    exact Submodule.subset_span h
end

theorem exists_isStableIdeal_strictlyStable_one_mem_iff_good {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hIc : IntegralClosureOfIdealProperties vk)
    (hLI : GoodAndSemistableLociOpen vk) (hStrictlyStableProps : StrictlyStablePropertiesCoherentRadicalClosure vk) (A : LocalizedFrame vk) :
    ∃ φ, A.IsStableIdeal φ ∧ IsStrictlyStable A.c φ ∧ ∀ R ∈ A.variety, (1 : A.K) ∈ φ R ↔ HasLogCoordinates A.F.π R := by
  obtain ⟨φ, hφ, hg⟩ := (hLI A).1
  obtain ⟨h1, h2, -⟩ := (hStrictlyStableProps A).2.1 φ hφ
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal φ, h1, h2, fun R hR => ?_⟩
  rw [← hg R hR]
  exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.one_mem_integralClosureIdeal_iff hB hIc A.F.var hφ.1.1 hR

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
