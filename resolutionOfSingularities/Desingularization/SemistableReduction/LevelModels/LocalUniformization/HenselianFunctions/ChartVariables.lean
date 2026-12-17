import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialNormComparison
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallConditionWithChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem isMonomial_of_ring_le {L L' : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) L} {C' : ValuationChart (normValuation Ω) L'} (hR : C.R ≤ C'.R)
    (hx : ∀ i, C'.IsMonomial (C.x i)) {f : Ω} (hf : C.IsMonomial f) : C'.IsMonomial f := by
  obtain ⟨γ, hγ, e, he, he1, c, rfl⟩ := hf
  have hγm : C'.IsMonomial (algebraMap k Ω γ) := ⟨γ, hγ, 1, C'.R.one_mem, map_one _, 0, by simp⟩
  exact isMonomial_mul C' (isMonomial_mul C' hγm (isMonomial_of_norm_eq_one C' (hR he) (congrArg NNReal.toReal he1)))
    (isMonomial_prod C' _ _ fun i _ => isMonomial_zpow C' (hx i) (c i))

theorem range_variables (Z : LaterGaussExtension Y) : Set.range (allVars Z) = insert Y.u (Set.range Z.b) :=
  Fin.range_cons _ _

theorem norm_variables_lt_one (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : ‖allVars Z i‖ < 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have hg := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
    rw [Fin.append_left, Fin.append_left] at hg
    have h : ‖Y.u‖₊ = Y.ru := hg
    show ‖Y.u‖ < 1
    rw [← coe_nnnorm, h]
    exact_mod_cast Y.ru_lt
  · have h : ‖Z.b j‖₊ = Z.r j := Z.gauss.1 j
    show ‖Z.b j‖ < 1
    rw [← coe_nnnorm, h]
    exact_mod_cast (Z.r_mem j).2

theorem comp_inclusion_comp_inclusion {A B C : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h₁ : A ≤ B) (h₂ : B ≤ C) (π : C →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) :
    (π.comp (Subalgebra.inclusion h₂)).comp (Subalgebra.inclusion h₁) = π.comp (Subalgebra.inclusion (h₁.trans h₂)) :=
  AlgHom.ext fun x => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
    exact congrArg π (Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion,
      Subalgebra.coe_inclusion]))

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
