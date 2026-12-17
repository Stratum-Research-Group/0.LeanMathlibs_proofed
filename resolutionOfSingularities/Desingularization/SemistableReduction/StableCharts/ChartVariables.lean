import Desingularization.SemistableReduction.StableCharts.MonomialElements
import Desingularization.SemistableReduction.StableCharts.BallLiftingFirstChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement Desingularization.SemistableReduction.FormalFlows.ToricRefinementExistence
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isMonomial_of_localRing_le {L L' : IntermediateField k Ω} {C : MonomialChart (normValuation Ω) L} {C' : MonomialChart (normValuation Ω) L'} (hR : C.R ≤ C'.R)
    (hx : ∀ i, C'.IsMonomial (C.x i)) {f : Ω} (hf : C.IsMonomial f) : C'.IsMonomial f := by
  obtain ⟨e, he, he1, c, rfl⟩ := hf
  exact isMonomial_mul C' (isMonomial_of_norm_eq_one C' (hR he) (congrArg NNReal.toReal he1))
    (isMonomial_prod C' _ _ fun i _ => isMonomial_zpow C' (hx i) (c i))

theorem range_variables (Z : LaterGaussExtension Y) : Set.range (parameterAndGaussVariables Z) = insert Y.u (Set.range Z.b) := Fin.range_cons _ _

theorem norm_variables_lt_one (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : ‖parameterAndGaussVariables Z i‖ < 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
    rw [Fin.append_left, Fin.append_left] at this
    have h : ‖Y.u‖₊ = Y.ru := this
    show ‖Y.u‖ < 1
    rw [← coe_nnnorm, h]; exact_mod_cast Y.ru_lt
  · have h : ‖Z.b j‖₊ = Z.r j := Z.gauss.1 j
    show ‖Z.b j‖ < 1
    rw [← coe_nnnorm, h]; exact_mod_cast (Z.r_mem j).2

theorem comp_inclusion_comp_inclusion {A B C : Subalgebra k Ω} (h₁ : A ≤ B) (h₂ : B ≤ C) (π : C →ₐ[k] Ω) :
    (π.comp (Subalgebra.inclusion h₂)).comp (Subalgebra.inclusion h₁) = π.comp (Subalgebra.inclusion (h₁.trans h₂)) :=
  AlgHom.ext fun x => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
    exact congrArg π (Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion,
      Subalgebra.coe_inclusion]))

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
