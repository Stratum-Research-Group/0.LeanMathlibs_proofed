import Desingularization.LogResolution.StableChartRefinement.ChainState
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {A : Type u} [CommRing A] {gA : Subring A} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {I : Ideal A}

theorem isPresentedFunction_mul {f g : (A →+* F) → F} (hf : IsPresentedFunction gA I f) (hg : IsPresentedFunction gA I g) : IsPresentedFunction gA I (fun π => f π * g π) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, mul ha hb⟩

theorem isPresentedFunction_add {f g : (A →+* F) → F} (hf : IsPresentedFunction gA I f) (hg : IsPresentedFunction gA I g) : IsPresentedFunction gA I (fun π => f π + g π) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, add ha hb⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem exists_act_eq_mul_of_unitDescendsToChart {γ : Subfield K} {e : ℕ} {ℓ : ParametrizedPointMap k v F e} {R : Subring K} {x ν : K} (h : UnitDescendsToChart γ ℓ R x ν) :
    ∃ (c : R) (f' : (MvPolynomial (Fin e) R →+* F) → F), IsPresentedFunctionWithResidue (groundPolynomial γ R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
      ∀ (P : K →ₐ[k] F) (s : Fin e → F), IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
        ℓ.act P s x = P x * (restrictPoint P R c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun l => P ν * s l)) := by
  obtain ⟨c, hc, f', hf', he⟩ := h
  exact ⟨⟨c, hc⟩, f', hf', he⟩

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
