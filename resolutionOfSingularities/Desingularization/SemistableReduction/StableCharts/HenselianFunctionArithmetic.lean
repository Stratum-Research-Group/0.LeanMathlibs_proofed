import Desingularization.SemistableReduction.StableCharts.LetterChainState
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions

open Desingularization.HenselianFunctions.IsHenselianFunction

section

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A}

theorem isHenselianFunction_mul {f g : (A →+* F) → F} (hf : Desingularization.HenselianFunctions.IsHenselianFunction I f) (hg : Desingularization.HenselianFunctions.IsHenselianFunction I g) :
    Desingularization.HenselianFunctions.IsHenselianFunction I (fun π => f π * g π) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul ha hb⟩

theorem isHenselianFunction_add {f g : (A →+* F) → F} (hf : Desingularization.HenselianFunctions.IsHenselianFunction I f) (hg : Desingularization.HenselianFunctions.IsHenselianFunction I g) :
    Desingularization.HenselianFunctions.IsHenselianFunction I (fun π => f π + g π) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add ha hb⟩

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  [Algebra k F]
variable (𝒜 : Atlas k K v)

theorem exists_act_eq_mul_of_letterUnitDescends {e : ℕ} {ℓ : HenselianPointAction k v F e} {R : Subring K} {x ν : K}
    (h : LetterUnitDescends ℓ R x ν) :
    ∃ (c : R) (f' : (MvPolynomial (Fin e) R →+* F) → F), Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
      ∀ (P : K →ₐ[k] F) (s : Fin e → F), IsPointOverValuation v P → (∀ l, ‖s l‖ ≤ 1) →
        ℓ.act P s x = P x * (restrictPoint P R c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun l => P ν * s l)) := by
  obtain ⟨c, hc, f', hf', he⟩ := h
  exact ⟨⟨c, hc⟩, f', hf', he⟩

end

end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
