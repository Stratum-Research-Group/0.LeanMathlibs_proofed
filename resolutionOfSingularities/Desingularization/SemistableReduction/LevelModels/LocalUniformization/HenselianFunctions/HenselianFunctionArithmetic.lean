import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChainState
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A}

theorem isHenselianFunction_mul {f g : (A →+* F) → F} (hf : IsHenselianFunction I f) (hg : IsHenselianFunction I g) : IsHenselianFunction I (fun π => f π * g π) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, isHenselianFunctionWithResidue_mul ha hb⟩

theorem isHenselianFunction_add {f g : (A →+* F) → F} (hf : IsHenselianFunction I f) (hg : IsHenselianFunction I g) : IsHenselianFunction I (fun π => f π + g π) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, isHenselianFunctionWithResidue_add ha hb⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem exists_act_eq_mul_add_of_unitDescendsToChart {e : ℕ} {ℓ : EntireLetter k v F e} {R : Subring K} {x ν : K} (h : UnitDescendsToChart ℓ R x ν) :
    ∃ (c : R) (f' : (MvPolynomial (Fin e) R →+* F) → F), IsHenselianFunctionWithResidue (extendedMaximalIdeal v R e) f' 0 ∧
      ∀ (P : K →ₐ[k] F) (s : Fin e → F), IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
        ℓ.act P s x = P x * (restrictPoint P R c + f' (evalPoint (restrictPoint P R) fun l => P ν * s l)) := by
  obtain ⟨c, hc, f', hf', he⟩ := h
  exact ⟨⟨c, hc⟩, f', hf', he⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
