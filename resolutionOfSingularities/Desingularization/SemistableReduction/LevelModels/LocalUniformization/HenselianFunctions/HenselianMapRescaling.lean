import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChainStateExtension
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

noncomputable def rescale {R R' : Subring K} (h : R ≤ R') {e : ℕ} (r : R') :
    (MvPolynomial (Fin e) R' →+* F) → (MvPolynomial (Fin e) R →+* F) :=
  fun π => evalPoint ((π.comp C).comp (Subring.inclusion h)) fun a => π (C r * X a)

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem rescale_evalPoint {R R' : Subring K} (h : R ≤ R') {e : ℕ} (r : R') (π' : R' →+* F) (σ : Fin e → F) :
    rescale h r (evalPoint π' σ) = evalPoint (π'.comp (Subring.inclusion h)) fun a => π' r * σ a := by
  unfold rescale
  have h1 : (evalPoint π' σ).comp C = π' := RingHom.ext fun x => by simp [evalPoint]
  rw [h1]
  congr 1
  funext a
  simp [evalPoint]

theorem isHenselianMap_rescale {R R' : Subring K} (hR' : R' ≤ v.integer) (h : R ≤ R') {e : ℕ} (r : R') :
    IsHenselianMap (F := F) (extendedMaximalIdeal v R' e) (extendedMaximalIdeal v R e) C C (rescale h r) := by
  have hb := isHenselianMap_comp_inclusion v hR' h (isHenselianMap_comp_C (F := F) v R' hR' e)
  exact isHenselianMap_evalPoint v (h.trans hR') hb (fun π a => π (C r * X a)) (fun a => C r * X a) fun a => isHenselianFunctionWithResidue_apply _

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
