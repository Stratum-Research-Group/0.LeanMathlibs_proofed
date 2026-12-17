import Desingularization.SemistableReduction.StableCharts.LetterChainOfActionExtension
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

noncomputable def rescalePoint {R R' : Subring K} (h : R ≤ R') {e : ℕ} (r : R') :
    (MvPolynomial (Fin e) R' →+* F) → (MvPolynomial (Fin e) R →+* F) :=
  fun π => Desingularization.HenselianFunctions.evalPoint ((π.comp C).comp (Subring.inclusion h)) fun a => π (C r * X a)

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem rescalePoint_evalPoint {R R' : Subring K} (h : R ≤ R') {e : ℕ} (r : R') (π' : R' →+* F) (σ : Fin e → F) :
    rescalePoint h r (Desingularization.HenselianFunctions.evalPoint π' σ) = Desingularization.HenselianFunctions.evalPoint (π'.comp (Subring.inclusion h)) fun a => π' r * σ a := by
  unfold rescalePoint
  have h1 : (Desingularization.HenselianFunctions.evalPoint π' σ).comp C = π' := RingHom.ext fun x => by simp [Desingularization.HenselianFunctions.evalPoint]
  rw [h1]
  congr 1
  funext a
  simp [Desingularization.HenselianFunctions.evalPoint]

theorem isHenselianMap_rescalePoint {R R' : Subring K} (hR' : R' ≤ v.integer) (h : R ≤ R') {e : ℕ} (r : R') :
    IsHenselianMap (F := F) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R' e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) C C (rescalePoint h r) := by
  have hb := isHenselianMap_comp_inclusion v hR' h (isHenselianMap_comp_C (F := F) v R' hR' e)
  exact isHenselianMap_evalPoint v (h.trans hR') hb (fun π a => π (C r * X a)) (fun a => C r * X a) fun a => Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
