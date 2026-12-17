import Desingularization.SemistableReduction.EquivariantFamilies.HenselSolutionClosure
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.HenselianFunctions.HenselianFunctionOverconvergence
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ}

theorem norm_algebraMap_le_one (a : k) : ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) a‖ ≤ 1 := by
  rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _

def constantInteger (hk : ∀ a : k, v' (algebraMap k K a) ≤ 1) (a : k) : v'.integer := ⟨algebraMap k K a, hk a⟩

theorem restrictPoint_eval (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (g : Fin n → v'.integer) (p : MvPolynomial (Fin n) v'.integer) :
    FormalFlows.restrictPoint P v'.integer (eval g p) = eval₂ (FormalFlows.restrictPoint P v'.integer) (fun i => FormalFlows.restrictPoint P v'.integer (g i)) p := by
  change (FormalFlows.restrictPoint P v'.integer) (eval₂ (RingHom.id _) g p) = _
  rw [eval₂_comp_left]; rfl

theorem restrictPoint_constantInteger (hk : ∀ a : k, v' (algebraMap k K a) ≤ 1) (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (a : k) :
    FormalFlows.restrictPoint P v'.integer (constantInteger hk a) = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) a := by
  simp [FormalFlows.restrictPoint, constantInteger]

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ}

theorem valuation_algebraMap_le_one_of_norm_eq (hv : ∀ f, v f = v' f) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : ∀ f, ‖P f‖ = v f) (a : k) :
    v' (algebraMap k K a) ≤ 1 := by
  have := hP (algebraMap k K a)
  rw [AlgHom.commutes, hv] at this
  have h2 : ((v' (algebraMap k K a) : ℝ)) ≤ 1 := this ▸ norm_algebraMap_le_one a
  exact_mod_cast h2

end

end Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
