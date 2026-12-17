import Desingularization.SemistableReduction.EquivariantFamilies.TransportedPointBounds
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

theorem isGaussPoint_restrictPoint_last (B : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) :
    Desingularization.HenselianFunctions.IsGaussPoint (FormalFlows.restrictPoint B.P₀ v'.integer) (fun _ : Fin 1 => B.c₀ (Fin.last n)) := by
  refine ⟨fun _ => B.adm.norm_c _, fun p d => ?_⟩
  have h := B.gauss.2 (rename (fun _ : Fin 1 => Fin.last n) (map v'.integer.subtype p))
    (d.mapDomain (fun _ : Fin 1 => Fin.last n))
  rw [coeff_rename_mapDomain _ (fun a b _ => Subsingleton.elim a b), coeff_map, eval₂_rename,
    eval₂_map] at h
  exact h

end

end Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
