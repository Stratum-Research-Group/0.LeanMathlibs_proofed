import Desingularization.SemistableReduction.EquivariantFamilies.PullbackVariables
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

theorem rename_castSucc_map_subtype (U₀ : MvPolynomial (Fin n) v'.integer) :
    rename Fin.castSucc (map v'.integer.subtype U₀) = map v'.integer.subtype (rename Fin.castSucc U₀) :=
  (map_rename _ _ _).symm

theorem norm_transportedPoint_sub_le (B : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀)))
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin (n + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) Q c) {x : K} (hx : x ∈ B.preimageSubring) :
    ‖B.transportedPoint h x - Q x‖ ≤ ‖B.W₀ x - B.P₀ x‖ := by
  rw [B.transportedPoint_of_mem_preimageSubring h x hx, ← evalOnClosure_algHom B.adm B.gauss h x, ← map_sub]
  exact norm_evalOnClosure_le B.adm B.gauss h _

end

end Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
