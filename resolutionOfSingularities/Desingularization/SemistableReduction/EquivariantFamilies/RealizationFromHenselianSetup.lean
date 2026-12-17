import Desingularization.SemistableReduction.EquivariantFamilies.PullbackVariables
import Desingularization.SemistableReduction.EquivariantFamilies.EquivariantClassMapExtension
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {m : ℕ}

theorem norm_sub_C_coeff_zero_lt_one {s : Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ‖s‖ ≤ 1) : ‖s - Desingularization.AbsorbingWords.RealHahnSeries.C (s.coeff 0)‖ < 1 := by
  refine Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_one_iff.2 fun δ hδ => ?_
  rcases hδ.lt_or_eq with h | h
  · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero h.ne, Desingularization.AbsorbingWords.RealHahnSeries.norm_le_one_iff.1 hs δ h, sub_zero]
  · subst h; rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero, sub_self]

noncomputable def idAction (e : ℕ) : FormalFlows.HenselianPointAction k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) e where
  act P _ := P
  hf f _ := ⟨1, by simp, fun _ => 1, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (C 1))
    (fun π _ => by simp), fun P s _ _ => by simp⟩

theorem transportedPoint_apply_of_terminalPoint_eq {U : MvPolynomial (Fin (m + 1)) K} (B : SeriesEvaluationOnClosure.BaseData k κ v U) {f : K}
    (hf : B.W₀ f = B.P₀ f) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin (m + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsAdmissible v U Q c) :
    B.transportedPoint h f = Q f := by
  have hMemPreimage : f ∈ B.preimageSubring := by
    change B.W₀ f ∈ B.closureSubring; rw [hf]; exact apply_mem_rangeClosure B.adm f
  rw [B.transportedPoint_of_mem_preimageSubring h f hMemPreimage]
  have e : (⟨B.W₀ f, hMemPreimage⟩ : B.closureSubring) = ⟨B.P₀ f, apply_mem_rangeClosure B.adm f⟩ := Subtype.ext hf
  rw [e, evalOnClosure_algHom]

end

end Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
