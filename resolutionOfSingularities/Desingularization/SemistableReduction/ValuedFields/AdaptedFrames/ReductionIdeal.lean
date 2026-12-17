import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionTotalDegree
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TotalDegreeReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P}
  {n n' j : ℕ}

theorem exists_ideal (U : UnitData k p η j) (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) (F : OrthogonalFrame T) (Δ : ReductionData F)
    (hF : U.EquivData T F) (hw : ¬ Δ.IsWound) :
    ∃ J : Set (MvPolynomial (Fin U.M) (residue U.K')), Ideal.span J = U.I ∧ ¬ DimensionThree.IsWound J := by
  obtain ⟨big, P₀, K', N, AA, scal, P₀_k, le₁, le₂, hL, closedN, sph, tens, u, opb, bigN, small,
    const, M, h, A, A_mem, diag, tri, x, x_eq, orth, aff, I, I_eq, OO, O, O_eq, jA, jO,
    tay, tay_c, tay_u, tay_le, compat, orthO, dense⟩ := U
  have eK : K' = T.K' := hF.K'
  have eM : M = F.M := hF.M
  have eh : ∀ a, h a = F.h (Fin.cast eM a) := hF.h
  have eA : ∀ a l, A a l = F.A (Fin.cast eM a) (Fin.cast eM l) := hF.A
  clear hF
  subst eK eM
  have ex : x = F.x := by
    funext a
    rw [x_eq, F.x_eq]
    simp only [eh, eA, Fin.cast_eq_self]
  subst ex
  obtain ⟨Fr, em, ej, P_eq, u_eq, M_eq, I_eq', r, b, B_eq, b_sep⟩ := Δ
  obtain ⟨FP, perf, onto, fj, fu, fopb, FB, fm, FM, fdiag, ftri, FI, rat, deg⟩ := Fr
  have em' : fm = F.M := em
  subst em'
  refine ⟨DimensionThree.reduction FM FI, span_reduction F FM (fun a l => ?_) FI (fun G => ?_) I I_eq, hw⟩
  · have hM := M_eq a l
    simp only [Fin.cast_eq_self] at hM
    exact hM
  · have hI := I_eq' G
    simp only [Fin.cast_eq_self] at hI
    exact hI

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TotalDegreeReduction
