import Desingularization.LogResolution.UniformizationStates.TangentModels
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

noncomputable def evalViaTaylorShift (S₀ : P) (g : PowerSeries P) : P := PowerSeries.constantCoeff (taylorShift S₀ g)

noncomputable def taylorShiftSubConst (S₀ : P) (g : PowerSeries P) : PowerSeries P :=
  taylorShift S₀ g - PowerSeries.C (evalViaTaylorShift S₀ g)

noncomputable def mvTaylorShiftSubConst (x : Fin j → P) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) F - C (Desingularization.NonarchimedeanAnalysis.evalTsum x F)

lemma monomialEval_zero {I : Fin j →₀ ℕ} (hI : I ≠ 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  have hm' : m ∈ I.support := by simpa using hm
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  exact Finset.prod_eq_zero hm' (by simp [zero_pow (Finsupp.mem_support_iff.1 hm')])

lemma evalTsum_zero (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) F = constantCoeff F := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero hI, mul_zero])]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]

lemma exists_isAdmissibleSubst_translateSubst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) ∧ ∀ m, ‖x m‖ ≤ ρ := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  exact ⟨ρ, h0, h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le h, h⟩

lemma constantCoeff_comp_of_isAdmissibleSubst {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hτ hρ0 hρ1 (fun m => by simpa using hρ0) hf]
  simp only [evalTsum_zero]

lemma constantCoeff_translateSubst (x : Fin j → P) (m : Fin j) : constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x m) = x m := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

lemma hasBoundedCoeffs_of_coeffNormLeOne {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma constantCoeff_comp_translateSubst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f) = Desingularization.NonarchimedeanAnalysis.evalTsum x f := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_translateSubst hx
  rw [constantCoeff_comp_of_isAdmissibleSubst hA h0 h1 hf]
  simp only [constantCoeff_translateSubst]

lemma coeffNormLeOne_comp_translateSubst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_translateSubst hx
  intro I
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA h0 h1.le (hasBoundedCoeffs_of_coeffNormLeOne hf)) I).trans
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA h0 h1.le (hasBoundedCoeffs_of_coeffNormLeOne hf)).trans (supNorm_le_one hf))

lemma coeffNormLeOne_sub_C {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) {c : P} (hc : ‖c‖ ≤ 1) : CoeffNormLeOne (f - C c) := by
  classical
  intro I
  rw [map_sub, coeff_C, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) ?_)
  rw [norm_neg]
  split_ifs <;> simp [hc]

lemma norm_evalTsum_le_one {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f‖ ≤ 1 :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) f (hasBoundedCoeffs_of_coeffNormLeOne hf)).trans (supNorm_le_one hf)

lemma norm_evalTsum_lt_one {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f)
    (h0 : constantCoeff f = 0) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f‖ < 1 := by
  obtain ⟨ρ, h0', h1, -, hr⟩ := exists_isAdmissibleSubst_translateSubst hx
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 f := fun J => by
    by_cases hJ : J = 0
    · subst hJ
      simp [h0, h0']
    · have : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [this, pow_zero, one_mul]
      exact hf J
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow h0' h1.le hr zero_le_one hfil).trans_lt (by simpa using h1)

theorem coeffNormLeOne_mvTaylorShiftSubConst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) :
    CoeffNormLeOne (mvTaylorShiftSubConst x F) ∧ constantCoeff (mvTaylorShiftSubConst x F) = 0 ∧ ‖Desingularization.NonarchimedeanAnalysis.evalTsum x F‖ ≤ 1 ∧
      (constantCoeff F = 0 → ‖Desingularization.NonarchimedeanAnalysis.evalTsum x F‖ < 1) := by
  refine ⟨coeffNormLeOne_sub_C (coeffNormLeOne_comp_translateSubst hx hF) (norm_evalTsum_le_one hx hF), ?_, norm_evalTsum_le_one hx hF,
    norm_evalTsum_lt_one hx hF⟩
  rw [mvTaylorShiftSubConst, map_sub, constantCoeff_comp_translateSubst hx (hasBoundedCoeffs_of_coeffNormLeOne hF), constantCoeff_C, sub_self]

theorem mvTaylorShiftSubConst_X {x : Fin j → P} (_hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (m : Fin j) : mvTaylorShiftSubConst x (X m) = X m ∧ Desingularization.NonarchimedeanAnalysis.evalTsum x (X m) = x m := by
  refine ⟨?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X x m⟩
  rw [mvTaylorShiftSubConst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  ring

theorem mvTaylorShiftSubConst_zero (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : mvTaylorShiftSubConst 0 F = F - C (constantCoeff F) := by
  have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (0 : Fin j → P) = fun m => X m := by
    funext m
    simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  rw [mvTaylorShiftSubConst, this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self, evalTsum_zero]

theorem comp_translateSubst_mul_add_sub_pow_C {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) (c : P) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (f * g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) g ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (f + g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f + Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) g ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) g ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (f ^ n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f ^ n ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (C c) = C c := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_translateSubst hx
  set H := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hA h0 h1
  have key : ∀ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = H a := fun _ => rfl
  set F : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := ⟨f, hasBoundedCoeffs_of_coeffNormLeOne hf⟩
  set G : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := ⟨g, hasBoundedCoeffs_of_coeffNormLeOne hg⟩
  have eF : f = (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
  have eG : g = (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
  refine ⟨?_, ?_, ?_, ?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C _ c⟩
  · rw [eF, eG, ← Subalgebra.coe_mul, key, key, key, map_mul]
  · rw [eF, eG, ← Subalgebra.coe_add, key, key, key, map_add]
  · rw [eF, eG, ← Subalgebra.coe_sub, key, key, key, map_sub]
  · rw [eF, ← SubmonoidClass.coe_pow, key, key, map_pow]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
