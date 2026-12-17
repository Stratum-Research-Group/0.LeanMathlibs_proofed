import Desingularization.LogResolution.ContractionFlows.TranslateVariableSubstitution
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma coeffNormLeOne_subst {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) : CoeffNormLeOne (subst G F) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hG m).2)]
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 G := isAdmissibleSubst_of_constantCoeff_eq_zero le_rfl hG
  intro I
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (hasBoundedCoeffs_of_coeffNormLeOne hF)) I).trans
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one (hasBoundedCoeffs_of_coeffNormLeOne hF)).trans (supNorm_le_one hF))

lemma substVar_taylorShiftSubConst {S₀ : P} {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (i : Fin j) (hxi : x i = S₀) {g : PowerSeries P}
    (hg : CoeffNormLeOne g) : substVar i (taylorShiftSubConst S₀ g) = mvTaylorShiftSubConst x (substVar i g) ∧ evalViaTaylorShift S₀ g = Desingularization.NonarchimedeanAnalysis.evalTsum x (substVar i g) := by
  have h1 := comp_translateSubst_substVar x i g
  rw [hxi] at h1
  have h2 : evalViaTaylorShift S₀ g = Desingularization.NonarchimedeanAnalysis.evalTsum x (substVar i g) := by
    rw [← constantCoeff_comp_translateSubst hx (hasBoundedCoeffs_of_coeffNormLeOne (coeffNormLeOne_substVar i hg)), h1, constantCoeff_substVar]; rfl
  refine ⟨?_, h2⟩
  rw [taylorShiftSubConst, substVar_sub, substVar_C, mvTaylorShiftSubConst, h1, h2]

lemma inOpenUnitPolydisc_const {S₀ : P} (h : ‖S₀‖ < 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun _ : Fin j => S₀) := fun _ => h

lemma taylorShift_C (s c : P) : taylorShift s (PowerSeries.C c) = PowerSeries.C c := by
  apply substVar_injective (0 : Fin 1)
  rw [← comp_translateSubst_substVar (fun _ : Fin 1 => s) 0, substVar_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma substVar_powerSeriesSubst (i : Fin j) {a : PowerSeries P} (ha : PowerSeries.constantCoeff a = 0)
    (h : PowerSeries P) : substVar i (PowerSeries.subst a h) = PowerSeries.subst (substVar i a) h := by
  rw [PowerSeries.subst_def, substVar_subst i (fun _ => ha)]; rfl

theorem coeffNormLeOne_taylorShiftSubConst {S₀ : P} (h : ‖S₀‖ < 1) {g : PowerSeries P} (hg : CoeffNormLeOne g) :
    CoeffNormLeOne (taylorShiftSubConst S₀ g) ∧ PowerSeries.constantCoeff (taylorShiftSubConst S₀ g) = 0 ∧ ‖evalViaTaylorShift S₀ g‖ ≤ 1 ∧
      (PowerSeries.constantCoeff g = 0 → ‖evalViaTaylorShift S₀ g‖ < 1) := by
  have hx := inOpenUnitPolydisc_const (j := 1) h
  obtain ⟨k1, k2⟩ := substVar_taylorShiftSubConst hx 0 rfl hg
  obtain ⟨r1, r2, r3, r4⟩ := coeffNormLeOne_mvTaylorShiftSubConst hx (coeffNormLeOne_substVar 0 hg)
  refine ⟨coeffNormLeOne_of_coeffNormLeOne_substVar 0 (k1 ▸ r1), ?_, k2 ▸ r3, fun h0 => k2 ▸ r4 (by rw [constantCoeff_substVar, h0])⟩
  rw [← constantCoeff_substVar (0 : Fin 1), k1, r2]

theorem taylorShiftSubConst_zero (g : PowerSeries P) : taylorShiftSubConst 0 g = g - PowerSeries.C (PowerSeries.constantCoeff g) ∧
    evalViaTaylorShift 0 g = PowerSeries.constantCoeff g := by
  have hr : taylorShift (0 : P) g = g := by
    apply substVar_injective (0 : Fin 1)
    have := comp_translateSubst_substVar (fun _ : Fin 1 => (0 : P)) 0 g
    have e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (fun _ : Fin 1 => (0 : P)) = fun m => X m := by funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self] at this; exact this.symm
  have hv : evalViaTaylorShift 0 g = PowerSeries.constantCoeff g := by rw [evalViaTaylorShift, hr]
  exact ⟨by rw [taylorShiftSubConst, hr, hv], hv⟩

theorem taylorShiftSubConst_X {S₀ : P} (h : ‖S₀‖ < 1) : taylorShiftSubConst S₀ PowerSeries.X = PowerSeries.X ∧ evalViaTaylorShift S₀ PowerSeries.X = S₀ := by
  have hx := inOpenUnitPolydisc_const (j := 1) h
  have hX1 : CoeffNormLeOne (X 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P) := fun I => by classical rw [coeff_X]; split_ifs <;> simp
  have hX : CoeffNormLeOne (PowerSeries.X : PowerSeries P) := coeffNormLeOne_of_coeffNormLeOne_substVar (0 : Fin 1) (by rw [substVar_X]; exact hX1)
  obtain ⟨k1, k2⟩ := substVar_taylorShiftSubConst hx 0 rfl hX
  obtain ⟨r1, r2⟩ := mvTaylorShiftSubConst_X hx 0
  refine ⟨substVar_injective (0 : Fin 1) ?_, ?_⟩
  · rw [k1, substVar_X, r1]
  · rw [k2, substVar_X, r2]

theorem taylorShift_mul_add_sub_pow_C {S₀ : P} (h : ‖S₀‖ < 1) {f g : PowerSeries P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) (c : P) (n : ℕ) :
    taylorShift S₀ (f * g) = taylorShift S₀ f * taylorShift S₀ g ∧ taylorShift S₀ (f + g) = taylorShift S₀ f + taylorShift S₀ g ∧
    taylorShift S₀ (f - g) = taylorShift S₀ f - taylorShift S₀ g ∧ taylorShift S₀ (f ^ n) = taylorShift S₀ f ^ n ∧
    taylorShift S₀ (PowerSeries.C c) = PowerSeries.C c := by
  have hx := inOpenUnitPolydisc_const (j := 1) h
  have T : ∀ q : PowerSeries P, substVar 0 (taylorShift S₀ q) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => S₀) (substVar 0 q) :=
    fun q => (comp_translateSubst_substVar (fun _ : Fin 1 => S₀) 0 q).symm
  obtain ⟨a1, a2, a3, a4, -⟩ := comp_translateSubst_mul_add_sub_pow_C hx (coeffNormLeOne_substVar 0 hf) (coeffNormLeOne_substVar 0 hg) c n
  refine ⟨substVar_injective (0 : Fin 1) ?_, substVar_injective (0 : Fin 1) ?_, substVar_injective (0 : Fin 1) ?_,
    substVar_injective (0 : Fin 1) ?_, taylorShift_C S₀ c⟩
  · rw [T, substVar_mul, a1, substVar_mul, T, T]
  · rw [T, substVar_add, a2, substVar_add, T, T]
  · rw [T, substVar_sub, a3, substVar_sub, T, T]
  · rw [T, substVar_pow, a4, substVar_pow, T]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
