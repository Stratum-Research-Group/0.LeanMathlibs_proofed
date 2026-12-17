import Desingularization.SemistableReduction.PthRootSeries.MonomialSubst
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma coeffsNormLeOne_subst_of_constantCoeff_eq_zero {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffsNormLeOne (G m) ∧ constantCoeff (G m) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffsNormLeOne F) : CoeffsNormLeOne (subst G F) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hG m).2)]
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 G := admissible_of_constantCoeff_eq_zero le_rfl hG
  intro I
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (isBdd_of_coeffsNormLeOne hF)) I).trans
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one (isBdd_of_coeffsNormLeOne hF)).trans (supNorm_le_one hF))

lemma substVariable_taylorSubValue_eq_mvTaylorSubValue {S₀ : P} {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (i : Fin j) (hxi : x i = S₀) {g : PowerSeries P}
    (hg : CoeffsNormLeOne g) : substVariable i (taylorSubValue S₀ g) = mvTaylorSubValue x (substVariable i g) ∧ valueAt S₀ g = Desingularization.NonarchimedeanAnalysis.evalTsum x (substVariable i g) := by
  have h1 := comp_translate_substVariable x i g
  rw [hxi] at h1
  have h2 : valueAt S₀ g = Desingularization.NonarchimedeanAnalysis.evalTsum x (substVariable i g) := by
    rw [← constantCoeff_comp_translate hx (isBdd_of_coeffsNormLeOne (coeffsNormLeOne_substVariable i hg)), h1, constantCoeff_substVariable]; rfl
  refine ⟨?_, h2⟩
  rw [taylorSubValue, substVariable_sub, substVariable_C, mvTaylorSubValue, h1, h2]

lemma const_mem_disc_of_norm_lt_one {S₀ : P} (h : ‖S₀‖ < 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun _ : Fin j => S₀) := fun _ => h

lemma taylorExpansionAt_C (s c : P) : taylorExpansionAt s (PowerSeries.C c) = PowerSeries.C c := by
  apply substVariable_injective (0 : Fin 1)
  rw [← comp_translate_substVariable (fun _ : Fin 1 => s) 0, substVariable_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma substVariable_powerSeriesSubst (i : Fin j) {a : PowerSeries P} (ha : PowerSeries.constantCoeff a = 0)
    (h : PowerSeries P) : substVariable i (PowerSeries.subst a h) = PowerSeries.subst (substVariable i a) h := by
  rw [PowerSeries.subst_def, substVariable_subst i (fun _ => ha)]; rfl

theorem taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le {S₀ : P} (h : ‖S₀‖ < 1) {g : PowerSeries P} (hg : CoeffsNormLeOne g) :
    CoeffsNormLeOne (taylorSubValue S₀ g) ∧ PowerSeries.constantCoeff (taylorSubValue S₀ g) = 0 ∧ ‖valueAt S₀ g‖ ≤ 1 ∧
      (PowerSeries.constantCoeff g = 0 → ‖valueAt S₀ g‖ < 1) := by
  have hx := const_mem_disc_of_norm_lt_one (j := 1) h
  obtain ⟨k1, k2⟩ := substVariable_taylorSubValue_eq_mvTaylorSubValue hx 0 rfl hg
  obtain ⟨r1, r2, r3, r4⟩ := coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx (coeffsNormLeOne_substVariable 0 hg)
  refine ⟨coeffsNormLeOne_of_substVariable 0 (k1 ▸ r1), ?_, k2 ▸ r3, fun h0 => k2 ▸ r4 (by rw [constantCoeff_substVariable, h0])⟩
  rw [← constantCoeff_substVariable (0 : Fin 1), k1, r2]

theorem taylorSubValue_zero_and_valueAt_zero (g : PowerSeries P) : taylorSubValue 0 g = g - PowerSeries.C (PowerSeries.constantCoeff g) ∧
    valueAt 0 g = PowerSeries.constantCoeff g := by
  have hr : taylorExpansionAt (0 : P) g = g := by
    apply substVariable_injective (0 : Fin 1)
    have := comp_translate_substVariable (fun _ : Fin 1 => (0 : P)) 0 g
    have e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (fun _ : Fin 1 => (0 : P)) = fun m => X m := by funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self] at this; exact this.symm
  have hv : valueAt 0 g = PowerSeries.constantCoeff g := by rw [valueAt, hr]
  exact ⟨by rw [taylorSubValue, hr, hv], hv⟩

theorem taylorSubValue_X_and_valueAt_X {S₀ : P} (h : ‖S₀‖ < 1) : taylorSubValue S₀ PowerSeries.X = PowerSeries.X ∧ valueAt S₀ PowerSeries.X = S₀ := by
  have hx := const_mem_disc_of_norm_lt_one (j := 1) h
  have hX1 : CoeffsNormLeOne (X 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P) := fun I => by classical rw [coeff_X]; split_ifs <;> simp
  have hX : CoeffsNormLeOne (PowerSeries.X : PowerSeries P) := coeffsNormLeOne_of_substVariable (0 : Fin 1) (by rw [substVariable_X]; exact hX1)
  obtain ⟨k1, k2⟩ := substVariable_taylorSubValue_eq_mvTaylorSubValue hx 0 rfl hX
  obtain ⟨r1, r2⟩ := mvTaylorSubValue_X_and_evalAt_X hx 0
  refine ⟨substVariable_injective (0 : Fin 1) ?_, ?_⟩
  · rw [k1, substVariable_X, r1]
  · rw [k2, substVariable_X, r2]

theorem taylorExpansionAt_mul_add_sub_pow_C {S₀ : P} (h : ‖S₀‖ < 1) {f g : PowerSeries P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) (c : P) (n : ℕ) :
    taylorExpansionAt S₀ (f * g) = taylorExpansionAt S₀ f * taylorExpansionAt S₀ g ∧ taylorExpansionAt S₀ (f + g) = taylorExpansionAt S₀ f + taylorExpansionAt S₀ g ∧
    taylorExpansionAt S₀ (f - g) = taylorExpansionAt S₀ f - taylorExpansionAt S₀ g ∧ taylorExpansionAt S₀ (f ^ n) = taylorExpansionAt S₀ f ^ n ∧
    taylorExpansionAt S₀ (PowerSeries.C c) = PowerSeries.C c := by
  have hx := const_mem_disc_of_norm_lt_one (j := 1) h
  have T : ∀ q : PowerSeries P, substVariable 0 (taylorExpansionAt S₀ q) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => S₀) (substVariable 0 q) :=
    fun q => (comp_translate_substVariable (fun _ : Fin 1 => S₀) 0 q).symm
  obtain ⟨a1, a2, a3, a4, -⟩ := comp_translate_map_ring_ops hx (coeffsNormLeOne_substVariable 0 hf) (coeffsNormLeOne_substVariable 0 hg) c n
  refine ⟨substVariable_injective (0 : Fin 1) ?_, substVariable_injective (0 : Fin 1) ?_, substVariable_injective (0 : Fin 1) ?_,
    substVariable_injective (0 : Fin 1) ?_, taylorExpansionAt_C S₀ c⟩
  · rw [T, substVariable_mul, a1, substVariable_mul, T, T]
  · rw [T, substVariable_add, a2, substVariable_add, T, T]
  · rw [T, substVariable_sub, a3, substVariable_sub, T, T]
  · rw [T, substVariable_pow, a4, substVariable_pow, T]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
