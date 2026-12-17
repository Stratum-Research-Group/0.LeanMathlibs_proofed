import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds
import Desingularization.CompleteValuedFields.FormalPartialDerivComp
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def translate (a : Fin j → P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => C (a l) + X l

lemma hasIntegralCoeffs_C_add {a : P} (ha : ‖a‖ ≤ 1) {τ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs τ)
    (h0 : constantCoeff τ = 0) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C a + τ) := by
  classical
  intro I
  rw [map_add, coeff_C]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply, h0, add_zero]
    exact ha
  · rw [if_neg hI, zero_add]
    exact hτ I

lemma hasIntegralCoeffs_X (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma isAdmissibleSubst_translate {a : Fin j → P} {ρ : ℝ} (ha : ∀ m, ‖a m‖ ≤ ρ) (hρ1 : ρ ≤ 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (translate a) := fun m =>
  ⟨hasIntegralCoeffs_C_add ((ha m).trans hρ1) (hasIntegralCoeffs_X m) (constantCoeff_X m), by simp [translate, ha m]⟩

lemma constantCoeff_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1
  ext I
  congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma constantCoeff_comp_translate (a : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  rw [constantCoeff_comp]
  simp [translate]

variable [CompleteSpace P]

lemma coeff_single_one_comp_translate {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (b : Fin j) : coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hs : ∀ c, Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (translate a c) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X c) := fun c => formalPartialDeriv_C_add b (a c) (X c)
  rw [← constantCoeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp (isAdmissibleSubst_translate hρ hρ1.le) hρ0 hρ1 hf b, map_sum, Finset.sum_eq_single b]
  · rw [map_mul, constantCoeff_comp_translate, hs, constantCoeff_formalPartialDeriv, coeff_X, if_pos rfl, mul_one]
  · intro c _ hcb
    rw [map_mul, hs, constantCoeff_formalPartialDeriv, coeff_X, if_neg, mul_zero]
    intro h
    exact hcb (Finsupp.single_left_injective one_ne_zero h).symm
  · intro h
    exact absurd (Finset.mem_univ b) h

lemma comp_C_add_X {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (c : P) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (C c + X l) = C c + τ l := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

lemma subst_comp_translate {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hτ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ l)) (h0 : ∀ l, constantCoeff (τ l) = 0) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    subst τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate a) f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + τ l) f := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun l => ⟨hτ l, by rw [h0 l, norm_zero]; exact hρ0⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA (isAdmissibleSubst_translate hρ hρ1.le) hρ0 hρ1 hf]
  congr 1
  funext l
  exact comp_C_add_X hA hρ0 hρ1 (a l) l

end

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem norm_coeff_le_of_norm_evalTsum_le {j : ℕ} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {c : ℝ}
    (h : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ ≤ c) (I : Fin j →₀ ℕ) : ‖coeff I f‖ ≤ c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hgt⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hP hf (lt_of_lt_of_le hlt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I))
  exact absurd (h a ha) (not_le.2 hgt)

end

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem
