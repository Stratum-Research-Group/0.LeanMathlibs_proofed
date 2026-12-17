import Desingularization.LogResolution.ContractionFlows.TaylorShiftSubstitution
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma continuous_of_isIsometric {g : P →+* P} (hg : IsIsometric g) : Continuous g :=
  AddMonoidHomClass.continuous_of_bound g 1 (fun x => by rw [hg x, one_mul])

lemma map_monomialSubst (g : P →+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    map g (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map g (τ m)) I := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]; rw [map_finsuppProd]; simp only [map_pow]

lemma map_monomialEval (g : P →+* P) (a : Fin j → P) (I : Fin j →₀ ℕ) :
    g (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => g (a m)) I := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]; rw [map_finsuppProd]; simp only [map_pow]

lemma map_comp_of_isAdmissibleSubst {g : P →+* P} (hg : IsIsometric g) {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    map g (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map g (τ m)) (map g F) := by
  ext J
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA h0 h1 hF J).map_tsum g (continuous_of_isIsometric hg)]
  congr 1; ext I
  rw [map_mul, ← map_monomialSubst, coeff_map, coeff_map]

lemma map_evalTsum {g : P →+* P} (hg : IsIsometric g) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : g (Desingularization.NonarchimedeanAnalysis.evalTsum x F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (x m)) (map g F) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hx hF).map_tsum g (continuous_of_isIsometric hg)]
  congr 1; ext I; rw [map_mul, map_monomialEval, coeff_map]

lemma map_translateSubst (g : P →+* P) (x : Fin j → P) (m : Fin j) :
    map g (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x m) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (fun m => g (x m)) m := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, map_add, map_C, map_X]

theorem mvTaylorShiftSubConst_map {g : P →+* P} (hg : IsIsometric g) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : CoeffNormLeOne F) : map g (mvTaylorShiftSubConst x F) = mvTaylorShiftSubConst (fun m => g (x m)) (map g F) ∧
      g (Desingularization.NonarchimedeanAnalysis.evalTsum x F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (x m)) (map g F) := by
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := hasBoundedCoeffs_of_coeffNormLeOne hF
  have hev := map_evalTsum hg hx hFb
  refine ⟨?_, hev⟩
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_translateSubst hx
  rw [mvTaylorShiftSubConst, mvTaylorShiftSubConst, map_sub, map_C, map_comp_of_isAdmissibleSubst hg hA h0 h1 hFb, hev]
  congr 2
  funext m; exact map_translateSubst g x m

theorem mvTaylorShiftSubConst_comp {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : CoeffNormLeOne F) :
    mvTaylorShiftSubConst x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = subst (fun m => mvTaylorShiftSubConst x (τ m)) (mvTaylorShiftSubConst (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m)) F) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m)) F := by
  obtain ⟨ρ₁, h01, h11, hA1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ₂, -, h12, hx2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  have h0 : 0 ≤ max ρ₁ ρ₂ := le_max_of_le_left h01
  have h1 : max ρ₁ ρ₂ < 1 := max_lt h11 h12
  have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ₁ ρ₂) τ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA1 (le_max_left _ _)
  have hxρ : ∀ m, ‖x m‖ ≤ max ρ₁ ρ₂ := fun m => (hx2 m).trans (le_max_right _ _)
  set ρ := max ρ₁ ρ₂ with hρ
  set y : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m) with hy
  have hyρ : ∀ m, ‖y m‖ ≤ ρ := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hAτ h0 h1.le hxρ m
  have hAx : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hxρ
  have hAy : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hyρ
  have hτI : ∀ m, CoeffNormLeOne (τ m) := fun m => (hτ.1 m).1
  set τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => mvTaylorShiftSubConst x (τ m) with hτ'
  have hτ'i : ∀ m, CoeffNormLeOne (τ' m) ∧ constantCoeff (τ' m) = 0 := fun m =>
    ⟨(coeffNormLeOne_mvTaylorShiftSubConst hx (hτI m)).1, (coeffNormLeOne_mvTaylorShiftSubConst hx (hτI m)).2.1⟩
  have hAτ' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ' := isAdmissibleSubst_of_constantCoeff_eq_zero h0 hτ'i
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := hasBoundedCoeffs_of_coeffNormLeOne hF
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = Desingularization.NonarchimedeanAnalysis.evalTsum y F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hAτ h0 h1 hxρ hFb
  refine ⟨?_, hev⟩
  have h2 : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (τ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y m) := by
    funext m
    rw [comp_translateSubst hAτ' h0 h1]; simp only [hτ', mvTaylorShiftSubConst, hy]; ring
  have hryb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y) F) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAy h0 h1.le hFb
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hτ'i m).2), mvTaylorShiftSubConst, mvTaylorShiftSubConst, comp_sub hAτ' h0 h1 hryb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
    hev, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAx hAτ h0 h1 hFb, h2, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAτ' hAy h0 h1 hFb]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
