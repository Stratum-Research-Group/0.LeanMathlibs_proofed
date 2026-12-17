import Desingularization.SemistableReduction.PthRootSeries.MvTaylorSubValue
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma comp_sub {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have key : ∀ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1 a := fun _ => rfl
  have eF : f = ((⟨f, hf⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
  have eG : g = ((⟨g, hg⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
  rw [eF, eG, ← Subalgebra.coe_sub, key, key, key, map_sub]

lemma comp_translate_eq_C_add {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (y : Fin j → P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y m) = C (y m) + τ m := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

lemma admissible_of_constantCoeff_eq_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, CoeffsNormLeOne (G m) ∧ constantCoeff (G m) = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ G :=
  fun m => ⟨(hG m).1, by rw [(hG m).2, norm_zero]; exact hρ0⟩

theorem mvTaylorSubValue_subst_and_evalAt_subst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, CoeffsNormLeOne (G m) ∧ constantCoeff (G m) = 0) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffsNormLeOne F) :
    mvTaylorSubValue x (subst G F) = subst (fun m => mvTaylorSubValue x (G m)) (mvTaylorSubValue (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m)) F) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum x (subst G F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m)) F := by
  set y : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun m => norm_evalAt_lt_one_of_constantCoeff_eq_zero hx (hG m).1 (hG m).2
  obtain ⟨ρ, h0, h1, hrx, hry⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc hx hyD
  have hAx : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hrx
  have hAy : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hry
  have hAG : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ G := admissible_of_constantCoeff_eq_zero h0 hG
  set τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => mvTaylorSubValue x (G m) with hτ'
  have hτ'i : ∀ m, CoeffsNormLeOne (τ' m) ∧ constantCoeff (τ' m) = 0 := fun m =>
    ⟨(coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx (hG m).1).1, (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx (hG m).1).2.1⟩
  have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ' := admissible_of_constantCoeff_eq_zero h0 hτ'i
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := isBdd_of_coeffsNormLeOne hF
  have hsub : subst G F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp G F := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hG m).2) F).symm
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum x (subst G F) = Desingularization.NonarchimedeanAnalysis.evalTsum y F := by
    rw [hsub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hAG h0 h1 hrx hFb]
  refine ⟨?_, hev⟩
  have h2 : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (G m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y m) := by
    funext m
    rw [comp_translate_eq_C_add hAτ h0 h1]; simp only [hτ', mvTaylorSubValue, hy]; ring
  have hryb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y) F) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAy h0 h1.le hFb
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hτ'i m).2), mvTaylorSubValue, mvTaylorSubValue, comp_sub hAτ h0 h1 hryb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
    hev, hsub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAx hAG h0 h1 hFb, h2, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAτ hAy h0 h1 hFb]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
