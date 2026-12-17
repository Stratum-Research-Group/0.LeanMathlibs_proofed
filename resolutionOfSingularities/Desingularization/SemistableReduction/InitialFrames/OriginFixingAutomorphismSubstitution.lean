import Desingularization.SemistableReduction.InitialFrames.InvariantBoundedSeries
import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance

variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem evalAt_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (subst w g) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (w m)) g := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact h0⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA h0 h1 hr hg]

theorem inDisc_evalAt_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (w m)) := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact h0⟩
  exact fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA h0 h1.le hr m).trans_lt h1

theorem exists_eq_subst_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : UniversalPolydiscs.IsAutFixingOrigin v) {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) :
    ∃ h' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h' ∧ h = subst v h' := by
  obtain ⟨σ', hσ, h1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hv.1
  obtain ⟨ρ1, a0, a1, hA1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hv.1
  obtain ⟨ρ2, b0, b1, hA2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  have hA1' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA1 (le_max_left ρ1 ρ2)
  have hA2' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA2 (le_max_right ρ1 ρ2)
  have m0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left a0
  have m1 : max ρ1 ρ2 < 1 := max_lt a1 b1
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA2' m0 m1.le hh, ?_⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv.2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA1' hA2' m0 m1 hh]
  simp only [h1]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self h).symm

theorem isIntegral_artinSchreierSubst (p : ℕ) [hp : Fact p.Prime] (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (UniversalPolydiscs.artinSchreierSubst p a π m) := by
  classical
  intro I
  unfold UniversalPolydiscs.artinSchreierSubst
  have hX : ∀ (m' : Fin j) (J : Fin j →₀ ℕ), ‖coeff J (X m' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
    intro m' J; rw [coeff_X]; split_ifs <;> simp
  split_ifs with h
  · subst h
    rw [map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [X_pow_eq, coeff_monomial]; split_ifs <;> simp
    · rw [norm_neg, coeff_C_mul, norm_mul, norm_pow]
      calc ‖π‖ ^ (p - 1) * ‖coeff I (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hπ.le) (hX m I) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · exact hX m I

theorem constantCoeff_artinSchreierSubst (p : ℕ) [hp : Fact p.Prime] (a : Fin j) (π : P) (m : Fin j) :
    constantCoeff (UniversalPolydiscs.artinSchreierSubst p a π m) = 0 := by
  unfold UniversalPolydiscs.artinSchreierSubst; split_ifs
  · simp [hp.out.ne_zero]
  · simp

end Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance
