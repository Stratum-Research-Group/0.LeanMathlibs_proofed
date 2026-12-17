import Desingularization.SemistableReduction.TaylorPolydiscs.IsometricArtinSchreierSubstitution
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Polynomial

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PartialDerivatives

section
variable {Kb : Type u} [NormedField Kb]

noncomputable abbrev subfieldNontriviallyNormedField (Kc : Subfield Kb) (h : ∃ x ∈ Kc, 1 < ‖x‖) : NontriviallyNormedField Kc where
  __ := SubfieldClass.toNormedField Kc
  non_trivial := by obtain ⟨x, hx, h1⟩ := h; exact ⟨⟨x, hx⟩, h1⟩

instance instContinuousSMulSubfield (Kc : Subfield Kb) : ContinuousSMul Kc Kb :=
  ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩

theorem isClosed_finiteDimensional_submodule [CompleteSpace Kb] (Kc : Subfield Kb) (hc : IsClosed (Kc : Set Kb))
    (h : ∃ x ∈ Kc, 1 < ‖x‖) (W : Submodule Kc Kb) [FiniteDimensional Kc W] :
    IsClosed (W : Set Kb) := by
  refine @Submodule.closed_of_finiteDimensional Kc Kb (subfieldNontriviallyNormedField Kc h) ?_ _ _ _ _ _ _ W ?_
  · letI := subfieldNontriviallyNormedField Kc h
    have hi : Isometry (Subtype.val : Kc → Kb) := Isometry.of_dist_eq fun x y => rfl
    rw [completeSpace_iff_isComplete_range hi.isUniformInducing]
    rw [Subtype.range_coe]
    exact hc.isComplete
  · assumption

theorem isClosed_adjoin_integral [CompleteSpace Kb] (Kc : Subfield Kb) (hc : IsClosed (Kc : Set Kb))
    (h : ∃ x ∈ Kc, 1 < ‖x‖) {θ : Kb} (hθ : IsIntegral Kc θ) :
    IsClosed ((IntermediateField.adjoin Kc {θ}).toSubfield : Set Kb) := by
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}) :=
    IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}).toSubalgebra.toSubmodule := this
  exact isClosed_finiteDimensional_submodule Kc hc h (IntermediateField.adjoin Kc {θ}).toSubalgebra.toSubmodule

end

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

section
variable {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {σ : G.E →+* G.E}

lemma isClosed_fieldRange (hσ : IsIsometricSubstitution G W σ) : IsClosed (σ.fieldRange : Set G.E) := by
  rw [RingHom.coe_fieldRange]
  exact (AddMonoidHomClass.isometry_of_norm σ hσ.1).isUniformInducing.isComplete_range.isClosed

lemma exists_one_lt_norm_mem_fieldRange (hσ : IsIsometricSubstitution G W σ) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∃ x ∈ σ.fieldRange, 1 < ‖x‖ := by
  obtain ⟨l, hl⟩ := hon 2 (by norm_num)
  exact ⟨gaussFieldConst G l, ⟨gaussFieldConst G l, apply_gaussFieldConst_of_subst hσ.2 l⟩, by rw [norm_gaussFieldConst, hl]; norm_num⟩

lemma exists_radicialApprox_fieldRange (hσ : IsIsometricSubstitution G W σ) (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst W g) ≤ c) :
    ∃ (e : ℕ) (c : ℝ), 0 < c ∧ c < 1 ∧ ∀ z : G.E, ∃ s ∈ σ.fieldRange,
      ‖z ^ p ^ (e + 1) - s‖ ≤ c * ‖z‖ ^ p ^ (e + 1) := by
  obtain ⟨e, c, hc, hrad⟩ := hrad
  set c' := max c (1 / 2)
  have hc'1 : c' < 1 := max_lt hc (by norm_num)
  have hc'2 : 1 / 2 ≤ c' := le_max_right _ _
  have hO : ∀ f : G.O, ∃ s ∈ σ.fieldRange, ‖G.ψ f ^ p ^ e - s‖ ≤ c' * ‖G.ψ f‖ ^ p ^ e := by
    intro f
    obtain ⟨s, hs, h1⟩ := radicialApprox_psi_of_subst hb hσ.2 hon (pow_pos hp.out.pos e) hrad f
    exact ⟨s, hs, h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  refine ⟨e, c', by linarith, hc'1, fun z => ?_⟩
  have := charP_gaussField G
  have h2 := radicialApprox_pow_mul_char (K := σ.fieldRange) (q := p ^ e) (by linarith) hc'1.le
    (radicialApprox_of_forall_psi e hc'1 hc'2 hO) z
  rwa [← pow_succ] at h2

lemma eq_top_of_fieldRange_le_of_isClosed (hσ : IsIsometricSubstitution G W σ) (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst W g) ≤ c)
    {F : Subfield G.E} (hKF : σ.fieldRange ≤ F) (hu : ∀ m, G.ψ (G.u m) ∈ F)
    (hF : IsClosed (F : Set G.E)) : F = ⊤ := by
  obtain ⟨e, c, hc0, hc1, h⟩ := exists_radicialApprox_fieldRange hσ hb hon hrad
  exact eq_top_of_isClosed_of_radicialApprox hKF hu hF hc0 hc1 e h

end

end Desingularization.SemistableReduction.UniversalPolydiscs.PartialDerivatives
