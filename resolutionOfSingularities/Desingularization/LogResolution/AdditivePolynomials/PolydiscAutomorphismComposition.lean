import Desingularization.LogResolution.AdditivePolynomials.FiberEvaluation
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma exists_isAdmissibleSubst_of_isPolydiscAutomorphism_pair {τ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ') :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ' := by
  obtain ⟨ρ1, h01, h11, h1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h02, h12, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  exact ⟨max ρ1 ρ2, le_max_of_le_left h01, max_lt h11 h12, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le h1 (le_max_left _ _),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le h2 (le_max_right _ _)⟩

lemma exists_isAdmissibleSubst_norm_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ ∧ ∀ m, ‖x m‖ ≤ ρ := by
  obtain ⟨ρ1, h01, h11, h1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h02, h12, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  exact ⟨max ρ1 ρ2, le_max_of_le_left h01, max_lt h11 h12, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le h1 (le_max_left _ _),
    fun m => (h2 m).trans (le_max_right _ _)⟩

lemma hasBoundedCoeffs_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp h h0 h1.le hf

lemma supNorm_comp_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le h h0 h1.le hf

lemma comp_add_of_hasBoundedCoeffs {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f + g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add h h0 h1 hf hg

lemma comp_mul_of_hasBoundedCoeffs {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f * g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f * Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul h h0 h1 hf hg

lemma comp_sub_of_hasBoundedCoeffs {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have e := comp_add_of_hasBoundedCoeffs hτ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at e; rw [e]; ring

lemma comp_sum_of_hasBoundedCoeffs {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      comp_add_of_hasBoundedCoeffs hτ (hf i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum s f fun i _ => hf i), ih]

lemma comp_comp_of_hasBoundedCoeffs {τ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ') {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' m)) f := by
  obtain ⟨ρ, h0, h1, h, h'⟩ := exists_isAdmissibleSubst_of_isPolydiscAutomorphism_pair hτ hσ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp h h' h0 h1 hf

lemma evalTsum_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m)) f := by
  obtain ⟨ρ, h0, h1, h, hr⟩ := exists_isAdmissibleSubst_norm_le hτ hx
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp h h0 h1 hr hf

lemma inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m) := by
  obtain ⟨ρ, h0, h1, h, hr⟩ := exists_isAdmissibleSubst_norm_le hτ hx
  exact fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le h h0 h1.le hr m).trans_lt h1

lemma evalTsum_zero_eq_constantCoeff (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) g = constantCoeff g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by by_contra hc; push_neg at hc; exact hI (Finsupp.ext hc)
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Pi.zero_apply]
    rw [Finset.prod_eq_zero (i := m) (Finsupp.mem_support_iff.2 hm) (by simp [zero_pow hm]), mul_zero]

lemma norm_evalTsum_of_hasConstantNorm {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm g) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum y g‖ = ‖constantCoeff g‖ := by
  classical
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hy
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨_, hg.2⟩
  have hc0 : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg.1
  have hsplit : Desingularization.NonarchimedeanAnalysis.evalTsum y g = constantCoeff g + Desingularization.NonarchimedeanAnalysis.evalTsum y (g - C (constantCoeff g)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; ring
  have htail : ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (g - C (constantCoeff g))‖ ≤ ‖constantCoeff g‖ * ρ := by
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hc0.le h0)
    intro I
    by_cases hI : I = 0
    · subst hI; simpa using mul_nonneg hc0.le h0
    · rw [norm_mul]
      have hdeg : 1 ≤ I.degree := by
        rw [Nat.one_le_iff_ne_zero]; intro hd; exact hI ((Finsupp.degree_eq_zero_iff I).1 hd)
      have hm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree h0 hr I
      have hcI : ‖coeff I (g - C (constantCoeff g))‖ ≤ ‖constantCoeff g‖ := by
        rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact hg.2 I
      calc ‖coeff I (g - C (constantCoeff g))‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ ‖constantCoeff g‖ * ρ ^ I.degree :=
            mul_le_mul hcI hm (norm_nonneg _) hc0.le
        _ ≤ ‖constantCoeff g‖ * ρ := mul_le_mul_of_nonneg_left (pow_le_of_le_one h0 h1.le (by omega)) hc0.le
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
  · exact max_eq_left (htail.trans (mul_le_of_le_one_right hc0.le h1.le))
  · intro he; rw [he] at htail
    nlinarith [norm_nonneg (Desingularization.NonarchimedeanAnalysis.evalTsum y (g - C (constantCoeff g)))]

lemma hasConstantNorm_jacobian_of_isPolydiscAutomorphism {σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ') : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') :=
  ⟨fun h0 => by have := hσ.2; rw [h0, norm_zero] at this; exact zero_ne_one this,
    fun I => by rw [hσ.2]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian (fun m => (hσ.1 m).1) I⟩

lemma isPolydiscAutomorphism_comp {τ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ') :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' m) := by
  obtain ⟨ρ, h0, h1, h, h'⟩ := exists_isAdmissibleSubst_of_isPolydiscAutomorphism_pair hτ hσ
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isPolydiscAutomorphism_of_isAdmissibleSubst h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp h h' h0 h1.le) ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp h h' h0 h1, map_mul, norm_mul, hτ.2, mul_one]
  have e := evalTsum_comp hτ (x := 0) (fun m => by simp) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian (fun m => (hσ.1 m).1)).hasBoundedCoeffs
  rw [evalTsum_zero_eq_constantCoeff] at e
  rw [e, norm_evalTsum_of_hasConstantNorm (hasConstantNorm_jacobian_of_isPolydiscAutomorphism hσ) (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hτ (fun m => by simp)), hσ.2]

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
