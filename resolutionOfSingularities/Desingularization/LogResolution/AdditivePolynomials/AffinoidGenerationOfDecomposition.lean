import Desingularization.LogResolution.AdditivePolynomials.MonomialSeriesEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_isAffinoidGenerated_of_restricted_decomposition [CompleteSpace P] (hT : TateSubmoduleNormedGenerators.{u}) {r s : ℕ} (CC : Subring P)
    (hCC : IsClosed (CC : Set P)) (E : Subfield P) (hE : IsClosed (E : Set P))
    (hEC : E.toSubring ≤ CC) (hval : ∀ ρ : ℝ, 0 ≤ ρ → ∃ l ∈ E, ‖l‖ = ρ)
    (a₀ : Fin r → P) (ha₀ : ∀ ν, a₀ ν ∈ CC ∧ ‖a₀ ν‖ ≤ 1) (w : Fin s → P) (hw : ∀ J, ‖w J‖ ≤ 1)
    (hdec : ∀ y ∈ CC, ∃ Z : Fin s → MvPowerSeries (Fin r) P, (∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted (Z J)) ∧
      (∀ J I, coeff I (Z J) ∈ E ∧ ‖coeff I (Z J)‖ ≤ ‖y‖) ∧ y = ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (Z J) * w J) :
    ∃ (t : ℕ) (a : Fin (r + t) → P), IsAffinoidGenerated E CC a := by
  classical
  have : CompleteSpace E := hE.completeSpace_coe
  have ha1 : ∀ ν, ‖a₀ ν‖ ≤ 1 := fun ν => (ha₀ ν).2
  have hEC' : ∀ e ∈ E, e ∈ CC := fun e he => hEC he
  let lift : MvPowerSeries (Fin r) E →+* MvPowerSeries (Fin r) P := MvPowerSeries.map E.subtype
  have hcl : ∀ c I, coeff I (lift c) = ((coeff I c : E) : P) := fun c I => rfl
  have hrl : ∀ c, Desingularization.NonarchimedeanAnalysis.IsRestricted c → Desingularization.NonarchimedeanAnalysis.IsRestricted (lift c) := fun c hc δ hδ => hc δ hδ
  let Φ : (Fin s → MvPowerSeries (Fin r) E) → P := fun Z => ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (Z J)) * w J
  have hliftmem : ∀ c, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift c) ∈ CC := fun c =>
    evalTsum_mem CC hCC a₀ (fun ν => (ha₀ ν).1) _ (fun I => by rw [hcl]; exact hEC' _ (coeff I c).2)
  let M : Set (Fin s → MvPowerSeries (Fin r) E) := {Z | (∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted (Z J)) ∧ Φ Z ∈ CC}
  have h0 : (0 : Fin s → MvPowerSeries (Fin r) E) ∈ M :=
    ⟨fun J => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, by simp [Φ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]⟩
  have hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M := fun x hx y hy => by
    refine ⟨fun J => by simpa using isRestricted_add (hx.1 J) (hy.1 J), ?_⟩
    have : Φ (x + y) = Φ x + Φ y := by
      simp only [Φ, Pi.add_apply, map_add, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add ha1 (hrl _ (hx.1 _)) (hrl _ (hy.1 _)),
        add_mul, Finset.sum_add_distrib]
    rw [this]; exact CC.add_mem hx.2 hy.2
  have hsmul : ∀ c : MvPowerSeries (Fin r) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c → ∀ x ∈ M, c • x ∈ M := fun c hc x hx => by
    refine ⟨fun J => by simpa using isRestricted_mul hc (hx.1 J), ?_⟩
    have : Φ (c • x) = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift c) * Φ x := by
      simp only [Φ, Pi.smul_apply, smul_eq_mul, map_mul,
        Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul ha1 (hrl _ hc) (hrl _ (hx.1 _)), Finset.mul_sum, mul_assoc]
    rw [this]; exact CC.mul_mem (hliftmem c) hx.2
  obtain ⟨t, g, hgM, hdecT⟩ := hT E r s M (fun x hx => hx.1) h0 hadd hsmul
  let n : Fin t → ℝ := fun l => ⨆ J, Desingularization.NonarchimedeanAnalysis.supNorm (g l J)
  have hn0 : ∀ l, 0 ≤ n l := fun l => Real.iSup_nonneg fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hsn : ∀ l J, Desingularization.NonarchimedeanAnalysis.supNorm (g l J) ≤ n l := fun l J =>
    le_ciSup (f := fun J => Desingularization.NonarchimedeanAnalysis.supNorm (g l J)) (Set.finite_range _).bddAbove J
  have hΦg : ∀ l, ‖Φ (g l)‖ ≤ n l := fun l =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hn0 l) fun J _ => by
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hw J)).trans ?_
      refine (norm_evalTsum_le ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => ?_).trans (hsn l J)
      rw [hcl]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted ((hgM l).1 J)) I
  choose lam hlamE hlamn using fun l => hval (n l) (hn0 l)
  let v : Fin t → P := fun l => Φ (g l) * (lam l)⁻¹
  have hΦv : ∀ l, Φ (g l) = lam l * v l := fun l => by
    by_cases hl : lam l = 0
    · have : ‖Φ (g l)‖ ≤ 0 := by
        have h := hΦg l; rw [← hlamn l, hl, norm_zero] at h; exact h
      simp [v, hl, norm_le_zero_iff.1 this]
    · simp only [v]; field_simp
  have hv1 : ∀ l, ‖v l‖ ≤ 1 := fun l => by
    simp only [v, norm_mul, norm_inv]
    by_cases hl : lam l = 0
    · simp [hl]
    · have hp : 0 < ‖lam l‖ := norm_pos_iff.2 hl
      rw [mul_inv_le_iff₀ hp, one_mul, hlamn l]; exact hΦg l
  have hvC : ∀ l, v l ∈ CC := fun l => CC.mul_mem (hgM l).2 (hEC' _ (E.inv_mem (hlamE l)))
  let a : Fin (r + t) → P := Fin.append a₀ v
  have ha : ∀ ν, a ν ∈ CC ∧ ‖a ν‖ ≤ 1 := by
    intro ν
    refine Fin.addCases (fun i => ?_) (fun l => ?_) ν
    · simp only [a, Fin.append_left]; exact ha₀ i
    · simp only [a, Fin.append_right]; exact ⟨hvC l, hv1 l⟩
  have hstep : ∀ y ∈ (CC : Set P), ∃ z : Fin 1 → MvPolynomial (Fin (r + t)) P,
      (∀ J α, (z J).coeff α ∈ E ∧ ‖(z J).coeff α‖ ≤ ‖y‖) ∧
      y - ∑ J, MvPolynomial.eval a (z J) * (fun _ => (1 : P)) J ∈ (CC : Set P) ∧
      ‖y - ∑ J, MvPolynomial.eval a (z J) * (fun _ => (1 : P)) J‖ ≤ 1 / 2 * ‖y‖ := by
    intro y hy
    by_cases hy0 : y = 0
    · refine ⟨fun _ => 0, fun J α => by simp [E.zero_mem], by simp [hy0, CC.zero_mem], by simp [hy0]⟩
    have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
    obtain ⟨Z, hZr, hZc, hZe⟩ := hdec y hy
    let Z' : Fin s → MvPowerSeries (Fin r) E := fun J I => ⟨coeff I (Z J), (hZc J I).1⟩
    have hlZ : ∀ J, lift (Z' J) = Z J := fun J => by ext I; rw [hcl]; rfl
    have hΦZ : Φ Z' = y := by simp only [Φ, hlZ]; exact hZe.symm
    have hZ'M : Z' ∈ M := ⟨fun J δ hδ => hZr J δ hδ, by rw [hΦZ]; exact hy⟩
    obtain ⟨c, hcr, hZ'eq, hcn⟩ := hdecT Z' hZ'M
    have hsupZ : ⨆ i', Desingularization.NonarchimedeanAnalysis.supNorm (Z' i') ≤ ‖y‖ :=
      Real.iSup_le (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => (hZc i I).2) (norm_nonneg _)
    have hcn' : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm (c l) * n l ≤ ‖y‖ := by
      intro l
      rcases isEmpty_or_nonempty (Fin s) with hs | hs
      · have : n l = 0 := Real.iSup_of_isEmpty _
        rw [this, mul_zero]; exact hyp.le
      · obtain ⟨J, hJ⟩ := exists_eq_ciSup_of_finite (f := fun J => Desingularization.NonarchimedeanAnalysis.supNorm (g l J))
        show Desingularization.NonarchimedeanAnalysis.supNorm (c l) * (⨆ J, Desingularization.NonarchimedeanAnalysis.supNorm (g l J)) ≤ ‖y‖
        rw [← hJ]; exact (hcn l J).trans hsupZ
    have hyeq : y = ∑ l, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (c l)) * (lam l * v l) := by
      rw [← hΦZ, hZ'eq]
      simp only [← hΦv]
      have hJ : ∀ J, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (∑ l, c l * g l J)) =
          ∑ l, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (c l)) * Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (g l J)) := fun J => by
        rw [map_sum, evalTsum_sum ha1 _ _ (fun l => by
          rw [map_mul]; exact isRestricted_mul (hrl _ (hcr l)) (hrl _ ((hgM l).1 J)))]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_mul, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul ha1 (hrl _ (hcr l)) (hrl _ ((hgM l).1 J))]
      simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hJ, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    let δ : Fin t → ℝ := fun l => ‖y‖ / (2 * max (n l) 1)
    have hδ : ∀ l, 0 < δ l := fun l =>
      div_pos hyp (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right _ _)))
    have hnδ : ∀ l, n l * δ l ≤ 1 / 2 * ‖y‖ := fun l => by
      have hm : 0 < max (n l) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      simp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [le_max_left (n l) 1, hn0 l, hyp.le]
    let S : Fin t → Finset (Fin r →₀ ℕ) := fun l => ((hrl _ (hcr l)) (δ l) (hδ l)).toFinset
    let β : (Σ _ : Fin t, Fin r →₀ ℕ) → Fin (r + t) →₀ ℕ := fun x =>
      x.2.mapDomain (Fin.castAdd t) + Finsupp.single (Fin.natAdd r x.1) 1
    let cf : (Σ _ : Fin t, Fin r →₀ ℕ) → P := fun x => lam x.1 * coeff x.2 (lift (c x.1))
    let T : Finset (Σ _ : Fin t, Fin r →₀ ℕ) := Finset.univ.sigma S
    let q : MvPolynomial (Fin (r + t)) P := ∑ x ∈ T, MvPolynomial.monomial (β x) (cf x)
    have hcf : ∀ x ∈ T, cf x ∈ E ∧ ‖cf x‖ ≤ ‖y‖ := fun x _ => by
      refine ⟨E.mul_mem (hlamE _) (by rw [hcl]; exact (coeff x.2 (c x.1)).2), ?_⟩
      simp only [cf]
      rw [norm_mul, hlamn]
      have h1 : ‖coeff x.2 (lift (c x.1))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (c x.1) := by
        rw [hcl]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (hcr _)) _
      calc n x.1 * ‖coeff x.2 (lift (c x.1))‖ ≤ n x.1 * Desingularization.NonarchimedeanAnalysis.supNorm (c x.1) :=
            mul_le_mul_of_nonneg_left h1 (hn0 _)
        _ = Desingularization.NonarchimedeanAnalysis.supNorm (c x.1) * n x.1 := mul_comm _ _
        _ ≤ ‖y‖ := hcn' _
    have hqc : ∀ α, q.coeff α ∈ E ∧ ‖q.coeff α‖ ≤ ‖y‖ := fun α =>
      coeff_sum_monomial_mem_and_norm_le T β cf E hyp.le hcf α
    have heval : MvPolynomial.eval a q =
        ∑ l, lam l * (∑ I ∈ S l, coeff I (lift (c l)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I) * v l := by
      simp only [q, map_sum, MvPolynomial.eval_monomial]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      have := monomialEval_append a₀ v I l
      simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval] at this
      simp only [β, cf, a]; rw [this]; simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]; ring
    refine ⟨fun _ => q, fun _ α => hqc α, ?_, ?_⟩
    · rw [Fin.sum_univ_one, mul_one]
      exact CC.sub_mem hy (eval_mem CC q a (fun α => hEC' _ (hqc α).1) (fun ν => (ha ν).1))
    · have hdiff : y - ∑ J : Fin 1, MvPolynomial.eval a ((fun _ => q) J) * (fun _ => (1 : P)) J =
          ∑ l, lam l * (Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (c l)) - ∑ I ∈ S l, coeff I (lift (c l)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I) * v l := by
        rw [Fin.sum_univ_one, mul_one, heval]
        rw [congrArg (fun z => z - ∑ l, lam l * (∑ I ∈ S l, coeff I (lift (c l)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I) * v l) hyeq]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hdiff]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
      rw [norm_mul, norm_mul, hlamn]
      have h1 := norm_evalTsum_sub_finset_sum_le ha1 (hrl _ (hcr l)) (hδ l)
      calc n l * ‖Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (c l)) - ∑ I ∈ S l, coeff I (lift (c l)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I‖ * ‖v l‖
          ≤ n l * δ l * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (hn0 l)) (hv1 l) (norm_nonneg _)
              (mul_nonneg (hn0 l) (hδ l).le)
        _ ≤ 1 / 2 * ‖y‖ := by rw [mul_one]; exact hnδ l
  obtain hit := exists_isRestricted_sum_evalTsum_of_approx E hE a (fun ν => (ha ν).2) (fun _ => (1 : P)) (fun _ => by simp) (CC : Set P)
    (by norm_num) (by norm_num) hstep
  refine ⟨t, a, ha, hCC, hEC, fun y hy => ?_⟩
  obtain ⟨Z, hZr, hZc, hZe⟩ := hit y hy
  refine ⟨Z 0, hZr 0, hZc 0, ?_⟩
  rw [hZe]; simp

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
