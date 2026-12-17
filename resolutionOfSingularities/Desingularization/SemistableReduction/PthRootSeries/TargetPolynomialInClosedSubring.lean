import Desingularization.SemistableReduction.PthRootSeries.EvalFarFromRoots
import Desingularization.SemistableReduction.PthRootSeries.RationalTruncation
import Desingularization.SemistableReduction.PthRootSeries.ResidueClassDecomposition
open Filter Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {ι : P →+* Q}

lemma exists_lt_one_norm_sub_roots_le (Q₁ : P[X]) (c : P) (hin : ∀ z ∈ Q₁.roots, ‖z - c‖ < 1) :
    ∃ s0 : ℝ, 0 ≤ s0 ∧ s0 < 1 ∧ ∀ z ∈ Q₁.roots, ‖z - c‖ ≤ s0 := by
  by_cases h : Q₁.roots = 0
  · exact ⟨0, le_rfl, one_pos, fun z hz => by rw [h] at hz; simp at hz⟩
  · obtain ⟨y, hy, hmax⟩ := Multiset.exists_max_image (fun z => ‖z - c‖) h
    exact ⟨‖y - c‖, norm_nonneg _, hin y hy, hmax⟩

lemma exists_lt_one_pow_ge {s0 θ : ℝ} (hs0 : s0 < 1) (hθ : θ < 1) (k₁ k₂ : ℕ) :
    ∃ s' : ℝ, s0 < s' ∧ s' < 1 ∧ 0 < s' ∧ 1 / 2 ≤ s' ^ k₁ ∧ θ ≤ s' ^ k₂ := by
  set δ := min ((1 - s0) / 2) (min (1 / 2 / ((k₁ : ℝ) + 1)) ((1 - θ) / ((k₂ : ℝ) + 1))) with hδ
  have h1 : 0 < (1 - s0) / 2 := by linarith
  have h2 : 0 < 1 / 2 / ((k₁ : ℝ) + 1) := by positivity
  have h3 : 0 < (1 - θ) / ((k₂ : ℝ) + 1) := div_pos (by linarith) (by positivity)
  have hδ0 : 0 < δ := lt_min h1 (lt_min h2 h3)
  have hδa : δ ≤ (1 - s0) / 2 := min_le_left _ _
  have hδb : δ ≤ 1 / 2 / ((k₁ : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ (1 - θ) / ((k₂ : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ 1 / 2 :=
    hδb.trans (div_le_self (by norm_num) (by linarith [(k₁.cast_nonneg : (0:ℝ) ≤ k₁)]))
  have bern : ∀ n : ℕ, 1 - n * δ ≤ (1 - δ) ^ n := fun n => by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) n
    simpa [sub_eq_add_neg, mul_neg] using this
  refine ⟨1 - δ, by linarith, by linarith, by linarith, ?_, ?_⟩
  · refine le_trans ?_ (bern k₁)
    have : (k₁ : ℝ) * δ ≤ 1 / 2 := by
      calc (k₁ : ℝ) * δ ≤ (k₁ + 1) * δ := by nlinarith
        _ ≤ (k₁ + 1) * (1 / 2 / ((k₁ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδb (by positivity)
        _ = 1 / 2 := by field_simp
    linarith
  · refine le_trans ?_ (bern k₂)
    have : (k₂ : ℝ) * δ ≤ 1 - θ := by
      calc (k₂ : ℝ) * δ ≤ (k₂ + 1) * δ := by nlinarith
        _ ≤ (k₂ + 1) * ((1 - θ) / ((k₂ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδc (by positivity)
        _ = 1 - θ := by field_simp
    linarith

lemma norm_mul_max_le_norm_sub_of_mem_roots (hι : ∀ x, ‖ι x‖ = ‖x‖) {c π : P} (hc : ‖c‖ ≤ 1) {s0 : ℝ} (hs0 : s0 < ‖π‖)
    (hπ1 : ‖π‖ < 1) (Q₁ H₂ : P[X]) (hin : ∀ z ∈ Q₁.roots, ‖z - c‖ ≤ s0)
    (hout : ∀ z ∈ H₂.roots, 1 ≤ ‖z - c‖) (hne : Q₁ * H₂ ≠ 0) :
    ∀ z ∈ (Q₁ * H₂).roots, ‖π‖ * max 1 ‖z‖ ≤ ‖ι (c + π) - ι z‖ := by
  intro z hz
  rw [roots_mul hne, Multiset.mem_add] at hz
  rw [← map_sub, hι]
  rcases hz with hz | hz
  · have hzc := hin z hz
    have e : c + π - z = π - (z - c) := by ring
    have hn : ‖c + π - z‖ = ‖π‖ := by
      rw [e, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact (hzc.trans_lt hs0).ne'), norm_neg, max_eq_left (hzc.trans hs0.le)]
    have hz1 : ‖z‖ ≤ 1 := by
      have : z = (z - c) + c := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hzc.trans (hs0.le.trans hπ1.le)) hc)
    rw [hn, max_eq_left hz1, mul_one]
  · have hzc := hout z hz
    have e : c + π - z = (c - z) + π := by ring
    have hcz : ‖c - z‖ = ‖z - c‖ := norm_sub_rev _ _
    have hn : ‖c + π - z‖ = ‖c - z‖ := by
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hcz]; linarith),
        max_eq_left (by rw [hcz]; linarith)]
    rw [hn]
    have hm : max 1 ‖z‖ ≤ ‖c - z‖ := by
      rcases le_or_gt ‖z‖ 1 with h | h
      · rw [max_eq_left h, hcz]; exact hzc
      · rw [max_eq_right h.le, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact (hc.trans_lt h).ne), norm_neg, max_eq_right (hc.trans h.le)]
    exact (mul_le_of_le_one_left (by positivity) (by linarith [norm_nonneg π])).trans hm

noncomputable def targetPolynomial {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P) (q : ℕ)
    (m : Fin j) : P[X] :=
  C (MvPowerSeries.constantCoeff (β m)) + if m = i then C lam * X ^ q else 0

lemma targetPolynomial_eval₂ {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P) (q : ℕ)
    (m : Fin j) (t : Q) : (targetPolynomial β i lam q m).eval₂ ι t =
      ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * t ^ q else 0 := by
  unfold targetPolynomial; split_ifs <;> simp

lemma norm_targetPolynomial_eval₂_le (hι : ∀ x, ‖ι x‖ = ‖x‖) {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P)
    (i : Fin j) (lam : P) (q : ℕ) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B) {t : Q} (ht : ‖t‖ ≤ 1)
    (m : Fin j) : ‖(targetPolynomial β i lam q m).eval₂ ι t‖ ≤ B := by
  rw [targetPolynomial_eval₂]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [hι, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hB m 0
  · split_ifs
    · rw [norm_mul, hι, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans hlam
    · rw [norm_zero]; linarith

variable [CompleteSpace Q]

theorem exists_solution_mem_of_isClosed_subring (hι : ∀ x, ‖ι x‖ = ‖x‖) {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (S : Subring Q) (hS : IsClosed (S : Set Q)) (hPS : ∀ c, ι c ∈ S) {π₂ : P} (hπ₂0 : π₂ ≠ 0)
    (hπ₂1 : ‖π₂‖ < 1) {x y : Fin j → Q} (hxS : ∀ m, x m ∈ S) (hyS : ∀ m, y m ∈ S)
    (hx : ∀ m, ‖x m‖ ≤ ‖π₂‖) (hy : ∀ m, ‖y m‖ ≤ B) {η : ℝ} (hη0 : 0 ≤ η)
    (hval : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) - y m‖ ≤ η)
    (hL1 : B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * η ≤ 1)
    (hL2 : B * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖)) ^ 2 * η ≤ 1 / 2) :
    ∃ z : Fin j → Q, (∀ m, z m ∈ S) ∧ (∀ m, ‖z m‖ ≤ ‖π₂‖) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (MvPowerSeries.map ι (β m)) = y m) ∧
      ∀ m, ‖z m - x m‖ ≤ ‖π₂‖ * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * η) := by
  have hcc : MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => MvPowerSeries.map ι (β m)) =
      ι (MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) := by
    rw [jacobian_map, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hJn : ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => MvPowerSeries.map ι (β m))‖ =
      ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ := by rw [hcc, hι]
  have := exists_mem_subring_evalAt_eq_of_approx (fun m => MvPowerSeries.map ι (β m)) hB1
    (fun m I => by rw [norm_coeff_map hι]; exact hB m I) (constantCoeff_jacobian_map_ne_zero hι hJ) S hS
    (fun m I => by rw [MvPowerSeries.coeff_map]; exact hPS _) (by rw [hcc, ← map_inv₀]; exact hPS _)
    (hPS π₂) (by rw [← map_inv₀]; exact hPS _) ((map_ne_zero ι).2 hπ₂0) (by rwa [hι]) hxS hyS
    (fun m => by rw [hι]; exact hx m) hy hη0 hval (by rwa [hι, hJn]) (by rwa [hι, hJn])
  simpa only [hι, hJn] using this

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint
