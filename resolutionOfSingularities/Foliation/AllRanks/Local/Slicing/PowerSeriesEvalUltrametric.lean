import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.AllRanks.Local.Slicing.PowerSeriesSubstitution
import Foliation.CodimOne.Local.SlicingStatements

universe u

open MvPowerSeries Foliation.CodimOne.Local Filter Topology

namespace Foliation.AllRanks.Local.Slicing

section EvalΩ

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
variable {W : Type*} [Fintype W] {κ : Type*} [Field κ]
variable (ce : κ →+* Ω) (y : W → Ω)

noncomputable abbrev mvPolynomialEval : MvPolynomial W κ →+* Ω := MvPolynomial.eval₂Hom ce y

variable {ce y}

theorem norm_mvPolynomialEval_le (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hy : ∀ w, ‖y w‖ ≤ r) (N : ℕ)
    {P : MvPolynomial W κ} (hP : P ∈ MvPolynomial.idealOfVars W κ ^ N) : ‖mvPolynomialEval ce y P‖ ≤ r ^ N := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff] at hP
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr0 N) (fun m hm => ?_)
  rw [norm_mul]
  have hdeg : (∑ i ∈ m.support, m i) = m.degree := by rw [← finsupp_sum_id_eq_degree]; rfl
  have h1 : ‖∏ i ∈ m.support, y i ^ m i‖ ≤ r ^ (m.degree) := by
    rw [norm_prod, ← hdeg, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
  calc ‖ce (MvPolynomial.coeff m P)‖ * ‖∏ i ∈ m.support, y i ^ m i‖ ≤ 1 * r ^ (m.degree) :=
        mul_le_mul (hce _) h1 (norm_nonneg _) zero_le_one
    _ ≤ r ^ N := by rw [_root_.one_mul]; exact pow_le_pow_of_le_one hr0 hr1 (hP m hm)

variable [CompleteSpace Ω]

noncomputable def powerSeriesEval (ce : κ →+* Ω) (y : W → Ω) (f : MvPowerSeries W κ) : Ω :=
  limUnder atTop (fun N => mvPolynomialEval ce y (truncTotal N f))

theorem tendsto_powerSeriesEval (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r)
    (f : MvPowerSeries W κ) : Tendsto (fun N => mvPolynomialEval ce y (truncTotal N f)) atTop (𝓝 (powerSeriesEval ce y f)) := by
  apply tendsto_nhds_limUnder
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r 1 hr1 (fun N => ?_))
  rw [dist_eq_norm', ← _root_.map_sub, _root_.one_mul]
  exact norm_mvPolynomialEval_le hce hr0 hr1.le hy N
    (truncTotal_sub_truncTotal_mem_pow_idealOfVars (l := N) (m := N + 1) (n := N) (Nat.le_succ N) le_rfl f)

theorem norm_powerSeriesEval_sub_le (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r)
    (f : MvPowerSeries W κ) (N : ℕ) : ‖powerSeriesEval ce y f - mvPolynomialEval ce y (truncTotal N f)‖ ≤ r ^ N := by
  have ht := (tendsto_powerSeriesEval hce hr0 hr1 hy f).sub_const (mvPolynomialEval ce y (truncTotal N f))
  refine le_of_tendsto ht.norm ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  rw [← _root_.map_sub]
  exact norm_mvPolynomialEval_le hce hr0 hr1.le hy N
    (truncTotal_sub_truncTotal_mem_pow_idealOfVars (l := N) (m := M) (n := N) hM le_rfl f)

noncomputable def powerSeriesEvalHom (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r) :
    MvPowerSeries W κ →+* Ω where
  toFun := powerSeriesEval ce y
  map_one' := by
    refine tendsto_nhds_unique (tendsto_powerSeriesEval hce hr0 hr1 hy 1) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [truncTotal_one (by omega), _root_.map_one]
  map_mul' f g := by
    refine tendsto_nhds_unique (tendsto_powerSeriesEval hce hr0 hr1 hy (f * g)) ?_
    have h := (tendsto_powerSeriesEval hce hr0 hr1 hy f).mul (tendsto_powerSeriesEval hce hr0 hr1 hy g)
    have hz : Tendsto (fun N => mvPolynomialEval ce y (truncTotal N (f * g)) -
        mvPolynomialEval ce y (truncTotal N f) * mvPolynomialEval ce y (truncTotal N g)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
      rw [← _root_.map_mul, ← _root_.map_sub]
      exact norm_mvPolynomialEval_le hce hr0 hr1.le hy N (truncTotal_mul_sub_mul_truncTotal_mem_pow_idealOfVars f g)
    have := h.add hz
    rw [add_zero] at this
    refine this.congr (fun N => ?_)
    ring
  map_zero' := by
    refine tendsto_nhds_unique (tendsto_powerSeriesEval hce hr0 hr1 hy 0) ?_
    refine tendsto_const_nhds.congr (fun N => ?_)
    rw [_root_.map_zero, _root_.map_zero]
  map_add' f g := by
    refine tendsto_nhds_unique (tendsto_powerSeriesEval hce hr0 hr1 hy (f + g)) ?_
    refine ((tendsto_powerSeriesEval hce hr0 hr1 hy f).add (tendsto_powerSeriesEval hce hr0 hr1 hy g)).congr (fun N => ?_)
    rw [_root_.map_add, _root_.map_add]

theorem powerSeriesEvalHom_apply (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r)
    (f : MvPowerSeries W κ) : powerSeriesEvalHom hce hr0 hr1 hy f = powerSeriesEval ce y f := rfl

theorem powerSeriesEval_coe (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r)
    (P : MvPolynomial W κ) : powerSeriesEval ce y (P : MvPowerSeries W κ) = mvPolynomialEval ce y P := by
  refine tendsto_nhds_unique (tendsto_powerSeriesEval hce hr0 hr1 hy _) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop P.totalDegree] with N hN
  rw [(truncTotal_coe_eq_self_iff P (by omega)).mpr hN]

theorem powerSeriesEval_C (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r) (c : κ) :
    powerSeriesEval ce y (C c) = ce c := by
  rw [← MvPolynomial.coe_C, powerSeriesEval_coe hce hr0 hr1 hy, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]

theorem powerSeriesEval_X (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r) (w : W) :
    powerSeriesEval ce y (X w) = y w := by
  rw [← MvPolynomial.coe_X, powerSeriesEval_coe hce hr0 hr1 hy, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

theorem norm_powerSeriesEval_le_of_mem (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r)
    (N : ℕ) {f : MvPowerSeries W κ} (hf : f ∈ varsIdeal W κ ^ N) : ‖powerSeriesEval ce y f‖ ≤ r ^ N := by
  have h1 := norm_powerSeriesEval_sub_le hce hr0 hr1 hy f N
  have h2 : truncTotal N f ∈ MvPolynomial.idealOfVars W κ ^ N := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_truncTotal _ hx]
    exact (mem_varsIdeal_pow_iff N f).mp hf x hx
  have h3 := norm_mvPolynomialEval_le hce hr0 hr1.le hy N h2
  calc ‖powerSeriesEval ce y f‖ = ‖(powerSeriesEval ce y f - mvPolynomialEval ce y (truncTotal N f)) + mvPolynomialEval ce y (truncTotal N f)‖ := by
        rw [sub_add_cancel]
    _ ≤ max ‖powerSeriesEval ce y f - mvPolynomialEval ce y (truncTotal N f)‖ ‖mvPolynomialEval ce y (truncTotal N f)‖ :=
        IsUltrametricDist.norm_add_le_max _ _
    _ ≤ r ^ N := max_le h1 h3

theorem powerSeriesEvalHom_continuous (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r) :
    IsAdicContinuousToAmbient (powerSeriesEvalHom hce hr0 hr1 hy) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr1
  exact ⟨N, fun f hf => lt_of_le_of_lt (norm_powerSeriesEval_le_of_mem hce hr0 hr1 hy N hf) hN⟩

theorem eq_powerSeriesEvalHom (hce : ∀ c, ‖ce c‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : ∀ w, ‖y w‖ ≤ r)
    (φ : MvPowerSeries W κ →+* Ω) (hφ : IsAdicContinuousToAmbient φ) (hC : ∀ c, φ (C c) = ce c) (hX : ∀ w, φ (X w) = y w) :
    φ = powerSeriesEvalHom hce hr0 hr1 hy := by
  have hpoly : ∀ P : MvPolynomial W κ, φ (P : MvPowerSeries W κ) = mvPolynomialEval ce y P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, hC, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    | add p q hp hq => rw [MvPolynomial.coe_add, _root_.map_add, hp, hq, _root_.map_add]
    | mul_X p v hp => rw [MvPolynomial.coe_mul, _root_.map_mul, hp, MvPolynomial.coe_X, hX, _root_.map_mul,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  ext f
  rw [powerSeriesEvalHom_apply]
  refine eq_of_forall_dist_le (fun ε hε => ?_)
  obtain ⟨N₁, hN₁⟩ := hφ ε hε
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one hε hr1
  set N := max N₁ N₂
  have hm : f - (truncTotal N f : MvPowerSeries W κ) ∈ varsIdeal W κ ^ N := by
    have := CodimOne.PowerSeries.sub_truncTotal_mem_pow N f
    rwa [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
  have h1 : ‖φ (f - (truncTotal N f : MvPowerSeries W κ))‖ < ε :=
    hN₁ _ (Ideal.pow_le_pow_right (le_max_left _ _) hm)
  have h2 : ‖powerSeriesEval ce y f - mvPolynomialEval ce y (truncTotal N f)‖ ≤ r ^ N := norm_powerSeriesEval_sub_le hce hr0 hr1 hy f N
  have h3 : r ^ N ≤ r ^ N₂ := pow_le_pow_of_le_one hr0 hr1.le (le_max_right _ _)
  rw [_root_.map_sub, hpoly] at h1
  rw [dist_eq_norm]
  calc ‖φ f - powerSeriesEval ce y f‖ = ‖(φ f - mvPolynomialEval ce y (truncTotal N f)) - (powerSeriesEval ce y f - mvPolynomialEval ce y (truncTotal N f))‖ := by
        ring_nf
    _ ≤ max ‖φ f - mvPolynomialEval ce y (truncTotal N f)‖ ‖powerSeriesEval ce y f - mvPolynomialEval ce y (truncTotal N f)‖ := by
        have := IsUltrametricDist.norm_add_le_max (φ f - mvPolynomialEval ce y (truncTotal N f))
          (-(powerSeriesEval ce y f - mvPolynomialEval ce y (truncTotal N f)))
        rwa [norm_neg, ← sub_eq_add_neg] at this
    _ ≤ ε := max_le h1.le (by linarith)

end EvalΩ

end Foliation.AllRanks.Local.Slicing
