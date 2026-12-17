import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PolydiscBoundsOfPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {Ω : Type u} [Field Ω] {σ : Type}

noncomputable def henselStep (G : Polynomial (MvPowerSeries σ Ω)) (θ c : Ω) (ε : MvPowerSeries σ Ω) :
    MvPowerSeries σ Ω :=
  (ε - MvPowerSeries.C (constantCoeff ε)) - MvPowerSeries.C c⁻¹ *
    G.eval (MvPowerSeries.C θ + (ε - MvPowerSeries.C (constantCoeff ε)))

theorem eval_C_add_eq_sum_taylor (G : Polynomial (MvPowerSeries σ Ω)) (θ : Ω) {m : ℕ} (hm : G.natDegree = m + 1)
    (e : MvPowerSeries σ Ω) : G.eval (MvPowerSeries.C θ + e) =
    (taylor (MvPowerSeries.C θ) G).coeff 0 + (taylor (MvPowerSeries.C θ) G).coeff 1 * e +
      ∑ i ∈ Finset.range m, (taylor (MvPowerSeries.C θ) G).coeff (i + 2) * e ^ (i + 2) := by
  have h1 : G.eval (MvPowerSeries.C θ + e) = (taylor (MvPowerSeries.C θ) G).eval e := by
    rw [taylor_eval, add_comm]
  rw [h1, eval_eq_sum_range, natDegree_taylor, hm, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  ring

theorem one_le_order_of_constantCoeff_eq_zero {F : MvPowerSeries σ Ω} (h : constantCoeff F = 0) : (1 : ℕ∞) ≤ F.order :=
  (one_le_order_iff_constCoeff_eq_zero).2 h

theorem le_order_sum {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ Ω) (n : ℕ∞)
    (h : ∀ i ∈ s, n ≤ (F i).order) : n ≤ (∑ i ∈ s, F i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (by simp)) (ih fun i hi => h i (by simp [hi]))) min_order_le_add

theorem le_order_mul {F G : MvPowerSeries σ Ω} {a b : ℕ∞} (hF : a ≤ F.order) (hG : b ≤ G.order) :
    a + b ≤ (F * G).order := le_trans (add_le_add hF hG) MvPowerSeries.le_order_mul

theorem succ_le_order_pow_sub_pow {x y : MvPowerSeries σ Ω} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (i : ℕ) {n : ℕ∞} (h : n ≤ (x - y).order) : n + 1 ≤ (x ^ (i + 2) - y ^ (i + 2)).order := by
  rw [← geom_sum₂_mul x y (i + 2), add_comm n 1]
  refine le_order_mul (one_le_order_of_constantCoeff_eq_zero ?_) h
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [map_mul, map_pow, map_pow, hx, hy]
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0; simp
  · simp [zero_pow hj0.ne']

theorem le_order_henselStep_sub (G : Polynomial (MvPowerSeries σ Ω)) (θ : Ω) {m : ℕ} (hm : G.natDegree = m + 1)
    (hc : constantCoeff ((taylor (MvPowerSeries.C θ) G).coeff 1) ≠ 0) :
    ∀ F F' (n : ℕ), (n : ℕ∞) ≤ (F - F').order →
      ((n + 1 : ℕ) : ℕ∞) ≤ (henselStep G θ (constantCoeff ((taylor (MvPowerSeries.C θ) G).coeff 1)) F -
        henselStep G θ (constantCoeff ((taylor (MvPowerSeries.C θ) G).coeff 1)) F').order := by
  intro F F' n hn
  set c := constantCoeff ((taylor (MvPowerSeries.C θ) G).coeff 1) with hcdef
  set t := fun i => (taylor (MvPowerSeries.C θ) G).coeff i
  set e := F - MvPowerSeries.C (constantCoeff F)
  set e' := F' - MvPowerSeries.C (constantCoeff F')
  have he : constantCoeff e = 0 := by simp [e]
  have he' : constantCoeff e' = 0 := by simp [e']
  have hee : (n : ℕ∞) ≤ (e - e').order := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have h1 : constantCoeff (F - F') = 0 := by
        have := coeff_of_lt_order (f := F - F') (d := 0) (lt_of_lt_of_le (by simp; exact_mod_cast h0) hn)
        simpa using this
      have : e - e' = F - F' := by
        simp only [e, e']
        rw [map_sub, sub_eq_zero] at h1
        rw [h1]; ring
      rwa [this]
  have key : henselStep G θ c F - henselStep G θ c F' =
      (1 - MvPowerSeries.C c⁻¹ * t 1) * (e - e') - MvPowerSeries.C c⁻¹ *
        ∑ i ∈ Finset.range m, t (i + 2) * (e ^ (i + 2) - e' ^ (i + 2)) := by
    simp only [henselStep]
    rw [eval_C_add_eq_sum_taylor G θ hm e, eval_C_add_eq_sum_taylor G θ hm e']
    simp only [t, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [key, sub_eq_add_neg]
  refine le_trans (le_min ?_ ?_) min_order_le_add
  · have h1 : (1 : ℕ∞) ≤ (1 - MvPowerSeries.C c⁻¹ * t 1).order := by
      refine one_le_order_of_constantCoeff_eq_zero ?_
      simp only [map_sub, map_one, map_mul, constantCoeff_C]
      rw [← hcdef, inv_mul_cancel₀ hc, sub_self]
    have := le_order_mul h1 hee
    push_cast; rwa [add_comm]
  · rw [order_neg]
    have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ (∑ i ∈ Finset.range m, t (i + 2) * (e ^ (i + 2) - e' ^ (i + 2))).order := by
      refine le_order_sum _ _ _ fun i _ => ?_
      have := le_order_mul (zero_le : (0 : ℕ∞) ≤ (t (i + 2)).order) (succ_le_order_pow_sub_pow he he' i hee)
      push_cast; simpa using this
    have := le_order_mul (zero_le : (0 : ℕ∞) ≤ (MvPowerSeries.C c⁻¹ : MvPowerSeries σ Ω).order) h2
    simpa using this

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [Field Ω] [Algebra k Ω] {σ : Type}

theorem constantCoeff_henselStep (G : Polynomial (MvPowerSeries σ Ω)) (θ : Ω) {m : ℕ} (hm : G.natDegree = m + 1)
    (h0 : constantCoeff ((taylor (MvPowerSeries.C θ) G).coeff 0) = 0) (c : Ω) (ε : MvPowerSeries σ Ω) :
    constantCoeff (henselStep G θ c ε) = 0 := by
  simp only [henselStep]
  rw [eval_C_add_eq_sum_taylor G θ hm]
  rw [taylor_coeff_zero] at h0
  simp [h0, map_sum]

theorem exists_eval_C_add_eq_zero_isBoundedOnPolydisc (hWeightedBoundProperties : WeightedBoundProperties vk) (w : SeminormPoint vk Ω) (hR : w.R = ⊤) (G : Polynomial (MvPowerSeries σ Ω)) (θ : Ω)
    {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (h0 : constantCoeff ((taylor (MvPowerSeries.C θ) G).coeff 0) = 0)
    (hc : constantCoeff ((taylor (MvPowerSeries.C θ) G).coeff 1) ≠ 0)
    (hB : ∀ i, IsBoundedOnPolydisc w (fun _ => r) ((taylor (MvPowerSeries.C θ) G).coeff i) M) :
    ∃ (ε : MvPowerSeries σ Ω) (ρ δ : ℝ), 0 < ρ ∧ 0 < δ ∧ constantCoeff ε = 0 ∧
      G.eval (MvPowerSeries.C θ + ε) = 0 ∧ IsBoundedOnPolydisc w (fun _ => ρ) ε δ := by
  set t := fun i => (taylor (MvPowerSeries.C θ) G).coeff i with ht
  obtain ⟨m, hm⟩ : ∃ m, G.natDegree = m + 1 := by
    refine Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero fun h => hc ?_)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor, h]; exact Nat.zero_lt_one), map_zero]
  set c := constantCoeff (t 1) with hcdef
  have ha : 0 < w.v c := PointValuation.toFun_pos w hR hc
  have haM : w.v c ≤ M := (hWeightedBoundProperties.nonneg (hB 1)).1
  set δ := w.v c / M with hδ
  have hδ0 : 0 < δ := div_pos ha hM
  have hδ1 : δ ≤ 1 := (div_le_one hM).2 haM
  set ρ := δ ^ 2 * r with hρdef
  have hρ0 : 0 < ρ := mul_pos (pow_pos hδ0 2) hr
  have hρr : ρ ≤ r := by
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    calc ρ = δ ^ 2 * r := rfl
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right this hr.le
      _ = r := one_mul r
  have hρ' : ∀ _i : σ, (0 : ℝ) ≤ ρ := fun _ => hρ0.le
  have hr' : ∀ _i : σ, (0 : ℝ) ≤ r := fun _ => hr.le
  have hlM : δ ^ 2 * M = w.v c * δ := by rw [hδ]; field_simp
  have hCc : (MvPowerSeries.C c⁻¹ : MvPowerSeries σ Ω) * MvPowerSeries.C c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  set T := henselStep G θ c
  have inv : ∀ ε, IsBoundedOnPolydisc w (fun _ => ρ) ε δ → IsBoundedOnPolydisc w (fun _ => ρ) (T ε) δ := by
    intro ε hε
    set e := ε - MvPowerSeries.C (constantCoeff ε) with hedef
    have hC : IsBoundedOnPolydisc w (fun _ => ρ) (MvPowerSeries.C (constantCoeff ε)) δ :=
      hWeightedBoundProperties.mono ((hWeightedBoundProperties.const hρ').1 _ (by simp [hR])) (fun i => ⟨hρ0.le, le_rfl⟩) (hWeightedBoundProperties.nonneg hε).1
    have he : IsBoundedOnPolydisc w (fun _ => ρ) e δ := (hWeightedBoundProperties.add hρ' hε hC).2
    have hT0 : IsBoundedOnPolydisc w (fun _ => ρ) (t 0) (w.v c * δ) := by
      have := isBoundedOnPolydisc_mul_radius_of_constantCoeff_eq_zero w hr' (hB 0) h0 (pow_nonneg hδ0.le 2) (pow_le_one₀ hδ0.le hδ1)
      rw [← hlM]; exact this
    have hT1 : IsBoundedOnPolydisc w (fun _ => ρ) ((t 1 - MvPowerSeries.C c) * e) (w.v c * δ) := by
      have h1 : IsBoundedOnPolydisc w (fun _ => r) (t 1 - MvPowerSeries.C c) M :=
        (hWeightedBoundProperties.add hr' (hB 1) (hWeightedBoundProperties.mono ((hWeightedBoundProperties.const hr').1 c (by simp [hR])) (fun i => ⟨hr.le, le_rfl⟩) haM)).2
      have h2 := isBoundedOnPolydisc_mul_radius_of_constantCoeff_eq_zero w hr' h1 (by simp [hcdef, t]) (pow_nonneg hδ0.le 2) (pow_le_one₀ hδ0.le hδ1)
      have h3 := hWeightedBoundProperties.mul hρ' h2 he
      refine hWeightedBoundProperties.mono h3 (fun i => ⟨hρ0.le, le_rfl⟩) ?_
      rw [hlM]; exact mul_le_of_le_one_right (mul_nonneg ha.le hδ0.le) hδ1
    have hT2 : IsBoundedOnPolydisc w (fun _ => ρ) (∑ i ∈ Finset.range m, t (i + 2) * e ^ (i + 2)) (w.v c * δ) := by
      refine isBoundedOnPolydisc_sum hWeightedBoundProperties w hρ' _ _ (mul_nonneg ha.le hδ0.le) fun i _ => ?_
      have h1 : IsBoundedOnPolydisc w (fun _ => ρ) (t (i + 2)) M := hWeightedBoundProperties.mono (hB (i + 2)) (fun _ => ⟨hρ0.le, hρr⟩) le_rfl
      have h2 := hWeightedBoundProperties.mul hρ' h1 (isBoundedOnPolydisc_pow hWeightedBoundProperties w hρ' he (i + 2))
      refine hWeightedBoundProperties.mono h2 (fun _ => ⟨hρ0.le, le_rfl⟩) ?_
      rw [← hlM, mul_comm (δ ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ hM.le
      exact pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
    have hS := (hWeightedBoundProperties.add hρ' (hWeightedBoundProperties.add hρ' hT0 hT1).1 hT2).1
    have hTe : T ε = -(MvPowerSeries.C c⁻¹ * (t 0 + (t 1 - MvPowerSeries.C c) * e +
        ∑ i ∈ Finset.range m, t (i + 2) * e ^ (i + 2))) := by
      simp only [T, henselStep]
      rw [eval_C_add_eq_sum_taylor G θ hm]
      simp only [t]
      linear_combination (-e) * hCc
    rw [hTe]
    refine isBoundedOnPolydisc_neg hWeightedBoundProperties w hρ' ?_
    have hinv : IsBoundedOnPolydisc w (fun _ : σ => ρ) (MvPowerSeries.C c⁻¹ : MvPowerSeries σ Ω) (w.v c)⁻¹ := by
      rw [← PointValuation.toFun_inv w hR hc]; exact (hWeightedBoundProperties.const hρ').1 _ (by simp [hR])
    have := hWeightedBoundProperties.mul hρ' hinv hS
    refine hWeightedBoundProperties.mono this (fun _ => ⟨hρ0.le, le_rfl⟩) (le_of_eq ?_)
    field_simp
  have hcontr := le_order_henselStep_sub G θ hm hc
  have hitr : ∀ N, IsBoundedOnPolydisc w (fun _ => ρ) (iterateFromZero T N) δ := by
    intro N
    induction N with
    | zero => exact isBoundedOnPolydisc_zero w hR hδ0.le
    | succ N ih => rw [iterateFromZero_succ]; exact inv _ ih
  have hfix := apply_limitOfIterates T hcontr
  have hcc : constantCoeff (limitOfIterates T) = 0 := by
    rw [← hfix]; exact constantCoeff_henselStep G θ hm h0 c _
  refine ⟨limitOfIterates T, ρ, δ, hρ0, hδ0, hcc, ?_, ?_⟩
  · have h := hfix
    simp only [T, henselStep, hcc, map_zero, sub_zero] at h
    have h2 : MvPowerSeries.C c⁻¹ * G.eval (MvPowerSeries.C θ + limitOfIterates T) = 0 := by
      have := congrArg (fun x => limitOfIterates T - x) h
      simpa using this
    calc G.eval (MvPowerSeries.C θ + limitOfIterates T)
        = (MvPowerSeries.C c⁻¹ * MvPowerSeries.C c) * G.eval (MvPowerSeries.C θ + limitOfIterates T) := by rw [hCc, one_mul]
      _ = MvPowerSeries.C c * (MvPowerSeries.C c⁻¹ * G.eval (MvPowerSeries.C θ + limitOfIterates T)) := by ring
      _ = 0 := by rw [h2, mul_zero]
  · exact isBoundedOnPolydisc_of_coeff w hR fun d => ⟨iterateFromZero T (d.degree + 1), hitr _, coeff_limitOfIterates T d⟩

end

section
variable {Ω : Type u} [Field Ω] {σ : Type}

theorem eq_of_eval_eq_zero_of_constantCoeff_eq (G : Polynomial (MvPowerSeries σ Ω)) {X₁ X₂ : MvPowerSeries σ Ω}
    (h1 : G.eval X₁ = 0) (h2 : G.eval X₂ = 0) (hc : constantCoeff X₁ = constantCoeff X₂)
    (hd : constantCoeff ((derivative G).eval X₂) ≠ 0) : X₁ = X₂ := by
  obtain ⟨q, hq⟩ := Polynomial.binomExpansion G X₂ (X₁ - X₂)
  rw [add_sub_cancel, h1, h2, zero_add] at hq
  have hfac : (X₁ - X₂) * ((derivative G).eval X₂ + q * (X₁ - X₂)) = 0 := by
    rw [hq]; ring
  rcases mul_eq_zero.1 hfac with h | h
  · exact sub_eq_zero.1 h
  · exfalso; apply hd
    have := congrArg MvPowerSeries.constantCoeff h
    simpa [hc] using this

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
