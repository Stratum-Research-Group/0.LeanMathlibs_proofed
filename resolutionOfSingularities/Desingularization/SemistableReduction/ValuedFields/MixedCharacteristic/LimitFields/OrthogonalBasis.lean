import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.Orthogonality
open scoped NNReal
open Submodule

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

variable {F : Type*} [Field F] {v : Valuation F ℝ≥0} {K : Subfield F}

section
variable (hc : PositiveCharacteristic.IsCompleteValuation v) (hcl : ∀ x, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ K, v (x - y) < ε) → x ∈ K)
  (hdv : ∀ a b : ℝ≥0, 0 < a → a < b → ∃ c ∈ K, a < v c ∧ v c < b)
include hc hcl hdv

theorem IsOrthogonal.exists_extend {θ l : ℝ≥0} {r : ℕ} {z : Fin r → F} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hl0 : 0 < l) (hl1 : l < 1)
    (hz : IsOrthogonal v K θ z) (hz1 : ∀ i, v (z i) ≤ 1) {x : F} (hx : x ∉ span K (Set.range z)) :
    ∃ (c₀ : K) (s₀ : F), s₀ ∈ span K (Set.range z) ∧ v (c₀ • (x - s₀)) ≤ 1 ∧
      IsOrthogonal v K (θ * l ^ 2) (Fin.snoc z (c₀ • (x - s₀)) : Fin (r + 1) → F) := by
  obtain ⟨δ, hδ, hδx⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ span K (Set.range z), δ ≤ v (x - s) := by
    by_contra hno
    refine hx (hz.isClosed hθ hz1 hc hcl fun ε hε => ?_)
    by_contra hno2
    exact hno ⟨ε, hε, fun s hs => not_lt.1 fun h => hno2 ⟨s, hs, h⟩⟩
  set S : Set ℝ≥0 := {t | ∃ s ∈ span K (Set.range z), v (x - s) = t} with hS
  have hSne : S.Nonempty := ⟨_, 0, zero_mem _, rfl⟩
  set d := sInf S with hd
  have hδd : δ ≤ d := le_csInf hSne (by rintro _ ⟨s, hs, rfl⟩; exact hδx s hs)
  have hd0 : 0 < d := lt_of_lt_of_le hδ hδd
  have hdle : ∀ s ∈ span K (Set.range z), d ≤ v (x - s) := fun s hs => csInf_le' ⟨s, hs, rfl⟩
  have hdl : d < d / l := by
    rw [lt_div_iff₀ hl0]
    calc d * l < d * 1 := by gcongr
      _ = d := mul_one d
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne hdl
  set y := x - s₀ with hy
  have hy0 : 0 < v y := lt_of_lt_of_le hd0 (hdle s₀ hs₀)
  have hly : l * v y < d := by rw [mul_comm]; exact (lt_div_iff₀ hl0).1 hlt
  have hys : ∀ s ∈ span K (Set.range z), l * v y ≤ v (y - s) := by
    intro s hs
    have : y - s = x - (s₀ + s) := by rw [hy]; ring
    rw [this]
    exact hly.le.trans (hdle _ (add_mem hs₀ hs))
  obtain ⟨c₀, hc₀K, hc1, hc2⟩ := hdv (l / v y) (1 / v y) (div_pos hl0 hy0) (by gcongr)
  have hc₀0 : c₀ ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact absurd hc1 (by simp)
  rw [div_lt_iff₀ hy0] at hc1
  rw [lt_div_iff₀ hy0] at hc2
  have hz'v : v ((⟨c₀, hc₀K⟩ : K) • y) = v c₀ * v y := by rw [Subfield.smul_def, smul_eq_mul, map_mul]
  have star : ∀ s ∈ span K (Set.range z), l ^ 2 ≤ v ((⟨c₀, hc₀K⟩ : K) • y - s) := by
    intro s hs
    have h1 : (⟨c₀, hc₀K⟩ : K) • y - s = c₀ * (y - (⟨c₀, hc₀K⟩ : K)⁻¹ • s) := by
      simp only [Subfield.smul_def, smul_eq_mul, Subfield.coe_inv]
      field_simp
    rw [h1, map_mul]
    calc l ^ 2 = l * l := sq l
      _ ≤ l * (v c₀ * v y) := by gcongr
      _ = v c₀ * (l * v y) := by ring
      _ ≤ v c₀ * v (y - (⟨c₀, hc₀K⟩ : K)⁻¹ • s) := by
          gcongr; exact hys _ (smul_mem _ _ hs)
  refine ⟨⟨c₀, hc₀K⟩, s₀, hs₀, by rw [hz'v]; exact hc2.le, fun c i => ?_⟩
  set z' := (⟨c₀, hc₀K⟩ : K) • y with hz'
  have hz'1 : v z' ≤ 1 := by rw [hz'v]; exact hc2.le
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set S₁ := ∑ j : Fin r, c j.castSucc • z j with hS₁
  have hS₁m : S₁ ∈ span K (Set.range z) :=
    sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)
  set c' := c (Fin.last r) with hc'
  have hl2 : l ^ 2 ≤ 1 := pow_le_one₀ zero_le hl1.le
  have hA : l ^ 2 * v (c' : F) ≤ v (S₁ + c' • z') := by
    rcases eq_or_ne c' 0 with h0 | h0
    · rw [h0]; simp
    · have h0' : (c' : F) ≠ 0 := by exact_mod_cast h0
      have h1 : S₁ + c' • z' = (c' : F) * (z' - (-c'⁻¹) • S₁) := by
        simp only [Subfield.smul_def, smul_eq_mul, Subfield.coe_neg, Subfield.coe_inv]
        field_simp
        ring
      rw [h1, map_mul, mul_comm]
      gcongr
      exact star _ (smul_mem _ _ hS₁m)
  have hB : l ^ 2 * v S₁ ≤ v (S₁ + c' • z') := by
    have h1 : S₁ = (S₁ + c' • z') - c' • z' := by ring
    have h2 : v S₁ ≤ max (v (S₁ + c' • z')) (v (c' : F)) := by
      conv_lhs => rw [h1]
      refine (v.map_sub _ _).trans (max_le_max le_rfl ?_)
      rw [Subfield.smul_def, smul_eq_mul, map_mul]
      exact mul_le_of_le_one_right zero_le hz'1
    rcases le_max_iff.1 h2 with h3 | h3
    · exact (mul_le_mul' hl2 h3).trans (by rw [one_mul])
    · exact (mul_le_mul' le_rfl h3).trans hA
  refine Fin.lastCases ?_ (fun j => ?_) i
  · calc θ * l ^ 2 * v (c' : F) ≤ 1 * l ^ 2 * v (c' : F) := by gcongr
      _ = l ^ 2 * v (c' : F) := by rw [one_mul]
      _ ≤ _ := hA
  · calc θ * l ^ 2 * v (c j.castSucc : F) = l ^ 2 * (θ * v (c j.castSucc : F)) := by ring
      _ ≤ l ^ 2 * v S₁ := by gcongr; exact hz (fun j => c j.castSucc) j
      _ ≤ _ := hB

theorem exists_orthogonalBasis {l : ℝ≥0} (hl0 : 0 < l) (hl1 : l < 1) : ∀ (r : ℕ) (x : Fin r → F), LinearIndependent K x →
    ∃ z : Fin r → F, (∀ i, v (z i) ≤ 1) ∧ (∀ i, z i ∈ span K (Set.range x)) ∧ IsOrthogonal v K (l ^ (2 * r)) z := by
  intro r
  induction r with
  | zero => exact fun x _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ r ih =>
    intro x hx
    rw [← Fin.snoc_init_self x, linearIndependent_finSnoc] at hx
    obtain ⟨z, hz1, hzs, hzo⟩ := ih _ hx.1
    have hle : span K (Set.range z) ≤ span K (Set.range (Fin.init x)) :=
      span_le.2 (by rintro _ ⟨i, rfl⟩; exact hzs i)
    have hle2 : span K (Set.range (Fin.init x)) ≤ span K (Set.range x) :=
      span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    obtain ⟨c₀, s₀, hs₀, h1, h2⟩ := hzo.exists_extend hc hcl hdv (pow_pos hl0 _) (pow_le_one₀ zero_le hl1.le) hl0 hl1 hz1
      (fun h => hx.2 (hle h))
    refine ⟨Fin.snoc z (c₀ • (x (Fin.last r) - s₀)), fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; exact h1
      · rw [Fin.snoc_castSucc]; exact hz1 j
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact smul_mem _ _ (sub_mem (subset_span ⟨_, rfl⟩) (hle2 (hle hs₀)))
      · rw [Fin.snoc_castSucc]; exact hle2 (hzs j)
    · have : l ^ (2 * (r + 1)) = l ^ (2 * r) * l ^ 2 := by rw [← pow_add]; ring_nf
      rw [this]; exact h2

theorem algDependent_of_approx {Lb : Subfield F} (hKL : K ≤ Lb) {m : ℕ} {ρ : ℝ≥0} (hρ : ρ < 1)
    (happ : ∀ z : Fin (m + 1) → F, (∀ i, z i ∈ Lb) → (∀ i, v (z i) ≤ 1) →
      ∃ (u : Fin (m + 1) → K) (i₀ : Fin (m + 1)), u i₀ = 1 ∧ v (∑ j, u j • z j) ≤ ρ)
    (x : Fin (m + 1) → F) (hx : ∀ i, x i ∈ Lb) : ¬ LinearIndependent K x := by
  intro hli
  have hN : (2 * (m + 1)) ≠ 0 := by omega
  set μ : ℝ≥0 := (1 + ρ) / 2 with hμ
  have hμ1 : μ < 1 := by
    rw [hμ, div_lt_one (by norm_num)]
    calc 1 + ρ < 1 + 1 := by gcongr
      _ = 2 := by norm_num
  have hμρ : ρ < μ := by
    rw [hμ, lt_div_iff₀ (by norm_num)]
    calc ρ * 2 = ρ + ρ := by ring
      _ < 1 + ρ := by gcongr
  have hμ0 : 0 < μ := lt_of_le_of_lt zero_le hμρ
  set l : ℝ≥0 := μ ^ (((2 * (m + 1) : ℕ) : ℝ)⁻¹) with hl
  have hlp : l ^ (2 * (m + 1)) = μ := NNReal.rpow_inv_natCast_pow _ hN
  have hl1 : l < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ h (n := 2 * (m + 1))
    rw [hlp] at this
    exact absurd hμ1 (not_lt.2 this)
  have hl0 : 0 < l := by
    rw [pos_iff_ne_zero]
    intro h
    rw [h, zero_pow hN] at hlp
    exact hμ0.ne hlp
  obtain ⟨z, hz1, hzs, hzo⟩ := exists_orthogonalBasis hc hcl hdv hl0 hl1 (m + 1) x hli
  have hzL : ∀ i, z i ∈ Lb := by
    intro i
    obtain ⟨c, hc'⟩ := (mem_span_range_iff_exists_fun K).1 (hzs i)
    rw [← hc']
    exact sum_mem fun j _ => by
      rw [Subfield.smul_def, smul_eq_mul]; exact mul_mem (hKL (c j).2) (hx j)
  obtain ⟨u, i₀, hu, hle⟩ := happ z hzL hz1
  have := hzo u i₀
  rw [hu, hlp] at this
  simp only [Subfield.coe_one, map_one, mul_one] at this
  exact absurd (this.trans hle) (not_le.2 hμρ)

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
