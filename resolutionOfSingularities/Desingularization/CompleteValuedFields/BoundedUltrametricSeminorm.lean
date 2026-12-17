import Desingularization.CompleteValuedFields.TensorSeminorm
open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.Amalgamation

section
variable {T : Type*} [CommRing T]

structure IsBoundedUltrametricSeminorm (ν μ : T → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  zero : μ 0 = 0
  neg : ∀ x, μ (-x) = μ x
  add : ∀ x y, μ (x + y) ≤ max (μ x) (μ y)
  mul : ∀ x y, μ (x * y) ≤ μ x * μ y
  one : μ 1 = 1
  le : ∀ x, μ x ≤ ν x

theorem le_mul_of_forall_le_add_mul_add {z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ε > 0, z ≤ (a + ε) * (b + ε)) : z ≤ a * b := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min 1 (δ / (a + b + 1)) with hε
  have hεp : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε * (a + b + 1) ≤ δ := by
    have := min_le_right 1 (δ / (a + b + 1))
    rw [← hε] at this
    calc ε * (a + b + 1) ≤ δ / (a + b + 1) * (a + b + 1) := by gcongr
      _ = δ := div_mul_cancel₀ _ (by positivity)
  calc z ≤ (a + ε) * (b + ε) := h ε hεp
    _ = a * b + ε * (a + b + ε) := by ring
    _ ≤ a * b + δ := by nlinarith

noncomputable def IsBoundedUltrametricSeminorm.toRingSeminorm {ν μ : T → ℝ} (h : IsBoundedUltrametricSeminorm ν μ) : RingSeminorm T where
  toFun := μ
  map_zero' := h.zero
  add_le' x y := (h.add x y).trans (max_le_add_of_nonneg (h.nonneg x) (h.nonneg y))
  neg' := h.neg
  mul_le' := h.mul

theorem IsBoundedUltrametricSeminorm.toRingSeminorm_apply {ν μ : T → ℝ} (h : IsBoundedUltrametricSeminorm ν μ) (x : T) : h.toRingSeminorm x = μ x := rfl

theorem exists_minimal_isBoundedUltrametricSeminorm (ν : T → ℝ) (hν : IsBoundedUltrametricSeminorm ν ν) :
    ∃ μ, IsBoundedUltrametricSeminorm ν μ ∧ ∀ μ', IsBoundedUltrametricSeminorm ν μ' → μ' ≤ μ → μ ≤ μ' := by
  let s : Set (T → ℝ)ᵒᵈ := {μ | IsBoundedUltrametricSeminorm ν (OrderDual.ofDual μ)}
  have hchain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    let g : T → ℝ := fun x => sInf ((fun μ : (T → ℝ)ᵒᵈ => OrderDual.ofDual μ x) '' c)
    have hne : ∀ x, ((fun μ : (T → ℝ)ᵒᵈ => OrderDual.ofDual μ x) '' c).Nonempty :=
      fun x => ⟨_, y, hy, rfl⟩
    have hbdd : ∀ x, BddBelow ((fun μ : (T → ℝ)ᵒᵈ => OrderDual.ofDual μ x) '' c) :=
      fun x => ⟨0, by rintro _ ⟨μ, hμ, rfl⟩; exact (hcs hμ).nonneg x⟩
    have hgle : ∀ μ ∈ c, ∀ x, g x ≤ OrderDual.ofDual μ x :=
      fun μ hμ x => csInf_le (hbdd x) ⟨μ, hμ, rfl⟩
    have hgnn : ∀ x, 0 ≤ g x := fun x =>
      le_csInf (hne x) (by rintro _ ⟨μ, hμ, rfl⟩; exact (hcs hμ).nonneg x)
    have hlow : ∀ x, ∀ r, (∀ μ ∈ c, r ≤ OrderDual.ofDual μ x) → r ≤ g x :=
      fun x r h => le_csInf (hne x) (by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ)
    have hcommon : ∀ x z, ∀ ε > 0, ∃ μ ∈ c, OrderDual.ofDual μ x < g x + ε ∧
        OrderDual.ofDual μ z < g z + ε := by
      intro x z ε hε
      obtain ⟨_, ⟨μ₁, h₁, rfl⟩, hlt₁⟩ :=
        exists_lt_of_csInf_lt (hne x) (lt_add_of_pos_right (g x) hε)
      obtain ⟨_, ⟨μ₂, h₂, rfl⟩, hlt₂⟩ :=
        exists_lt_of_csInf_lt (hne z) (lt_add_of_pos_right (g z) hε)
      rcases hc.total h₁ h₂ with h12 | h12
      · exact ⟨μ₂, h₂, lt_of_le_of_lt (h12 x) hlt₁, hlt₂⟩
      · exact ⟨μ₁, h₁, hlt₁, lt_of_le_of_lt (h12 z) hlt₂⟩
    have hy' := hcs hy
    have hgood : IsBoundedUltrametricSeminorm ν g := by
      refine ⟨hgnn, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact le_antisymm ((hgle y hy 0).trans hy'.zero.le) (hgnn 0)
      · intro x
        refine le_antisymm (hlow x (g (-x)) fun μ hμ => ?_) (hlow (-x) (g x) fun μ hμ => ?_)
        · exact (hgle μ hμ (-x)).trans ((hcs hμ).neg x).le
        · rw [(hcs hμ).neg x]; exact hgle μ hμ x
      · intro x z
        refine le_of_forall_pos_lt_add fun ε hε => ?_
        obtain ⟨μ, hμ, h1, h2⟩ := hcommon x z ε hε
        calc g (x + z) ≤ OrderDual.ofDual μ (x + z) := hgle μ hμ _
          _ ≤ max (OrderDual.ofDual μ x) (OrderDual.ofDual μ z) := (hcs hμ).add x z
          _ < max (g x) (g z) + ε := by rw [← max_add_add_right]; exact max_lt_max h1 h2
      · intro x z
        refine le_mul_of_forall_le_add_mul_add (hgnn x) (hgnn z) fun ε hε => ?_
        obtain ⟨μ, hμ, h1, h2⟩ := hcommon x z ε hε
        calc g (x * z) ≤ OrderDual.ofDual μ (x * z) := hgle μ hμ _
          _ ≤ OrderDual.ofDual μ x * OrderDual.ofDual μ z := (hcs hμ).mul x z
          _ ≤ (g x + ε) * (g z + ε) :=
            mul_le_mul h1.le h2.le ((hcs hμ).nonneg z) (by linarith [hgnn x])
      · exact le_antisymm ((hgle y hy 1).trans hy'.one.le) (hlow _ _ fun μ hμ => (hcs hμ).one.ge)
      · intro x; exact (hgle y hy x).trans (hy'.le x)
    exact ⟨OrderDual.toDual g, hgood, fun μ hμ x => hgle μ hμ x⟩
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ s hchain (OrderDual.toDual ν) hν
  refine ⟨OrderDual.ofDual m, hm.1, fun μ' hμ' hle => ?_⟩
  exact hm.2 (y := OrderDual.toDual μ') hμ' hle

end

theorem exists_multiplicative_isBoundedUltrametricSeminorm {T : Type*} [CommRing T] (ν : T → ℝ) (hν : IsBoundedUltrametricSeminorm ν ν) :
    ∃ μ, IsBoundedUltrametricSeminorm ν μ ∧ ∀ x y, μ (x * y) = μ x * μ y := by
  obtain ⟨μ, hμ, hmin⟩ := exists_minimal_isBoundedUltrametricSeminorm ν hν
  set f := hμ.toRingSeminorm with hfdef
  have hfμ : ∀ x, f x = μ x := fun x => rfl
  have hf1 : f 1 ≤ 1 := hμ.one.le
  have hna : IsNonarchimedean f := fun x y => hμ.add x y
  have hs : IsBoundedUltrametricSeminorm ν (smoothingFun f) := by
    refine ⟨fun x => apply_nonneg (smoothingSeminorm f hf1 hna) x,
      map_zero (smoothingSeminorm f hf1 hna),
      fun x => map_neg_eq_map (smoothingSeminorm f hf1 hna) x,
      isNonarchimedean_smoothingFun f hf1 hna,
      fun x y => map_mul_le_mul (smoothingSeminorm f hf1 hna) x y,
      ?_, fun x => (smoothingFun_le_self f x).trans (hμ.le x)⟩
    rw [smoothingFun_apply_of_map_mul_eq_mul f hf1 (x := 1) (fun y => by
      rw [one_mul, hfμ, hfμ, hμ.one, one_mul])]
    exact hμ.one
  have hseq : smoothingFun f = μ :=
    funext fun x => le_antisymm (smoothingFun_le_self f x)
      (hmin _ hs (fun x => smoothingFun_le_self f x) x)
  have hpm : IsPowMul f := by
    have := isPowMul_smoothingFun f hf1
    rw [hseq] at this
    exact this
  refine ⟨μ, hμ, fun a x => ?_⟩
  by_cases ha : μ a = 0
  · have h1 := hμ.mul a x
    rw [ha, zero_mul] at h1 ⊢
    exact le_antisymm h1 (hμ.nonneg _)
  have hc : f a ≠ 0 := ha
  have hg : IsBoundedUltrametricSeminorm ν (seminormFromConst a f) := by
    refine ⟨fun x => apply_nonneg (seminormFromConst a f) x,
      map_zero (seminormFromConst a f),
      fun x => map_neg_eq_map (seminormFromConst a f) x,
      seminormFromConst_isNonarchimedean hc hna,
      fun x y => map_mul_le_mul (seminormFromConst a f) x y,
      seminormFromConst_one hc hpm,
      fun x => (seminormFromConst_le_seminorm a f x).trans (hμ.le x)⟩
  have hgeq : ⇑(seminormFromConst a f) = μ :=
    funext fun x => le_antisymm (seminormFromConst_le_seminorm a f x)
      (hmin _ hg (fun x => seminormFromConst_le_seminorm a f x) x)
  have := seminormFromConst_const_mul hc hpm x
  rw [hgeq] at this
  exact this

end Desingularization.NonarchimedeanAnalysis.Amalgamation
