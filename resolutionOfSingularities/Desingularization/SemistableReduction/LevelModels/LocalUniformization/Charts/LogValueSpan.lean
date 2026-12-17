import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

noncomputable def logValue (w : Valuation Ω ℝ≥0) (z : Ω) : ℝ := Real.log (w z : ℝ)

theorem coe_valuation_ne_zero {x : Ω} (hx : x ≠ 0) : ((w x : ℝ≥0) : ℝ) ≠ 0 := by
  rw [NNReal.coe_ne_zero]; exact (Valuation.ne_zero_iff w).2 hx

theorem logValue_mul {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) : logValue w (x * y) = logValue w x + logValue w y := by
  unfold logValue; rw [map_mul, NNReal.coe_mul, Real.log_mul (coe_valuation_ne_zero hx) (coe_valuation_ne_zero hy)]

theorem logValue_zpow (x : Ω) (n : ℤ) : logValue w (x ^ n) = n * logValue w x := by
  unfold logValue; rw [map_zpow₀, NNReal.coe_zpow, Real.log_zpow]

theorem logValue_inv (x : Ω) : logValue w x⁻¹ = - logValue w x := by
  unfold logValue; rw [map_inv₀, NNReal.coe_inv, Real.log_inv]

theorem logValue_eq_logValue_iff {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) : logValue w x = logValue w y ↔ w x = w y := by
  unfold logValue
  have px : 0 < ((w x : ℝ≥0) : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (coe_valuation_ne_zero hx).symm
  have py : 0 < ((w y : ℝ≥0) : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (coe_valuation_ne_zero hy).symm
  refine ⟨fun h => NNReal.coe_injective (Real.log_injOn_pos px py h), ?_⟩
  intro h
  rw [h]

theorem logValue_prod_zpow {m : ℕ} {x : Fin m → Ω} (h0 : ∀ i, x i ≠ 0) (a : Fin m → ℤ) :
    logValue w (∏ i, x i ^ a i) = ∑ i, (a i : ℝ) * logValue w (x i) := by
  unfold logValue
  rw [map_prod, NNReal.coe_prod, Real.log_prod (fun i _ => by
    rw [map_zpow₀, NNReal.coe_zpow]; exact zpow_ne_zero _ (coe_valuation_ne_zero (h0 i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zpow₀, NNReal.coe_zpow, Real.log_zpow]

variable (k) in
noncomputable def logValueSpan (w : Valuation Ω ℝ≥0) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range fun c : {c : k // c ≠ 0} => logValue w (algebraMap k Ω c))

theorem exists_mul_eq_logValue_algebraMap_of_mem_logValueSpan {y : ℝ} (hy : y ∈ logValueSpan k w) :
    ∃ N : ℕ, 0 < N ∧ ∃ γ : k, γ ≠ 0 ∧ (N : ℝ) * y = logValue w (algebraMap k Ω γ) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨1, one_pos, c.1, c.2, by simp⟩
  | zero => exact ⟨1, one_pos, 1, one_ne_zero, by simp [logValue]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN, a, ha, e⟩ := hx
    obtain ⟨M, hM, b, hb, f⟩ := hy
    have ha' : algebraMap k Ω a ≠ 0 := (_root_.map_ne_zero _).2 ha
    have hb' : algebraMap k Ω b ≠ 0 := (_root_.map_ne_zero _).2 hb
    refine ⟨N * M, Nat.mul_pos hN hM, a ^ M * b ^ N, mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb), ?_⟩
    rw [map_mul, map_pow, map_pow, logValue_mul (pow_ne_zero _ ha') (pow_ne_zero _ hb'),
      ← zpow_natCast, ← zpow_natCast (algebraMap k Ω b), logValue_zpow, logValue_zpow, ← e, ← f]
    push_cast; ring
  | smul q x _ hx =>
    obtain ⟨N, hN, a, ha, e⟩ := hx
    refine ⟨N * q.den, Nat.mul_pos hN q.den_pos, a ^ q.num, zpow_ne_zero _ ha, ?_⟩
    rw [map_zpow₀, logValue_zpow, ← e, Rat.smul_def]
    have hd : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    rw [hq]; push_cast; field_simp

theorem prod_zpow_eq_valuation_algebraMap_iff {m : ℕ} {x : Fin m → Ω} (h0 : ∀ i, x i ≠ 0) (a : Fin m → ℤ) {γ : k} (hγ : γ ≠ 0) :
    ∏ i, w (x i) ^ a i = w (algebraMap k Ω γ) ↔ ∑ i, (a i : ℝ) * logValue w (x i) = logValue w (algebraMap k Ω γ) := by
  have hne : ∏ i, x i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h0 i)
  have e1 : ∏ i, w (x i) ^ a i = w (∏ i, x i ^ a i) := by simp [map_prod, map_zpow₀]
  rw [e1, ← logValue_prod_zpow h0, logValue_eq_logValue_iff hne ((_root_.map_ne_zero _).2 hγ)]

theorem valuesMulIndependent_iff_linearIndependent_mkQ {m : ℕ} (x : Fin m → Ω) :
    ValuesMulIndependent k w x ↔ (∀ i, x i ≠ 0) ∧ LinearIndependent ℚ (fun i => (logValueSpan k w).mkQ (logValue w (x i))) := by
  rw [Fintype.linearIndependent_iff]
  have hsum : ∀ q : Fin m → ℚ, ∑ i, q i • (logValueSpan k w).mkQ (logValue w (x i)) = (logValueSpan k w).mkQ (∑ i, q i • logValue w (x i)) := by
    intro q; simp [map_sum, map_smul]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun q hq => ?_⟩
    rw [hsum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    set D : ℕ := ∏ j, (q j).den with hDdef
    have hD0 : (D : ℚ) ≠ 0 := by
      rw [hDdef]; push_cast; exact Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (q j).den_ne_zero
    have hD : ∀ j, ∃ z : ℤ, (D : ℚ) * q j = z := fun j => by
      obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ j)
      refine ⟨e * (q j).num, ?_⟩
      rw [hDdef, he]; push_cast; rw [← Rat.mul_den_eq_num]; ring
    choose a ha using hD
    have hmem : ∑ i, (a i : ℝ) * logValue w (x i) ∈ logValueSpan k w := by
      have := (logValueSpan k w).smul_mem (D : ℚ) hq
      rw [Finset.smul_sum] at this
      convert this using 2 with i
      rw [smul_smul, ha, Rat.smul_def]; push_cast; rfl
    obtain ⟨N, hN, γ, hγ, e⟩ := exists_mul_eq_logValue_algebraMap_of_mem_logValueSpan hmem
    have hz := h (fun i => N * a i) γ hγ (by
      rw [Valuation.comap_apply, prod_zpow_eq_valuation_algebraMap_iff h0 _ hγ, ← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring)
    intro j
    have h1 : (N : ℤ) * a j = 0 := congrFun hz j
    have h2 : a j = 0 := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hN.ne')
    have h3 := ha j
    rw [h2, Int.cast_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hD0
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun a γ hγ hp => funext fun i => ?_⟩
    rw [Valuation.comap_apply, prod_zpow_eq_valuation_algebraMap_iff h0 _ hγ] at hp
    have hm : ∑ i, ((a i : ℚ)) • (logValueSpan k w).mkQ (logValue w (x i)) = 0 := by
      rw [hsum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have : ∑ i, (a i : ℚ) • logValue w (x i) = logValue w (algebraMap k Ω γ) := by
        rw [← hp]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Rat.smul_def]; push_cast; rfl
      rw [this]; exact Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩
    exact_mod_cast h _ hm i

theorem le_of_valuesMulIndependent_of_logValue_mem_span {r m : ℕ} (x0 : Fin r → Ω) {y : Fin m → Ω} (hy : ValuesMulIndependent k w y)
    (hspan : ∀ j, logValue w (y j) ∈ Submodule.span ℚ (Set.range fun i => logValue w (x0 i)) ⊔ logValueSpan k w) : m ≤ r := by
  set S := Submodule.span ℚ (Set.range fun i => (logValueSpan k w).mkQ (logValue w (x0 i)))
  have hmap : (Submodule.span ℚ (Set.range fun i => logValue w (x0 i))).map (logValueSpan k w).mkQ ≤ S :=
    Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩))
  have hin : ∀ j, (logValueSpan k w).mkQ (logValue w (y j)) ∈ S := fun j => by
    obtain ⟨s, hs, g, hg, e⟩ := Submodule.mem_sup.1 (hspan j)
    have hg0 : (logValueSpan k w).mkQ g = 0 := by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hg
    rw [← e, map_add, hg0, add_zero]
    exact hmap (Submodule.mem_map_of_mem hs)
  have hli := ((valuesMulIndependent_iff_linearIndependent_mkQ y).1 hy).2
  let y' : Fin m → S := fun j => ⟨_, hin j⟩
  have h' : LinearIndependent ℚ y' := LinearIndependent.of_comp S.subtype hli
  have : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have h1 := h'.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := ℚ) (fun i => (logValueSpan k w).mkQ (logValue w (x0 i)))
  simpa using h1.trans h2

theorem logValue_mem_span_sup_logValueSpan (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {x0 : Fin (rationalRank k (restrictValuation w K)) → Ω}
    (hx0K : ∀ i, x0 i ∈ K) (hx0 : ValuesMulIndependent k w x0) {h : Ω} (hh : h ∈ K) (h0 : h ≠ 0) :
    logValue w h ∈ Submodule.span ℚ (Set.range fun i => logValue w (x0 i)) ⊔ logValueSpan k w := by
  by_contra hn
  have hn' : (logValueSpan k w).mkQ (logValue w h) ∉ Submodule.span ℚ (Set.range fun i => (logValueSpan k w).mkQ (logValue w (x0 i))) := by
    intro hm
    apply hn
    have e0 : Submodule.span ℚ (Set.range fun i => (logValueSpan k w).mkQ (logValue w (x0 i))) =
        (Submodule.span ℚ (Set.range fun i => logValue w (x0 i))).map (logValueSpan k w).mkQ := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [e0] at hm
    obtain ⟨s, hs, e⟩ := hm
    have hg : logValue w h - s ∈ logValueSpan k w := by
      simp only [Submodule.mkQ_apply] at e
      exact (Submodule.Quotient.eq _).1 e.symm
    exact Submodule.mem_sup.2 ⟨s, hs, logValue w h - s, hg, by abel⟩
  have hx00 := ((valuesMulIndependent_iff_linearIndependent_mkQ x0).1 hx0)
  have hv : ValuesMulIndependent k w (Fin.cons h x0 : Fin (rationalRank k (restrictValuation w K) + 1) → Ω) := by
    rw [valuesMulIndependent_iff_linearIndependent_mkQ]
    refine ⟨fun i => Fin.cases h0 (fun j => hx00.1 j) i, ?_⟩
    have e : (fun i => (logValueSpan k w).mkQ (logValue w ((Fin.cons h x0 : Fin (rationalRank k (restrictValuation w K) + 1) → Ω) i))) =
        Fin.cons ((logValueSpan k w).mkQ (logValue w h)) (fun i => (logValueSpan k w).mkQ (logValue w (x0 i))) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [e, linearIndependent_finCons]
    exact ⟨hx00.2, hn'⟩
  have := le_rationalRank hw hA hK (fun i => Fin.cases hh (fun j => hx0K j) i) hv
  omega

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
