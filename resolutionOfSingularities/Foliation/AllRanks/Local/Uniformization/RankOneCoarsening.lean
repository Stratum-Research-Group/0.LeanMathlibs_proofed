import Mathlib

universe u

namespace Foliation.AllRanks.Local.Uniformization

open IsLocalRing

variable {κ : Type u} [Field κ]

theorem valuationSubring_le_total_of_ge {V W W' : ValuationSubring κ} (h : V ≤ W) (h' : V ≤ W') : W ≤ W' ∨ W' ≤ W := by
  by_contra hn
  push Not at hn
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 hn.1
  obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 hn.2
  have hx0 : x ≠ 0 := fun e => hx' (e ▸ W'.zero_mem)
  have hy0 : y ≠ 0 := fun e => hy' (e ▸ W.zero_mem)
  rcases V.mem_or_inv_mem (x / y) with e | e
  · exact hx' (by simpa [hy0] using W'.mul_mem _ _ (h' e) hy)
  · exact hy' (by simpa [hx0] using W.mul_mem _ _ (h e) hx)

theorem exists_maximal_ne_top_valuationSubring_ge (B : Subring κ) [IsNoetherianRing B] (hB : ∀ x : κ, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b)
    (V : ValuationSubring κ) (hBV : ∀ x ∈ B, x ∈ V) (hV : V ≠ ⊤) :
    ∃ W : ValuationSubring κ, V ≤ W ∧ W ≠ ⊤ ∧ ∀ W', W ≤ W' → W' ≠ ⊤ → W' ≤ W := by
  classical
  let c : {W : ValuationSubring κ // V ≤ W ∧ W ≠ ⊤} → Ideal B := fun W =>
    (maximalIdeal W.1).comap (Subring.inclusion (show B ≤ W.1.toSubring from fun x hx => W.2.1 (hBV x hx)))
  have hc : ∀ W (b : B), b ∈ c W ↔ (b : κ) ∈ W.1.nonunits := fun W b =>
    (ValuationSubring.coe_mem_nonunits_iff (a := (⟨b, W.2.1 (hBV b b.2)⟩ : W.1))).symm
  haveI : Nonempty {W : ValuationSubring κ // V ≤ W ∧ W ≠ ⊤} := ⟨⟨V, le_rfl, hV⟩⟩
  let W0 := Function.argmin (fun W => (c W).height)
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ c W0, b ≠ 0 := by
    by_contra hn
    push Not at hn
    refine W0.2.2 (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hB x
    have : b⁻¹ ∈ W0.1 := by
      by_contra hi
      exact hb0 (congrArg Subtype.val (hn ⟨b, hb⟩ ((hc W0 _).2 ((W0.1.mem_nonunits_iff_or).2 (Or.inr hi)))))
    rw [div_eq_mul_inv]
    exact W0.1.mul_mem _ _ (W0.2.1 (hBV a ha)) this
  have hb0' : (b : κ) ≠ 0 := fun h => hb0 (Subtype.ext h)
  have hbW : ∀ W : {W : ValuationSubring κ // V ≤ W ∧ W ≠ ⊤}, (b : κ)⁻¹ ∉ W.1 := by
    intro W
    have h0 : (b : κ)⁻¹ ∉ W0.1 := ((W0.1.mem_nonunits_iff_or).1 ((hc W0 b).1 hb)).resolve_left hb0'
    rcases valuationSubring_le_total_of_ge W.2.1 W0.2.1 with h | h
    · exact fun hi => h0 (h hi)
    · have hle : c W ≤ c W0 := fun x hx => (hc W0 x).2 ((ValuationSubring.nonunits_le_nonunits.2 h) ((hc W x).1 hx))
      have heq : c W = c W0 := by
        by_contra hne
        haveI : (c W).IsPrime := Ideal.comap_isPrime _ _
        exact Function.not_lt_argmin (fun W => (c W).height) W
          (Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hle hne))
      exact ((W.1.mem_nonunits_iff_or).1 ((hc W b).1 (heq ▸ hb))).resolve_left hb0'
  have two : ∀ {x y : κ}, (∃ W : {W : ValuationSubring κ // V ≤ W ∧ W ≠ ⊤}, x ∈ W.1) →
      (∃ W : {W : ValuationSubring κ // V ≤ W ∧ W ≠ ⊤}, y ∈ W.1) →
      ∃ W : {W : ValuationSubring κ // V ≤ W ∧ W ≠ ⊤}, x ∈ W.1 ∧ y ∈ W.1 := by
    rintro x y ⟨W, hx⟩ ⟨W', hy⟩
    rcases valuationSubring_le_total_of_ge W.2.1 W'.2.1 with h | h
    · exact ⟨W', h hx, hy⟩
    · exact ⟨W, hx, h hy⟩
  let U : ValuationSubring κ :=
    { carrier := {x | ∃ W : {W : ValuationSubring κ // V ≤ W ∧ W ≠ ⊤}, x ∈ W.1}
      mul_mem' := fun hx hy => (two hx hy).imp fun W h => W.1.mul_mem _ _ h.1 h.2
      add_mem' := fun hx hy => (two hx hy).imp fun W h => W.1.add_mem _ _ h.1 h.2
      one_mem' := ⟨W0, W0.1.one_mem⟩
      zero_mem' := ⟨W0, W0.1.zero_mem⟩
      neg_mem' := fun hx => hx.imp fun W h => W.1.neg_mem _ h
      mem_or_inv_mem' := fun x => (W0.1.mem_or_inv_mem x).imp (fun h => ⟨W0, h⟩) fun h => ⟨W0, h⟩ }
  have hVU : V ≤ U := fun x hx => ⟨W0, W0.2.1 hx⟩
  refine ⟨U, hVU, fun h => ?_, fun W' h1 h2 x hx => ⟨⟨W', hVU.trans h1, h2⟩, hx⟩⟩
  obtain ⟨W, hW⟩ : (b : κ)⁻¹ ∈ U := h ▸ ValuationSubring.mem_top _
  exact hbW W hW

theorem exists_realAddValuation_of_maximal_ne_top (W : ValuationSubring κ) (hW : W ≠ ⊤) (hmax : ∀ W', W ≤ W' → W' ≠ ⊤ → W' ≤ W) :
    ∃ ν : AddValuation κ (WithTop ℝ), (∃ f, f ≠ 0 ∧ ν f ≠ 0) ∧ ∀ x ∈ W, 0 ≤ ν x := by
  classical
  have harch : ∀ x : κ, x ∈ W → x⁻¹ ∉ W → ∀ z : κ, ∃ n : ℕ, x ^ n * z ∈ W := by
    intro x hx hxi z
    let U : ValuationSubring κ :=
      { carrier := {z | ∃ n : ℕ, x ^ n * z ∈ W}
        mul_mem' := by
          rintro a b ⟨n, ha⟩ ⟨m, hb⟩
          exact ⟨n + m, by convert W.mul_mem _ _ ha hb using 1; ring⟩
        add_mem' := by
          rintro a b ⟨n, ha⟩ ⟨m, hb⟩
          exact ⟨n + m, by
            convert W.add_mem _ _ (W.mul_mem _ _ (pow_mem hx m) ha) (W.mul_mem _ _ (pow_mem hx n) hb) using 1; ring⟩
        one_mem' := ⟨0, by simp⟩
        zero_mem' := ⟨0, by simp⟩
        neg_mem' := by
          rintro a ⟨n, ha⟩
          exact ⟨n, by convert W.neg_mem _ ha using 1; ring⟩
        mem_or_inv_mem' := fun a => (W.mem_or_inv_mem a).imp (fun h => ⟨0, by simpa using h⟩)
          fun h => ⟨0, by simpa using h⟩ }
    have hx0 : x ≠ 0 := fun h => hxi (by rw [h, inv_zero]; exact W.zero_mem)
    have : U = ⊤ := by
      by_contra h
      exact hxi (hmax U (fun a ha => ⟨0, by simpa using ha⟩) h ⟨1, by simp [hx0]⟩)
    exact (this ▸ ValuationSubring.mem_top z : z ∈ U)
  let v := W.valuation
  haveI : Archimedean (Additive (W.ValueGroup)ˣ) := ⟨fun a b hb => by
    obtain ⟨z, hz⟩ := W.valuation_surjective (a.toMul : W.ValueGroup)
    obtain ⟨y, hy⟩ := W.valuation_surjective (b.toMul : W.ValueGroup)
    have h1 : 1 < v y := by rw [hy]; exact Units.val_lt_val.2 hb
    have hyW : y ∉ W := fun h => not_le.2 h1 ((W.valuation_le_one_iff y).2 h)
    obtain ⟨n, hn⟩ := harch y⁻¹ ((W.mem_or_inv_mem y).resolve_left hyW) (by rwa [inv_inv]) z
    have h2 := (W.valuation_le_one_iff _).2 hn
    rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans h1) n), mul_one, hz, hy] at h2
    exact ⟨n, (Units.val_le_val (a := a.toMul) (b := b.toMul ^ n)).1 (by rw [Units.val_pow_eq_pow_val]; exact h2)⟩⟩
  obtain ⟨f, hf⟩ := Archimedean.exists_orderAddMonoidHom_real_injective (Additive (W.ValueGroup)ˣ)
  have hv0 : ∀ {x : κ}, x ≠ 0 → v x ≠ 0 := fun h => (map_ne_zero v).2 h
  let g : κ → WithTop ℝ := fun x => if h : x = 0 then ⊤ else ((-f (Additive.ofMul (Units.mk0 (v x) (hv0 h))) : ℝ) : WithTop ℝ)
  have hg : ∀ {x y : κ}, v x ≤ v y → g y ≤ g x := by
    intro x y h
    by_cases hx : x = 0
    · simp [g, hx]
    have hy : y ≠ 0 := fun e => hv0 hx (le_zero_iff.1 (by simpa [e] using h))
    simp only [g, dif_neg hx, dif_neg hy, WithTop.coe_le_coe, neg_le_neg_iff]
    exact f.monotone' (Units.val_le_val.1 h)
  have hg1 : g 1 = 0 := by simp [g]
  refine ⟨AddValuation.of g (by simp [g]) hg1 (fun x y => ?_) fun x y => ?_, ?_, fun x hx => ?_⟩
  · rcases le_max_iff.1 (v.map_add x y) with h | h
    · exact (min_le_left _ _).trans (hg h)
    · exact (min_le_right _ _).trans (hg h)
  · by_cases hx : x = 0
    · simp [g, hx]
    by_cases hy : y = 0
    · simp [g, hy]
    have : Units.mk0 (v (x * y)) (hv0 (mul_ne_zero hx hy)) = Units.mk0 (v x) (hv0 hx) * Units.mk0 (v y) (hv0 hy) :=
      Units.ext (map_mul v x y)
    simp only [g, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy), this, ofMul_mul, map_add, neg_add,
      WithTop.coe_add]
  · obtain ⟨x, -, hx⟩ := SetLike.not_le_iff_exists.1 (fun h => hW (top_le_iff.1 h))
    have hx0 : x ≠ 0 := fun e => hx (e ▸ W.zero_mem)
    refine ⟨x, hx0, fun h => hx ((W.valuation_le_one_iff x).1 ?_)⟩
    have h' : g x = 0 := h
    simp only [g, dif_neg hx0, WithTop.coe_eq_zero, neg_eq_zero] at h'
    have := hf (h'.trans (map_zero f).symm)
    exact (congrArg (fun u : Additive (W.ValueGroup)ˣ => ((u.toMul : (W.ValueGroup)ˣ) : W.ValueGroup)) this).le
  · show 0 ≤ g x
    rw [← hg1]
    exact hg (by rw [map_one]; exact (W.valuation_le_one_iff x).2 hx)

end Foliation.AllRanks.Local.Uniformization
