import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UltrafilterLimit
open Filter Topology
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

lemma mem_nullIdeal (f : bounded w) :
    f ∈ nullIdeal w ↔ Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) uniformNeighborhood (𝓝 0) := Iff.rfl

lemma cauchySeq_inv (f : bounded w) (hℓ : 0 < limit w f) : ∃ g : bounded w, f * g - 1 ∈ nullIdeal w := by
  classical
  set ℓ := limit w f with hℓdef
  let g : ℕ → L := fun k => if ℓ / 2 < (w ((f : ℕ → L) k) : ℝ) then ((f : ℕ → L) k)⁻¹ else 0
  have hg : g ∈ bounded w := by
    refine ⟨2 / ℓ, fun k => ?_⟩
    by_cases h : ℓ / 2 < (w ((f : ℕ → L) k) : ℝ)
    · have e : g k = ((f : ℕ → L) k)⁻¹ := if_pos h
      rw [e, map_inv₀, NNReal.coe_inv]
      have hpos : 0 < (w ((f : ℕ → L) k) : ℝ) := lt_trans (by linarith) h
      rw [inv_le_comm₀ hpos (by positivity), inv_div]
      exact h.le
    · have e : g k = 0 := if_neg h
      rw [e, map_zero, NNReal.coe_zero]; positivity
  refine ⟨⟨g, hg⟩, ?_⟩
  have hev : ∀ᶠ k in uniformNeighborhood, ℓ / 2 < (w ((f : ℕ → L) k) : ℝ) :=
    (tendsto_limit w f).eventually (lt_mem_nhds (by linarith))
  rw [mem_nullIdeal]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with k hk
  have hne : (f : ℕ → L) k ≠ 0 := by
    intro h0; rw [h0, map_zero, NNReal.coe_zero] at hk; linarith
  have e1 : (((f * ⟨g, hg⟩ - 1 : bounded w) : ℕ → L) k) = (f : ℕ → L) k * g k - 1 := rfl
  have e2 : g k = ((f : ℕ → L) k)⁻¹ := if_pos hk
  rw [e1, e2, mul_inv_cancel₀ hne, sub_self, map_zero, NNReal.coe_zero]

lemma isField_quotient : IsField (bounded w ⧸ nullIdeal w) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h1 : (1 : bounded w) ∈ nullIdeal w := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h.symm
    rw [mem_nullIdeal_iff, limit_one] at h1
    exact one_ne_zero h1⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hf : f ∉ nullIdeal w := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hℓ : 0 < limit w f :=
      lt_of_le_of_ne (limit_nonneg w f) (fun h => hf ((mem_nullIdeal_iff w f).2 h.symm))
    obtain ⟨g, hg⟩ := cauchySeq_inv w f hℓ
    refine ⟨Ideal.Quotient.mk _ g, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (nullIdeal w)), Ideal.Quotient.eq]
    exact hg

instance instIsMaximalNullIdeal : (nullIdeal w).IsMaximal := Ideal.Quotient.maximal_of_isField _ (isField_quotient w)

abbrev quotientField := bounded w ⧸ nullIdeal w

noncomputable instance instFieldQuotientField : Field (quotientField w) := Ideal.Quotient.field _

noncomputable def normOnQuotient (q : quotientField w) : ℝ := limit w (Ideal.Quotient.mk_surjective q).choose

lemma quotientNorm_mk (f : bounded w) : normOnQuotient w (Ideal.Quotient.mk (nullIdeal w) f) = limit w f := by
  unfold normOnQuotient
  apply limit_congr
  exact Ideal.Quotient.eq.1 (Ideal.Quotient.mk_surjective _).choose_spec

noncomputable def absOnQuotient : AbsoluteValue (quotientField w) ℝ where
  toFun := normOnQuotient w
  map_mul' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, quotientNorm_mk, quotientNorm_mk, quotientNorm_mk, limit_mul]
  nonneg' a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientNorm_mk]; exact limit_nonneg w f
  eq_zero' a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientNorm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_nullIdeal_iff]
  add_le' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, quotientNorm_mk, quotientNorm_mk, quotientNorm_mk]
    exact (limit_add_le w f g).trans (max_le_add_of_nonneg (limit_nonneg w f) (limit_nonneg w g))

lemma quotientAbs_mk (f : bounded w) : absOnQuotient w (Ideal.Quotient.mk (nullIdeal w) f) = limit w f := quotientNorm_mk w f

abbrev indexUltrafilter := WithAbs (absOnQuotient w)

noncomputable def equivClass (f : bounded w) : indexUltrafilter w := WithAbs.toAbs (absOnQuotient w) (Ideal.Quotient.mk (nullIdeal w) f)

lemma norm_quotientMk (f : bounded w) : ‖equivClass w f‖ = limit w f := quotientAbs_mk w f

lemma quotientMk_surjective (x : indexUltrafilter w) : ∃ f, equivClass w f = x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.ofAbs
  exact ⟨f, by rw [equivClass, hf]⟩

lemma quotientMk_sub (f g : bounded w) : equivClass w (f - g) = equivClass w f - equivClass w g := by
  simp [equivClass, map_sub]

lemma quotientMk_add (f g : bounded w) : equivClass w (f + g) = equivClass w f + equivClass w g := by
  simp [equivClass, map_add]

instance instIsUltraIndexUltrafilter : IsUltrametricDist (indexUltrafilter w) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    obtain ⟨f, rfl⟩ := quotientMk_surjective w x
    obtain ⟨g, rfl⟩ := quotientMk_surjective w y
    rw [← quotientMk_add, norm_quotientMk, norm_quotientMk, norm_quotientMk]
    exact limit_add_le w f g

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension
