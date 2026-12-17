import Desingularization.CompleteValuedFields.UltralimNorm

open Filter Topology
open scoped NNReal

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

lemma mem_nullIdeal_iff_tendsto (f : boundedSequences w) :
    f ∈ nullIdeal w ↔ Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 0) := Iff.rfl

lemma exists_mul_sub_one_mem_nullIdeal (f : boundedSequences w) (hℓ : 0 < ultralimNorm w f) : ∃ g : boundedSequences w, f * g - 1 ∈ nullIdeal w := by
  classical
  set ℓ := ultralimNorm w f with hℓdef
  let g : ℕ → L := fun k => if ℓ / 2 < (w ((f : ℕ → L) k) : ℝ) then ((f : ℕ → L) k)⁻¹ else 0
  have hg : g ∈ boundedSequences w := by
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
  have hev : ∀ᶠ k in hyperfilterNat, ℓ / 2 < (w ((f : ℕ → L) k) : ℝ) :=
    (tendsto_ultralimNorm w f).eventually (lt_mem_nhds (by linarith))
  rw [mem_nullIdeal_iff_tendsto]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with k hk
  have hne : (f : ℕ → L) k ≠ 0 := by
    intro h0; rw [h0, map_zero, NNReal.coe_zero] at hk; linarith
  have e1 : (((f * ⟨g, hg⟩ - 1 : boundedSequences w) : ℕ → L) k) = (f : ℕ → L) k * g k - 1 := rfl
  have e2 : g k = ((f : ℕ → L) k)⁻¹ := if_pos hk
  rw [e1, e2, mul_inv_cancel₀ hne, sub_self, map_zero, NNReal.coe_zero]

lemma isField_quotient_nullIdeal : IsField (boundedSequences w ⧸ nullIdeal w) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h1 : (1 : boundedSequences w) ∈ nullIdeal w := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h.symm
    rw [mem_nullIdeal_iff_ultralimNorm_eq_zero, ultralimNorm_one] at h1
    exact one_ne_zero h1⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hf : f ∉ nullIdeal w := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hℓ : 0 < ultralimNorm w f :=
      lt_of_le_of_ne (ultralimNorm_nonneg w f) (fun h => hf ((mem_nullIdeal_iff_ultralimNorm_eq_zero w f).2 h.symm))
    obtain ⟨g, hg⟩ := exists_mul_sub_one_mem_nullIdeal w f hℓ
    refine ⟨Ideal.Quotient.mk _ g, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (nullIdeal w)), Ideal.Quotient.eq]
    exact hg

instance instIsMaximalNullIdeal : (nullIdeal w).IsMaximal := Ideal.Quotient.maximal_of_isField _ (isField_quotient_nullIdeal w)

abbrev UltrapowerQuotient := boundedSequences w ⧸ nullIdeal w

noncomputable instance instFieldUltrapowerQuotient : Field (UltrapowerQuotient w) := Ideal.Quotient.field _

noncomputable def quotientNorm (q : UltrapowerQuotient w) : ℝ := ultralimNorm w (Ideal.Quotient.mk_surjective q).choose

lemma quotientNorm_mk (f : boundedSequences w) : quotientNorm w (Ideal.Quotient.mk (nullIdeal w) f) = ultralimNorm w f := by
  unfold quotientNorm
  apply ultralimNorm_eq_of_sub_mem_nullIdeal
  exact Ideal.Quotient.eq.1 (Ideal.Quotient.mk_surjective _).choose_spec

noncomputable def ultrapowerAbs : AbsoluteValue (UltrapowerQuotient w) ℝ where
  toFun := quotientNorm w
  map_mul' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, quotientNorm_mk, quotientNorm_mk, quotientNorm_mk, ultralimNorm_mul]
  nonneg' a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientNorm_mk]; exact ultralimNorm_nonneg w f
  eq_zero' a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientNorm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_nullIdeal_iff_ultralimNorm_eq_zero]
  add_le' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, quotientNorm_mk, quotientNorm_mk, quotientNorm_mk]
    exact (ultralimNorm_add_le_max w f g).trans (max_le_add_of_nonneg (ultralimNorm_nonneg w f) (ultralimNorm_nonneg w g))

lemma ultrapowerAbs_mk (f : boundedSequences w) : ultrapowerAbs w (Ideal.Quotient.mk (nullIdeal w) f) = ultralimNorm w f := quotientNorm_mk w f

abbrev NormedUltrapower := WithAbs (ultrapowerAbs w)

noncomputable def ultrapowerClass (f : boundedSequences w) : NormedUltrapower w := WithAbs.toAbs (ultrapowerAbs w) (Ideal.Quotient.mk (nullIdeal w) f)

lemma norm_ultrapowerClass (f : boundedSequences w) : ‖ultrapowerClass w f‖ = ultralimNorm w f := ultrapowerAbs_mk w f

lemma ultrapowerClass_surjective (x : NormedUltrapower w) : ∃ f, ultrapowerClass w f = x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.ofAbs
  exact ⟨f, by rw [ultrapowerClass, hf]⟩

lemma ultrapowerClass_sub (f g : boundedSequences w) : ultrapowerClass w (f - g) = ultrapowerClass w f - ultrapowerClass w g := by
  simp [ultrapowerClass, map_sub]

lemma ultrapowerClass_add (f g : boundedSequences w) : ultrapowerClass w (f + g) = ultrapowerClass w f + ultrapowerClass w g := by
  simp [ultrapowerClass, map_add]

instance instIsUltrametricDistNormedUltrapower : IsUltrametricDist (NormedUltrapower w) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    obtain ⟨f, rfl⟩ := ultrapowerClass_surjective w x
    obtain ⟨g, rfl⟩ := ultrapowerClass_surjective w y
    rw [← ultrapowerClass_add, norm_ultrapowerClass, norm_ultrapowerClass, norm_ultrapowerClass]
    exact ultralimNorm_add_le_max w f g

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension
