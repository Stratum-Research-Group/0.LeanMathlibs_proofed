import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TsumEvaluation
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupActions
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable abbrev normValuationSubring (E : Type u) [NormedField E] [IsUltrametricDist E] : ValuationSubring E :=
  (NormedField.valuation (K := E)).valuationSubring

lemma mem_normValuationSubring_iff {x : E} : x ∈ normValuationSubring E ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_iff_norm_eq_one (a : normValuationSubring E) : IsUnit a ↔ ‖(a : E)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : normValuationSubring E) : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 (w : normValuationSubring E).2
    have h2 : ‖(((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 ((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E).2
    have h3 : ((w : normValuationSubring E) : E) * (((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E) = 1 := by
      calc _ = (((w : normValuationSubring E) * ((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : normValuationSubring E) : E) := rfl
        _ = ((1 : normValuationSubring E) : E) := by rw [Units.mul_inv]
        _ = 1 := rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : normValuationSubring E) : E), norm_nonneg (((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E)]
  · intro h
    have ha : (a : E) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hb : (a : E)⁻¹ ∈ normValuationSubring E := mem_normValuationSubring_iff.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext (by simp [ha])⟩

lemma isLocalRing_residue_eq_zero_iff (a : normValuationSubring E) : IsLocalRing.residue (normValuationSubring E) a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_norm_eq_one]
  have := mem_normValuationSubring_iff.1 a.2
  exact ⟨fun h => lt_of_le_of_ne this h, fun h => ne_of_lt h⟩

lemma norm_le_one_of_monic_eval_eq_zero {q : Polynomial (normValuationSubring E)} (hq : q.Monic) {x : E}
    (hx : (q.map (normValuationSubring E).subtype).eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  set n := q.natDegree
  have hq1 : (q.map (normValuationSubring E).subtype).Monic := hq.map _
  have hn : (q.map (normValuationSubring E).subtype).natDegree = n :=
    Polynomial.natDegree_map_eq_of_injective (normValuationSubring E).subtype_injective _
  rw [Polynomial.eval_eq_sum_range, hn] at hx
  rw [Finset.sum_range_succ] at hx
  have hlead : (q.map (normValuationSubring E).subtype).coeff n = 1 := by
    rw [← hn]; exact hq1
  rw [hlead, one_mul] at hx
  have hbig : ∀ i ∈ Finset.range n, ‖(q.map (normValuationSubring E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    intro i hi
    rw [norm_mul, norm_pow, Polynomial.coeff_map]
    have hc : ‖((q.coeff i : normValuationSubring E) : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 (q.coeff i).2
    calc ‖((q.coeff i : normValuationSubring E) : E)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ i := one_mul _
      _ < ‖x‖ ^ n := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have hpos : 0 < ‖x‖ ^ n := pow_pos (lt_trans one_pos hlt) _
  have hsum : ‖∑ i ∈ Finset.range n, (q.map (normValuationSubring E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    rcases Finset.eq_empty_or_nonempty (Finset.range n) with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact hpos
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _
        (fun i => ‖(q.map (normValuationSubring E).subtype).coeff i * x ^ i‖) hne
      exact lt_of_le_of_lt
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hjmax) (hbig j hj)
  have : x ^ n = -∑ i ∈ Finset.range n, (q.map (normValuationSubring E).subtype).coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
  have h2 := congrArg norm this
  rw [norm_neg, norm_pow] at h2
  linarith

lemma isAlgClosed_residueField [IsAlgClosed E] : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField E) := by
  refine IsAlgClosed.of_exists_root _ (fun q hq hirr => ?_)
  have hl : q ∈ Polynomial.lifts (IsLocalRing.residue (normValuationSubring E)) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 (fun n => IsLocalRing.residue_surjective _)
  obtain ⟨q0, hmap, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  have hdeg1 : (q0.map (normValuationSubring E).subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (normValuationSubring E).subtype_injective, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg1
  have hx1 := norm_le_one_of_monic_eval_eq_zero hmon hx
  refine ⟨IsLocalRing.residue (normValuationSubring E) ⟨x, mem_normValuationSubring_iff.2 hx1⟩, ?_⟩
  have h0 : q0.eval (⟨x, mem_normValuationSubring_iff.2 hx1⟩ : normValuationSubring E) = 0 := by
    apply (normValuationSubring E).subtype_injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hx
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

noncomputable def residue (x : E) : Desingularization.NonarchimedeanAnalysis.NormResidueField E :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue (normValuationSubring E) ⟨x, mem_normValuationSubring_iff.2 h⟩ else 0

lemma residue_coe_eq_isLocalRing_residue (a : normValuationSubring E) : residue (a : E) = IsLocalRing.residue (normValuationSubring E) a := by
  rw [residue, dif_pos (mem_normValuationSubring_iff.1 a.2)]

lemma residue_add {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  have := residue_coe_eq_isLocalRing_residue (E := E) (⟨x, mem_normValuationSubring_iff.2 hx⟩ + ⟨y, mem_normValuationSubring_iff.2 hy⟩)
  rw [map_add, ← residue_coe_eq_isLocalRing_residue, ← residue_coe_eq_isLocalRing_residue] at this
  exact this

lemma residue_mul {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  have := residue_coe_eq_isLocalRing_residue (E := E) (⟨x, mem_normValuationSubring_iff.2 hx⟩ * ⟨y, mem_normValuationSubring_iff.2 hy⟩)
  rw [map_mul, ← residue_coe_eq_isLocalRing_residue, ← residue_coe_eq_isLocalRing_residue] at this
  exact this

lemma residue_neg {x : E} (hx : ‖x‖ ≤ 1) : residue (-x) = -residue x := by
  have := residue_coe_eq_isLocalRing_residue (E := E) (-⟨x, mem_normValuationSubring_iff.2 hx⟩)
  rw [map_neg, ← residue_coe_eq_isLocalRing_residue] at this
  exact this

lemma residue_sub {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [sub_eq_add_neg, residue_add hx (by rwa [norm_neg]), residue_neg hy, ← sub_eq_add_neg]

lemma residue_one : residue (1 : E) = 1 := by
  have := residue_coe_eq_isLocalRing_residue (E := E) 1
  rw [map_one] at this; exact this

lemma residue_zero : residue (0 : E) = 0 := by
  have := residue_coe_eq_isLocalRing_residue (E := E) 0
  rw [map_zero] at this; exact this

lemma residue_pow {x : E} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih, pow_succ]

lemma residue_eq_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  have := residue_coe_eq_isLocalRing_residue (E := E) ⟨x, mem_normValuationSubring_iff.2 hx⟩
  rw [this, isLocalRing_residue_eq_zero_iff]

lemma residue_eq_zero_of_norm_lt_one {x : E} (hx : ‖x‖ < 1) : residue x = 0 := (residue_eq_zero_iff hx.le).2 hx

lemma residue_eq_residue_iff {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue x = residue y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← residue_sub hx hy, residue_eq_zero_iff]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))

lemma residue_ne_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residue x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, residue_eq_zero_iff hx]
  exact ⟨fun h => le_antisymm hx (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

lemma exists_norm_le_one_residue_eq (c : Desingularization.NonarchimedeanAnalysis.NormResidueField E) : ∃ x : E, ‖x‖ ≤ 1 ∧ residue x = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, mem_normValuationSubring_iff.1 a.2, residue_coe_eq_isLocalRing_residue a⟩

lemma residue_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self _ _)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i hi => h i (Finset.mem_insert_of_mem hi)

lemma residue_prod {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∏ i ∈ s, f i) = ∏ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      residue_mul (h a (Finset.mem_insert_self _ _)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i hi => h i (Finset.mem_insert_of_mem hi)

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

def valuationSubringMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : normValuationSubring E →+* normValuationSubring E where
  toFun a := ⟨g a, mem_normValuationSubring_iff.2 (by rw [hg]; exact mem_normValuationSubring_iff.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomValuationSubringMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : IsLocalHom (valuationSubringMap g hg) := by
  refine ⟨fun a ha => ?_⟩
  rw [isUnit_iff_norm_eq_one] at ha ⊢
  simpa [valuationSubringMap, hg] using ha

noncomputable def residueFieldMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* Desingularization.NonarchimedeanAnalysis.NormResidueField E :=
  IsLocalRing.ResidueField.map (valuationSubringMap g hg)

lemma residueFieldMap_residue (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : E) : residueFieldMap g hg (residue x) = residue (g x) := by
  by_cases hx : ‖x‖ ≤ 1
  · have h1 := residue_coe_eq_isLocalRing_residue (E := E) ⟨x, mem_normValuationSubring_iff.2 hx⟩
    have h2 := residue_coe_eq_isLocalRing_residue (E := E) (valuationSubringMap g hg ⟨x, mem_normValuationSubring_iff.2 hx⟩)
    simp only at h1 h2
    rw [h1, residueFieldMap, IsLocalRing.ResidueField.map_residue, ← h2]; rfl
  · have hx' : ¬ ‖g x‖ ≤ 1 := by rwa [hg]
    rw [residue, dif_neg hx, residue, dif_neg hx', map_zero]

end

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
