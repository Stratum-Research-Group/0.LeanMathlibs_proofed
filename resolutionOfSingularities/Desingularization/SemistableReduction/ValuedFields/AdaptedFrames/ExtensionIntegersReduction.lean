import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SummableEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckAction
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable abbrev ExtensionIntegers (E : Type u) [NormedField E] [IsUltrametricDist E] : ValuationSubring E :=
  (NormedField.valuation (K := E)).valuationSubring

lemma mem_integers {x : E} : x ∈ ExtensionIntegers E ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_integers_iff (a : ExtensionIntegers E) : IsUnit a ↔ ‖(a : E)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : ExtensionIntegers E) : E)‖ ≤ 1 := mem_integers.1 (w : ExtensionIntegers E).2
    have h2 : ‖(((w⁻¹ : (ExtensionIntegers E)ˣ) : ExtensionIntegers E) : E)‖ ≤ 1 := mem_integers.1 ((w⁻¹ : (ExtensionIntegers E)ˣ) : ExtensionIntegers E).2
    have h3 : ((w : ExtensionIntegers E) : E) * (((w⁻¹ : (ExtensionIntegers E)ˣ) : ExtensionIntegers E) : E) = 1 := by
      calc _ = (((w : ExtensionIntegers E) * ((w⁻¹ : (ExtensionIntegers E)ˣ) : ExtensionIntegers E) : ExtensionIntegers E) : E) := rfl
        _ = ((1 : ExtensionIntegers E) : E) := by rw [Units.mul_inv]
        _ = 1 := rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : ExtensionIntegers E) : E), norm_nonneg (((w⁻¹ : (ExtensionIntegers E)ˣ) : ExtensionIntegers E) : E)]
  · intro h
    have ha : (a : E) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    have hb : (a : E)⁻¹ ∈ ExtensionIntegers E := mem_integers.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext (by simp [ha])⟩

lemma residue_eq_zero_iff_norm_lt_one (a : ExtensionIntegers E) : IsLocalRing.residue (ExtensionIntegers E) a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_integers_iff]
  have hle := mem_integers.1 a.2
  exact ⟨fun h => lt_of_le_of_ne hle h, fun h => ne_of_lt h⟩

lemma norm_le_one_of_isRoot_monic {q : Polynomial (ExtensionIntegers E)} (hq : q.Monic) {x : E}
    (hx : (q.map (ExtensionIntegers E).subtype).eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  set n := q.natDegree
  have hq1 : (q.map (ExtensionIntegers E).subtype).Monic := hq.map _
  have hn : (q.map (ExtensionIntegers E).subtype).natDegree = n :=
    Polynomial.natDegree_map_eq_of_injective (ExtensionIntegers E).subtype_injective _
  rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ] at hx
  have hlead : (q.map (ExtensionIntegers E).subtype).coeff n = 1 := by
    rw [← hn]
    exact hq1
  rw [hlead, one_mul] at hx
  have hbig : ∀ i ∈ Finset.range n, ‖(q.map (ExtensionIntegers E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    intro i hi
    rw [norm_mul, norm_pow, Polynomial.coeff_map]
    have hc : ‖((q.coeff i : ExtensionIntegers E) : E)‖ ≤ 1 := mem_integers.1 (q.coeff i).2
    calc ‖((q.coeff i : ExtensionIntegers E) : E)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ i := one_mul _
      _ < ‖x‖ ^ n := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have hpos : 0 < ‖x‖ ^ n := pow_pos (lt_trans one_pos hlt) _
  have hsum : ‖∑ i ∈ Finset.range n, (q.map (ExtensionIntegers E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    rcases Finset.eq_empty_or_nonempty (Finset.range n) with he | hne
    · rw [he, Finset.sum_empty, norm_zero]
      exact hpos
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _
        (fun i => ‖(q.map (ExtensionIntegers E).subtype).coeff i * x ^ i‖) hne
      exact lt_of_le_of_lt
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hjmax) (hbig j hj)
  have heq : x ^ n = -∑ i ∈ Finset.range n, (q.map (ExtensionIntegers E).subtype).coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hx
  have h2 := congrArg norm heq
  rw [norm_neg, norm_pow] at h2
  linarith

lemma isAlgClosed_residueField [IsAlgClosed E] : IsAlgClosed (residue E) := by
  refine IsAlgClosed.of_exists_root _ (fun q hq hirr => ?_)
  have hl : q ∈ Polynomial.lifts (IsLocalRing.residue (ExtensionIntegers E)) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 (fun n => IsLocalRing.residue_surjective _)
  obtain ⟨q0, hmap, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  have hdeg1 : (q0.map (ExtensionIntegers E).subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (ExtensionIntegers E).subtype_injective, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg1
  have hx1 := norm_le_one_of_isRoot_monic hmon hx
  refine ⟨IsLocalRing.residue (ExtensionIntegers E) ⟨x, mem_integers.2 hx1⟩, ?_⟩
  have h0 : q0.eval (⟨x, mem_integers.2 hx1⟩ : ExtensionIntegers E) = 0 := by
    apply (ExtensionIntegers E).subtype_injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hx
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

noncomputable def residueElement (x : E) : residue E :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue (ExtensionIntegers E) ⟨x, mem_integers.2 h⟩ else 0

lemma reduction_coe (a : ExtensionIntegers E) : residueElement (a : E) = IsLocalRing.residue (ExtensionIntegers E) a := by
  rw [residueElement, dif_pos (mem_integers.1 a.2)]

lemma reduction_add {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueElement (x + y) = residueElement x + residueElement y := by
  have h := reduction_coe (E := E) (⟨x, mem_integers.2 hx⟩ + ⟨y, mem_integers.2 hy⟩)
  rw [map_add, ← reduction_coe, ← reduction_coe] at h
  exact h

lemma reduction_mul {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueElement (x * y) = residueElement x * residueElement y := by
  have h := reduction_coe (E := E) (⟨x, mem_integers.2 hx⟩ * ⟨y, mem_integers.2 hy⟩)
  rw [map_mul, ← reduction_coe, ← reduction_coe] at h
  exact h

lemma reduction_neg {x : E} (hx : ‖x‖ ≤ 1) : residueElement (-x) = -residueElement x := by
  have h := reduction_coe (E := E) (-⟨x, mem_integers.2 hx⟩)
  rw [map_neg, ← reduction_coe] at h
  exact h

lemma reduction_sub {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueElement (x - y) = residueElement x - residueElement y := by
  rw [sub_eq_add_neg, reduction_add hx (by rwa [norm_neg]), reduction_neg hy, ← sub_eq_add_neg]

lemma reduction_one : residueElement (1 : E) = 1 := by
  have h := reduction_coe (E := E) 1
  rw [map_one] at h
  exact h

lemma reduction_zero : residueElement (0 : E) = 0 := by
  have h := reduction_coe (E := E) 0
  rw [map_zero] at h
  exact h

lemma reduction_pow {x : E} (hx : ‖x‖ ≤ 1) (n : ℕ) : residueElement (x ^ n) = residueElement x ^ n := by
  induction n with
  | zero => simp [reduction_one]
  | succ n ih =>
    rw [pow_succ, reduction_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih,
      pow_succ]

lemma reduction_eq_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residueElement x = 0 ↔ ‖x‖ < 1 := by
  have h := reduction_coe (E := E) ⟨x, mem_integers.2 hx⟩
  rw [h, residue_eq_zero_iff_norm_lt_one]

lemma reduction_eq_zero_of_norm_lt {x : E} (hx : ‖x‖ < 1) : residueElement x = 0 := (reduction_eq_zero_iff hx.le).2 hx

lemma reduction_eq_iff {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueElement x = residueElement y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← reduction_sub hx hy, reduction_eq_zero_iff]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))

lemma reduction_ne_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residueElement x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, reduction_eq_zero_iff hx]
  exact ⟨fun h => le_antisymm hx (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

lemma reduction_surjective (c : residue E) : ∃ x : E, ‖x‖ ≤ 1 ∧ residueElement x = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, mem_integers.1 a.2, reduction_coe a⟩

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residueElement (∑ i ∈ s, f i) = ∑ i ∈ s, residueElement (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduction_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduction_add (h a (Finset.mem_insert_self _ _)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i hi => h i (Finset.mem_insert_of_mem hi)

lemma reduction_prod {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residueElement (∏ i ∈ s, f i) = ∏ i ∈ s, residueElement (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduction_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      reduction_mul (h a (Finset.mem_insert_self _ _)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i hi => h i (Finset.mem_insert_of_mem hi)

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

def extensionIntegersMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : ExtensionIntegers E →+* ExtensionIntegers E where
  toFun a := ⟨g a, mem_integers.2 (by rw [hg]; exact mem_integers.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomExtensionIntegersMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : IsLocalHom (extensionIntegersMap g hg) := by
  refine ⟨fun a ha => ?_⟩
  rw [isUnit_integers_iff] at ha ⊢
  simpa [extensionIntegersMap, hg] using ha

noncomputable def residueMap (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) : residue E →+* residue E :=
  IsLocalRing.ResidueField.map (extensionIntegersMap g hg)

lemma reductionMap_reduction (g : E →+* E) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : E) :
    residueMap g hg (residueElement x) = residueElement (g x) := by
  by_cases hx : ‖x‖ ≤ 1
  · have h1 := reduction_coe (E := E) ⟨x, mem_integers.2 hx⟩
    have h2 := reduction_coe (E := E) (extensionIntegersMap g hg ⟨x, mem_integers.2 hx⟩)
    simp only at h1 h2
    rw [h1, residueMap, IsLocalRing.ResidueField.map_residue, ← h2]
    rfl
  · have hx' : ¬ ‖g x‖ ≤ 1 := by rwa [hg]
    rw [residueElement, dif_neg hx, residueElement, dif_neg hx', map_zero]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
