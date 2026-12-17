import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.PrimitiveElementData
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {A : Type*} [Field A] (ι : A →+* Q)

lemma norm_eq_one_of_norm_sub_lt_one {a b : Q} (ha : ‖a‖ = 1) (h : ‖b - a‖ < 1) : ‖b‖ = 1 := by
  have h1 : ‖b‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (b - a) a
    rw [sub_add_cancel] at this; exact this.trans (max_le h.le ha.le)
  refine le_antisymm h1 ?_
  by_contra hc; push Not at hc
  have := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel, ha] at this
  have h' : ‖a - b‖ < 1 := by rw [← norm_neg, neg_sub]; exact h
  exact absurd this (not_le.2 (max_lt h' hc))

lemma norm_lt_one_of_norm_sub_lt_one {a b : Q} (ha : ‖a‖ < 1) (h : ‖b - a‖ < 1) : ‖b‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (b - a) a
  rw [sub_add_cancel] at this; exact this.trans_lt (max_lt h ha)

lemma eval_congr (g' : (IntegralSubring ι)[X]) {y z : Q} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (h : ‖y - z‖ < 1) :
    ‖((g'.map (IntegralSubring ι).subtype).map ι).eval y - ((g'.map (IntegralSubring ι).subtype).map ι).eval z‖ < 1 := by
  rw [← residue_eq_iff (eval_residue ι g' hy).1 (eval_residue ι g' hz).1, (eval_residue ι g' hy).2, (eval_residue ι g' hz).2,
    (residue_eq_iff hy hz).2 h]

lemma eval_congr_residue (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) {y z : Q} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖y - z‖ < 1) : ‖(g.map ι).eval y - (g.map ι).eval z‖ < 1 := by
  have := eval_congr ι (liftPolynomial ι g hg) hy hz h
  rwa [map_liftPolynomial] at this

lemma norm_eval_le (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) {y : Q} (hy : ‖y‖ ≤ 1) :
    ‖(g.map ι).eval y‖ ≤ 1 := by
  have := (eval_residue ι (liftPolynomial ι g hg) hy).1
  rwa [map_liftPolynomial] at this

lemma coeff_derivative_le (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) (i : ℕ) :
    ‖ι ((derivative g).coeff i)‖ ≤ 1 := by
  rw [coeff_derivative, map_mul, norm_mul]
  refine mul_le_one₀ (hg _) (norm_nonneg _) ?_
  rw [map_add, map_natCast, map_one]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_natCast_le_one _ _) (by simp))

lemma charP_residueField (p : ℕ) [Fact p.Prime] [CharP Q p] : CharP (residueRing Q) p := by
  have : CharP (stalk Q) p := RingHom.charP (stalk Q).subtype Subtype.val_injective p
  exact CharP.of_ringHom_of_ne_zero (IsLocalRing.residue (stalk Q)) p (Fact.out : p.Prime).ne_zero

theorem isPrimitive_radical (p e : ℕ) [Fact p.Prime] [CharP Q p] [CharP A p] (B C : Set Q) (hB : PrimitiveElementData ι B)
    (hC : ∀ x ∈ C, ‖x‖ ≤ 1 → ∃ c ∈ B, ‖c‖ ≤ 1 ∧ ‖x ^ p ^ e - c‖ < 1) : PrimitiveElementData ι C := by
  intro x hx g hg hxn h1 h2
  have hsep := isSeparable_residue ι g hg hxn h1 h2
  obtain ⟨c, hcB, hcn, hxc⟩ := hC x hx hxn
  have : ExpChar A p := ExpChar.prime (Fact.out : p.Prime)
  have : ExpChar Q p := ExpChar.prime (Fact.out : p.Prime)
  set gq := g.map (iterateFrobenius A p e)
  have hgq : ∀ i, ‖ι (gq.coeff i)‖ ≤ 1 := by
    intro i; simp only [gq, coeff_map, iterateFrobenius_def, map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hg i)
  have hmap : gq.map ι = (g.map ι).map (iterateFrobenius Q p e) := by
    simp only [gq, Polynomial.map_map]; congr 1; ext a; simp [iterateFrobenius_def]
  have hxq : ‖x ^ p ^ e‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hxn
  have ev1 : (gq.map ι).eval (x ^ p ^ e) = ((g.map ι).eval x) ^ p ^ e := by
    rw [hmap, Polynomial.eval_map, ← iterateFrobenius_def (R := Q) p e x,
      Polynomial.eval₂_at_apply, iterateFrobenius_def]
  have ev2 : (derivative (gq.map ι)).eval (x ^ p ^ e) = ((derivative (g.map ι)).eval x) ^ p ^ e := by
    rw [hmap, derivative_map, Polynomial.eval_map, ← iterateFrobenius_def (R := Q) p e x,
      Polynomial.eval₂_at_apply, iterateFrobenius_def]
  have hdq : ∀ i, ‖ι ((derivative gq).coeff i)‖ ≤ 1 := coeff_derivative_le ι gq hgq
  have hc1 : ‖(gq.map ι).eval c‖ < 1 := by
    refine norm_lt_one_of_norm_sub_lt_one (a := (gq.map ι).eval (x ^ p ^ e)) ?_ ?_
    · rw [ev1, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    · exact eval_congr_residue ι gq hgq hcn hxq (by rw [← norm_neg, neg_sub]; exact hxc)
  have hc2 : ‖(derivative (gq.map ι)).eval c‖ = 1 := by
    refine norm_eq_one_of_norm_sub_lt_one (a := (derivative (gq.map ι)).eval (x ^ p ^ e)) ?_ ?_
    · rw [ev2, norm_pow, h2, one_pow]
    · rw [derivative_map]
      exact eval_congr_residue ι (derivative gq) hdq hcn hxq (by rw [← norm_neg, neg_sub]; exact hxc)
  obtain ⟨a, ha⟩ := hB c hcB gq hgq hcn hc1 hc2
  have han : ‖ι a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (ι a - c) c
    rw [sub_add_cancel] at this
    exact this.trans (max_le (by rw [← norm_neg, neg_sub]; exact ha.le) hcn)
  have : CharP (residueRing Q) p := charP_residueField p
  have : ExpChar (residueRing Q) p := ExpChar.prime (Fact.out : p.Prime)
  have : ExpChar (residueFieldMap ι) p := RingHom.expChar (residueFieldMap ι).subtype Subtype.val_injective p
  have hmem := mem_of_isSeparable_pow (F := residueFieldMap ι) p (restriction x) hsep e (by
    refine ⟨⟨restriction (ι a), (mem_residueField ι).2 ⟨a, han, rfl⟩⟩, ?_⟩
    show restriction (ι a) = restriction x ^ p ^ e
    rw [← residue_pow hxn, (residue_eq_iff hxq han).2]
    have := IsUltrametricDist.norm_add_le_max (x ^ p ^ e - c) (c - ι a)
    rw [sub_add_sub_cancel] at this; exact this.trans_lt (max_lt hxc ha))
  obtain ⟨⟨θ, hθ⟩, hθx⟩ := hmem
  obtain ⟨a', ha', rfl⟩ := (mem_residueField ι).1 hθ
  exact ⟨a', (residue_eq_iff hxn ha').1 hθx.symm⟩

theorem isPrimitive_map {Q' : Type u} [NormedField Q'] [IsUltrametricDist Q'] (i : Q →+* Q')
    (hi : ∀ x, ‖i x‖ = ‖x‖) (B : Set Q) (h : PrimitiveElementData ι B) : PrimitiveElementData (i.comp ι) (i '' B) := by
  rintro _ ⟨y, hy, rfl⟩ g hg hz h1 h2
  have e1 : (g.map (i.comp ι)).eval (i y) = i ((g.map ι).eval y) := by
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have e2 : (derivative (g.map (i.comp ι))).eval (i y) = i ((derivative (g.map ι)).eval y) := by
    rw [← Polynomial.map_map, derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  simp only [RingHom.comp_apply, hi] at hg
  rw [hi] at hz
  rw [e1, hi] at h1; rw [e2, hi] at h2
  obtain ⟨c, hc⟩ := h y hy g hg hz h1 h2
  exact ⟨c, by rw [RingHom.comp_apply, ← map_sub, hi]; exact hc⟩

theorem isPrimitiveElement_of_isPrimitive (N : Set Q) (h : PrimitiveElementData ι N) : ∀ x ∈ N, ∀ g : Q[X],
    (∀ i, g.coeff i ∈ ι.fieldRange ∧ ‖g.coeff i‖ ≤ 1) → ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 →
    ‖(derivative g).eval x‖ = 1 → ∃ c ∈ ι.fieldRange, ‖x - c‖ < 1 := by
  intro x hx g hg hxn h1 h2
  have hl : g ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (hg n).1; exact ⟨a, ha⟩
  obtain ⟨g₀, rfl⟩ := Polynomial.mem_lifts _ |>.1 hl
  obtain ⟨c, hc⟩ := h x hx g₀ (fun i => by rw [← coeff_map]; exact (hg i).2) hxn h1 h2
  exact ⟨ι c, RingHom.mem_fieldRange.2 ⟨c, rfl⟩, hc⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
