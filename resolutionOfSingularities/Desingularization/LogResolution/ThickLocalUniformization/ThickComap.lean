import Desingularization.LogResolution.ThickLocalUniformization.BoundedMultipliers
open scoped NNReal
universe u v
namespace Desingularization.LogResolution.ThickLocalUniformization
namespace FrobeniusComponents

section
variable {Ω : Type v} [Field Ω] {E : Subring Ω} {δ : Ω → Ω}

theorem apply_zero_of_isDerivationOn (h : IsDerivationOn E δ) : δ 0 = 0 := by
  have := h.1 0 E.zero_mem 0 E.zero_mem
  rw [add_zero] at this
  linear_combination -this

theorem apply_one_of_isDerivationOn (h : IsDerivationOn E δ) : δ 1 = 0 := by
  have := h.2 1 E.one_mem 1 E.one_mem
  rw [mul_one, one_mul] at this
  linear_combination -this

theorem apply_sum_of_isDerivationOn (h : IsDerivationOn E δ) {ι : Type} (s : Finset ι) (x : ι → Ω) (hx : ∀ i ∈ s, x i ∈ E) :
    δ (∑ i ∈ s, x i) = ∑ i ∈ s, δ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using apply_zero_of_isDerivationOn h
  | insert i s hi ih =>
    have hs := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.1 _ (hx i (Finset.mem_insert_self _ _)) _ (E.sum_mem hs), ih hs]

theorem apply_pow_succ_of_isDerivationOn (h : IsDerivationOn E δ) {x : Ω} (hx : x ∈ E) (n : ℕ) : δ (x ^ (n + 1)) = (n + 1 : ℕ) * x ^ n * δ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, h.2 _ (E.pow_mem hx _) _ hx, ih]
    push_cast
    ring

theorem mul_apply_pow_of_isDerivationOn (h : IsDerivationOn E δ) {z x c : Ω} (hx : x ∈ E) (hc : z * δ x = c * x) (n : ℕ) :
    z * δ (x ^ n) = n * c * x ^ n := by
  cases n with
  | zero => simp [apply_one_of_isDerivationOn h]
  | succ n =>
    rw [apply_pow_succ_of_isDerivationOn h hx]
    push_cast
    linear_combination ((n : Ω) + 1) * x ^ n * hc

theorem mul_apply_prod_of_isDerivationOn (h : IsDerivationOn E δ) {ι : Type} (s : Finset ι) (z : Ω) (x c : ι → Ω) (hx : ∀ i, x i ∈ E)
    (hc : ∀ i, z * δ (x i) = c i * x i) : z * δ (∏ i ∈ s, x i) = (∑ i ∈ s, c i) * ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apply_one_of_isDerivationOn h]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, h.2 _ (hx i) _ (E.prod_mem fun j _ => hx j)]
    linear_combination x i * ih + (∏ j ∈ s, x j) * hc i
end

end FrobeniusComponents
open Desingularization.LogResolution.ThickLocalUniformization.FrobeniusComponents

theorem thickComapOfPIndependentPreserved : ThickComapOfPIndependentPreserved.{u} := by
  intro p _ K₀ K _ _ _ _ v hI hT m b hb
  obtain ⟨c, hc, h⟩ := hT m _ (hI m b hb)
  refine ⟨c, hc, fun a i => ?_⟩
  have := h (fun j => algebraMap K₀ K (a j)) i
  simpa [Valuation.comap_apply, map_sum] using this

theorem thickComapOfBoundedDerivations : ThickComapOfBoundedDerivations.{u, v} := by
  intro p hp K Ω _ _ _ w D t ht R hR htR Q E hQ δ C hδ hb hdet
  classical
  have : CharP Ω p := charP_of_injective_ringHom Q.injective p
  set M : Matrix (Fin D) (Fin D) Ω := Matrix.of fun j i => δ j (Q (t i)) with hM
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet)
  refine isThick_of_boundedMultipliers_natCast ht fun i => ?_
  let d : Ω → Ω := fun x => ∑ j, M⁻¹ i j * δ j x
  have hd : IsDerivationOn E d := by
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · simp only [d, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [(hδ j).1 x hx y hy]; ring
    · simp only [d, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [(hδ j).2 x hx y hy]; ring
  have hdt : ∀ l, d (Q (t l)) = if i = l then 1 else 0 := fun l => by
    have := congrFun (congrFun hinv i) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  have hdb : ∀ x ∈ E, w (d x) ≤ (∑ j, w (M⁻¹ i j)) * C * w x := by
    intro x hx
    refine w.map_sum_le fun j _ => ?_
    rw [map_mul, mul_assoc]
    exact mul_le_mul' (Finset.single_le_sum (f := fun j => w (M⁻¹ i j)) (fun _ _ => zero_le) (Finset.mem_univ j))
      (hb j x hx)
  have htE : ∀ l, Q (t l) ∈ E := fun l => hQ _ (htR l)
  have hin : ∀ a : (Fin D → Fin p) → K, (∀ I, a I ∈ R) →
      w (Q (ofComponents p t fun I => ((I i : ℕ) : K) * a I)) ≤ w (Q (t i)) * ((∑ j, w (M⁻¹ i j)) * C) * w (Q (ofComponents p t a)) := by
    intro a ha
    have hmE : ∀ I : Fin D → Fin p, (∏ l, Q (t l) ^ (I l : ℕ)) ∈ E := fun I =>
      E.prod_mem fun l _ => E.pow_mem (htE l) _
    have haE : ∀ I, Q (a I) ^ p ∈ E := fun I => E.pow_mem (hQ _ (ha I)) _
    have hF : Q (ofComponents p t a) = ∑ I : Fin D → Fin p, (∏ l, Q (t l) ^ (I l : ℕ)) * Q (a I) ^ p := by
      simp [ofComponents, map_sum, map_prod]
    have hFE : Q (ofComponents p t a) ∈ E := hF ▸ E.sum_mem fun I _ => E.mul_mem (hmE I) (haE I)
    have e : Q (ofComponents p t fun I => ((I i : ℕ) : K) * a I) = Q (t i) * d (Q (ofComponents p t a)) := by
      rw [hF, apply_sum_of_isDerivationOn hd _ _ fun I _ => E.mul_mem (hmE I) (haE I), Finset.mul_sum]
      simp only [ofComponents, map_sum, map_mul, map_prod, map_pow, mul_pow, natCast_pow_char, map_natCast]
      refine Finset.sum_congr rfl fun I _ => ?_
      have h1 : d (Q (a I) ^ p) = 0 := by
        have := apply_pow_succ_of_isDerivationOn hd (hQ _ (ha I)) (p - 1)
        rw [Nat.sub_add_cancel hp.out.pos, CharP.cast_eq_zero] at this
        simpa using this
      have h2 := mul_apply_prod_of_isDerivationOn hd Finset.univ (Q (t i)) (fun l => Q (t l) ^ (I l : ℕ))
        (fun l => ((I l : ℕ) : Ω) * if i = l then 1 else 0) (fun l => E.pow_mem (htE l) _) fun l =>
          mul_apply_pow_of_isDerivationOn (c := if i = l then 1 else 0) hd (htE l) (by rw [hdt l]; by_cases h : i = l <;> simp [h]) _
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
      rw [hd.2 _ (hmE I) _ (haE I), h1]
      linear_combination -(Q (a I) ^ p) * h2
    rw [e, map_mul, mul_assoc]
    gcongr
    exact hdb _ hFE
  refine ⟨w (Q (t i)) * ((∑ j, w (M⁻¹ i j)) * C), fun a => ?_⟩
  choose n hn b hb' hb0 hab using fun I => hR (a I)
  let B : K := ∏ I, b I
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun I _ => hb0 I
  have hBa : ∀ I, B * a I ∈ R := fun I => by
    have : B * a I = (∏ J ∈ Finset.univ.erase I, b J) * n I := by
      have := hb0 I
      rw [hab I, show B = b I * ∏ J ∈ Finset.univ.erase I, b J from
        (Finset.mul_prod_erase _ _ (Finset.mem_univ I)).symm]
      field_simp
    rw [this]
    exact R.mul_mem (R.prod_mem fun J _ => hb' J) (hn I)
  have h := hin _ hBa
  have e1 : (fun I : Fin D → Fin p => ((I i : ℕ) : K) * (B * a I)) = fun I => B * (((I i : ℕ) : K) * a I) :=
    funext fun I => by ring
  rw [e1, ofComponents_const_mul, ofComponents_const_mul, map_mul, map_mul, map_mul, map_mul] at h
  have hpos : 0 < w (Q (B ^ p)) := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 ((map_ne_zero Q).2 (pow_ne_zero _ hB0)))
  simp only [Valuation.comap_apply]
  refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hpos
  ring

end Desingularization.LogResolution.ThickLocalUniformization
