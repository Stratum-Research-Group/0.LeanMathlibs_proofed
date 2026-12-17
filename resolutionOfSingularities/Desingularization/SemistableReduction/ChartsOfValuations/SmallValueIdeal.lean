import Desingularization.SemistableReduction.ChartsOfValuations.MonicStandardPresentation
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.StandardCoordinates
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {r c s : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} {W : Fin s → Ω} {R : Subalgebra k Ω}

theorem memIdealSpan_aeval_sub_aeval_zero (hx : ∀ i, x i ∈ R) (hy : ∀ j, y j ∈ R) (hW : ∀ l, W l ∈ R)
    (p : MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k) :
    MemIdealSpan R (Sum.elim x y) (MvPolynomial.aeval (Sum.elim x (Sum.elim y W)) p -
      MvPolynomial.aeval (Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W)) p) := by
  have hT0 : ∀ i, Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W) i ∈ R := by
    rintro (i | i | i) <;> simp [hW]
  have hT : ∀ i, Sum.elim x (Sum.elim y W) i ∈ R := by
    rintro (i | i | i) <;> simp [hx, hy, hW]
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, sub_self]; exact MemIdealSpan.zero
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have e : MvPolynomial.aeval (Sum.elim x (Sum.elim y W)) p * Sum.elim x (Sum.elim y W) i -
        MvPolynomial.aeval (Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W)) p *
          Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W) i =
        Sum.elim x (Sum.elim y W) i * (MvPolynomial.aeval (Sum.elim x (Sum.elim y W)) p -
          MvPolynomial.aeval (Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W)) p) +
        MvPolynomial.aeval (Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W)) p *
          (Sum.elim x (Sum.elim y W) i - Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W) i) := by
      ring
    rw [e]
    refine (hp.mul_left (hT i)).add (MemIdealSpan.mul_left (aeval_mem_of_forall_mem hT0 p) ?_)
    rcases i with i | i | i
    · simpa using MemIdealSpan.self (R := R) (z := Sum.elim x y) (Sum.inl i)
    · simpa using MemIdealSpan.self (R := R) (z := Sum.elim x y) (Sum.inr i)
    · simp only [Sum.elim_inr, sub_self]; exact MemIdealSpan.zero

theorem memIdealSpan_eval_map_sub_eval_map_zero (hx : ∀ i, x i ∈ R) (hy : ∀ j, y j ∈ R) (hW : ∀ l, W l ∈ R) {θ : Ω} (hθ : θ ∈ R)
    (Q : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X]) :
    MemIdealSpan R (Sum.elim x y)
      ((Q.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom).eval θ -
        (Q.map (MvPolynomial.aeval (Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W))).toRingHom).eval θ) := by
  simp only [eval_map, eval₂_eq_sum, Polynomial.sum_def, ← Finset.sum_sub_distrib]
  refine MemIdealSpan.sum _ fun n _ => ?_
  rw [← sub_mul, mul_comm]
  exact (memIdealSpan_aeval_sub_aeval_zero hx hy hW _).mul_left (pow_mem hθ n)

theorem exists_polynomial_eval_eq_of_mem_adjoin {θ : Ω} {g : Ω} (hg : g ∈ Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W))))) :
    ∃ Q : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X],
      g = (Q.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom).eval θ := by
  induction hg using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ⟨i, rfl⟩
    · exact ⟨X, by simp⟩
    · exact ⟨C (MvPolynomial.X i), by simp⟩
  | algebraMap a => exact ⟨C (MvPolynomial.C a), by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha; obtain ⟨Q, rfl⟩ := hb
    exact ⟨P + Q, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha; obtain ⟨Q, rfl⟩ := hb
    exact ⟨P * Q, by simp⟩

theorem mem_localizationAtCenterSubalgebra_of_mem_adjoin (hW : Desingularization.AlgebraicIndependentResidues k w W) {a : Ω}
    (ha : a ∈ IntermediateField.adjoin k (Set.range W)) :
    a ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range W)) := by
  rw [← IntegerSubalgebra.intermediateFieldAdjoin_algebraAdjoin, IntegerSubalgebra.mem_adjoin_iff_exists_div] at ha
  obtain ⟨g, hg, h, hh, rfl⟩ := ha
  by_cases h0 : h = 0
  · rw [h0, div_zero]; exact zero_mem _
  refine ⟨g, hg, h, hh, ?_, rfl⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hh
  obtain ⟨P, rfl⟩ := hh
  exact hW P (by rintro rfl; exact h0 (by simp))

noncomputable def aevalZeroParameters (W : Fin s → Ω) :
    MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k →ₐ[k] IntermediateField.adjoin k (Set.range W) :=
  MvPolynomial.aeval (Sum.elim 0 (Sum.elim 0 fun l => ⟨W l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩))

theorem aeval_map_aevalZeroParameters (θ : Ω) (Q : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X]) :
    aeval θ (Q.map (aevalZeroParameters (r := r) (c := c) W).toRingHom) =
      (Q.map (MvPolynomial.aeval (Sum.elim (0 : Fin r → Ω) (Sum.elim (0 : Fin c → Ω) W))).toRingHom).eval θ := by
  rw [aeval_def, eval₂_map, eval_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a; simp [aevalZeroParameters]
  · rintro (i | i | i) <;> simp [aevalZeroParameters]

theorem aeval_mem_of_subset_of_mem {F : IntermediateField k Ω} (hF : ∀ a ∈ F, a ∈ R) {θ : Ω} (hθ : θ ∈ R)
    (p : F[X]) : aeval θ p ∈ R := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun n _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hF _ (p.coeff n).2) (pow_mem hθ n)

def smallValueIdeal (F : IntermediateField k Ω) (θ : Ω) (hle : ∀ p : F[X], w (aeval θ p) ≤ 1) :
    Ideal F[X] where
  carrier := {p | w (aeval θ p) < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  smul_mem' := fun a b hb => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle a)) hb

theorem eq_one_of_eq_one_of_sub_lt_one {a b : Ω} (ha : w a = 1) (h : w (a - b) < 1) : w b = 1 := by
  have e : b = a + -(a - b) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left w (by rw [Valuation.map_neg, ha]; exact h), ha]

theorem memIdealSpan_of_valuation_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {θ : Ω}
    {G : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X]}
    (hxlt : ∀ i, w (x i) < 1) (hylt : ∀ j, w (y j) < 1) (hW : Desingularization.AlgebraicIndependentResidues k w W) (hθ1 : w θ ≤ 1)
    (hG0 : (G.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom).eval θ = 0)
    (hG1 : w ((derivative (G.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom)).eval θ) = 1)
    {f : Ω} (hf : f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W))))))
    (h1 : w f < 1) :
    MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W)))))) (Sum.elim x y) f := by
  set T := Sum.elim x (Sum.elim y W) with hTdef
  set B := Algebra.adjoin k (insert θ (Set.range T))
  set R := localizationAtCenterSubalgebra w B
  have hmemB : ∀ i, T i ∈ B := fun i => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hx : ∀ i, x i ∈ R := fun i => le_localizationAtCenterSubalgebra (w := w) _ (hmemB (Sum.inl i))
  have hy : ∀ j, y j ∈ R := fun j => le_localizationAtCenterSubalgebra (w := w) _ (hmemB (Sum.inr (Sum.inl j)))
  have hWR : ∀ l, W l ∈ R := fun l => le_localizationAtCenterSubalgebra (w := w) _ (hmemB (Sum.inr (Sum.inr l)))
  have hθR : θ ∈ R := le_localizationAtCenterSubalgebra (w := w) _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hT1 : ∀ i, w (T i) ≤ 1 := by
    rintro (i | i | i)
    · exact (hxlt i).le
    · exact (hylt i).le
    · exact (ResidueIndependence.valuation_eq_one hW i).le
  have hB1 : ∀ g ∈ B, w g ≤ 1 :=
    IntegerSubalgebra.valuation_le_one_of_mem_adjoin hw (by rintro z (rfl | ⟨i, rfl⟩); exacts [hθ1, hT1 i])
  have hR1 : ∀ g ∈ R, w g ≤ 1 := valuation_le_one_of_mem_localizationAtCenterSubalgebra hB1
  have hxylt : ∀ i, w (Sum.elim x y i) < 1 := by rintro (i | i); exacts [hxlt i, hylt i]
  have hsmall : ∀ {g}, MemIdealSpan R (Sum.elim x y) g → w g < 1 := fun hg => hg.valuation_lt_one hR1 hxylt
  set F := IntermediateField.adjoin k (Set.range W)
  have hFR : ∀ a ∈ F, a ∈ R := fun a ha =>
    localizationAtCenterSubalgebra_mono (w := w) (Algebra.adjoin_mono (by
      rintro _ ⟨l, rfl⟩; exact Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inr l), rfl⟩))
      (mem_localizationAtCenterSubalgebra_of_mem_adjoin hW ha)
  have hle : ∀ p : F[X], w (aeval θ p) ≤ 1 := fun p => hR1 _ (aeval_mem_of_subset_of_mem hFR hθR p)
  let I := smallValueIdeal F θ hle
  have hmemI : ∀ {p : F[X]}, p ∈ I ↔ w (aeval θ p) < 1 := Iff.rfl
  set ψ0 := (aevalZeroParameters (k := k) (r := r) (c := c) W).toRingHom
  have hd : ∀ Q : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X], MemIdealSpan R (Sum.elim x y)
      ((Q.map (MvPolynomial.aeval T).toRingHom).eval θ - aeval θ (Q.map ψ0)) := fun Q => by
    rw [aeval_map_aevalZeroParameters]; exact memIdealSpan_eval_map_sub_eval_map_zero hx hy hWR hθR Q
  have hG0in : MemIdealSpan R (Sum.elim x y) (aeval θ (G.map ψ0)) := by
    have := MemIdealSpan.zero.sub (hd G); rwa [hG0, sub_sub_cancel] at this
  have hG0I : G.map ψ0 ∈ I := hmemI.mpr (hsmall hG0in)
  have hG1' := hG1; rw [derivative_map] at hG1'
  have hG0' : w (aeval θ (derivative (G.map ψ0))) = 1 := by
    rw [derivative_map]; exact eq_one_of_eq_one_of_sub_lt_one hG1' (hsmall (hd _))
  obtain ⟨g2, hg2⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hG0I
  set g1 := Submodule.IsPrincipal.generator I
  have hg1I : g1 ∈ I := Submodule.IsPrincipal.generator_mem I
  have hg2u : w (aeval θ g2) = 1 := by
    rw [hg2, derivative_mul, map_add, map_mul, map_mul] at hG0'
    have hlt : w (aeval θ g1 * aeval θ (derivative g2)) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hg1I
    have h2 := eq_one_of_eq_one_of_sub_lt_one hG0' (by rw [add_sub_cancel_left]; exact hlt)
    rw [mul_comm] at h2
    exact eq_one_of_mul_eq_one_of_le_one h2 (hle _) (hle _)
  have hg2ne : aeval θ g2 ≠ 0 := fun h => by rw [h, map_zero] at hg2u; exact zero_ne_one hg2u
  have hg1 : MemIdealSpan R (Sum.elim x y) (aeval θ g1) := by
    have e : aeval θ g1 = (aeval θ g2)⁻¹ * aeval θ (G.map ψ0) := by
      rw [hg2, map_mul]; field_simp
    rw [e]
    exact hG0in.mul_left (inv_mem_localizationAtCenterSubalgebra (aeval_mem_of_subset_of_mem hFR hθR g2) hg2u)
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
  have hglt : w g < 1 := by
    have : g = g / h * h := by field_simp
    rw [this, map_mul, hh1, mul_one]; exact h1
  obtain ⟨Q, rfl⟩ := exists_polynomial_eval_eq_of_mem_adjoin hg
  have hg0 : w (aeval θ (Q.map ψ0)) < 1 := by
    have e : aeval θ (Q.map ψ0) = (Q.map (MvPolynomial.aeval T).toRingHom).eval θ -
        ((Q.map (MvPolynomial.aeval T).toRingHom).eval θ - aeval θ (Q.map ψ0)) := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hglt (hsmall (hd Q)))
  obtain ⟨q, hq⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (hmemI.mpr hg0)
  have hQ0 : MemIdealSpan R (Sum.elim x y) (aeval θ (Q.map ψ0)) := by
    rw [hq, map_mul, mul_comm]; exact hg1.mul_left (aeval_mem_of_subset_of_mem hFR hθR q)
  have hgin : MemIdealSpan R (Sum.elim x y) ((Q.map (MvPolynomial.aeval T).toRingHom).eval θ) := by
    have := hQ0.add (hd Q); rwa [add_sub_cancel] at this
  rw [div_eq_inv_mul]
  exact hgin.mul_left (inv_mem_localizationAtCenterSubalgebra (le_localizationAtCenterSubalgebra (w := w) _ hh) hh1)

end Desingularization.SemistableReduction.Charts.StandardCoordinates
