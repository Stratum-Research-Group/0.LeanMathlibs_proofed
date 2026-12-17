import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.HomogeneousCorrespondentHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedResidueMap

section
variable {Rb : Type*} [CommRing Rb] {W : Type} [AddCommGroup W] (H : W → AddSubgroup Rb)

theorem pow_mem_graded (hone : (1 : Rb) ∈ H 0) (hmul : ∀ a b (x y : Rb), x ∈ H a → y ∈ H b → x * y ∈ H (a + b))
    {x : Rb} {c : W} (hx : x ∈ H c) (n : ℕ) : x ^ n ∈ H ((n : ℤ) • c) := by
  induction n with
  | zero => simpa using hone
  | succ n ih =>
    rw [pow_succ]
    have h := hmul _ _ _ _ ih hx
    have he : ((n : ℤ) • c + c) = (((n + 1 : ℕ) : ℤ) • c) := by
      push_cast
      rw [add_smul, one_smul]
    rwa [he] at h

theorem prod_pow_mem_graded (hone : (1 : Rb) ∈ H 0) (hmul : ∀ a b (x y : Rb), x ∈ H a → y ∈ H b → x * y ∈ H (a + b))
    {V : Type*} (s : Finset V) (f : V → Rb) (c : V → W) (n : V → ℕ) (hf : ∀ v, f v ∈ H (c v)) :
    (∏ v ∈ s, f v ^ n v) ∈ H (∑ v ∈ s, (n v : ℤ) • c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hone
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hmul _ _ _ _ (pow_mem_graded H hone hmul (hf a) _) ih

theorem exists_homogeneous_lift_of_mem_closure {E : Type*} [CommRing E] (I : Ideal Rb) (q : E →+* Rb ⧸ I)
    (hone : (1 : Rb) ∈ H 0) (hmul : ∀ a b (x y : Rb), x ∈ H a → y ∈ H b → x * y ∈ H (a + b))
    {V : Type*} [Fintype V] (lam : V → E) (wL : V → W)
    {S L : Type*} [AddCommGroup S] (ofS : S → E) (𝒜 : L → AddSubgroup S) (wS : L → W)
    (hlam : ∀ v, ∃ xb yb : Rb, xb ∈ H (wL v) ∧ yb ∈ H (-wL v) ∧ q (lam v) = Ideal.Quotient.mk I xb ∧
      Ideal.Quotient.mk I (xb * yb) = 1)
    (hS : ∀ l s, s ∈ 𝒜 l → ∃ z : Rb, z ∈ H (wS l) ∧ q (ofS s) = Ideal.Quotient.mk I z) (w : W) :
    ∀ x ∈ AddSubgroup.closure {x | ∃ (l : L) (s : S) (ap am : V → ℕ), s ∈ 𝒜 l ∧
      wS l + ∑ v, ((ap v : ℤ) - (am v : ℤ)) • wL v = w ∧
      x * ∏ v, lam v ^ am v = ofS s * ∏ v, lam v ^ ap v},
      ∃ xb : Rb, xb ∈ H w ∧ q x = Ideal.Quotient.mk I xb := by
  choose xb yb hxb hyb hq hinv using hlam
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, s, ap, am, hs, hw, heq⟩ := hx
    obtain ⟨z, hz, hqz⟩ := hS l s hs
    refine ⟨z * (∏ v, xb v ^ ap v) * ∏ v, yb v ^ am v, ?_, ?_⟩
    · have h1 := hmul _ _ _ _ (hmul _ _ _ _ hz (prod_pow_mem_graded H hone hmul Finset.univ xb wL ap hxb))
        (prod_pow_mem_graded H hone hmul Finset.univ yb (fun v => -wL v) am hyb)
      convert h1 using 2
      rw [← hw, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sub_smul, smul_neg, sub_eq_add_neg]
    · have h1 := congrArg q heq
      simp only [map_mul, map_prod, map_pow, hq, hqz] at h1
      have h2 : q x = q x * ∏ v, (Ideal.Quotient.mk I (xb v) * Ideal.Quotient.mk I (yb v)) ^ am v := by
        simp only [← map_mul, hinv, one_pow, Finset.prod_const_one, mul_one]
      rw [h2]
      simp only [mul_pow, Finset.prod_mul_distrib, ← mul_assoc, h1, map_mul, map_prod, map_pow]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hqa⟩ := hx
    obtain ⟨b, hb, hqb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [map_add, hqa, hqb, map_add]⟩
  | neg x _ hx =>
    obtain ⟨a, ha, hqa⟩ := hx
    exact ⟨-a, neg_mem ha, by rw [map_neg, hqa, map_neg]⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedResidueMap
