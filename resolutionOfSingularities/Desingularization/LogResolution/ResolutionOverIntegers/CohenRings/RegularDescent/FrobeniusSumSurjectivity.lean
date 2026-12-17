import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WeightedFrobeniusSum
universe u

open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace FrobeniusSumApproximation

section

variable (p : ℕ) [Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] {A : Type*} [CommRing A] [CharP A p] {e m : ℕ}

theorem exists_monomial_eq_pow_mul_and_update {m : ℕ} (t : Fin m → A) (b : Fin m → Fin p) (j : Fin m) (v : Fin p) :
    ∃ R : A, NilpotentLifting.monomial t b = t j ^ (b j : ℕ) * R ∧ NilpotentLifting.monomial t (Function.update b j v) = t j ^ (v : ℕ) * R := by
  refine ⟨∏ i ∈ Finset.univ.erase j, t i ^ (b i : ℕ), ?_, ?_⟩
  · unfold NilpotentLifting.monomial; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  · unfold NilpotentLifting.monomial
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem mul_frobeniusSum_mem_range (s : Fin e → A) (t : Fin m → A) (j : Fin m) (c : (Fin e → Fin p) × (Fin m → Fin p) → A) :
    t j * frobeniusSum p (weight p s t) c ∈ (frobeniusSum p (weight p s t)).range := by
  classical
  have hp := (Fact.out : p.Prime).pos
  rw [frobeniusSum_apply, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨a, b⟩ := i
  by_cases h : (b j : ℕ) + 1 < p
  · obtain ⟨R, hR1, hR2⟩ := exists_monomial_eq_pow_mul_and_update p t b j ⟨(b j : ℕ) + 1, h⟩
    refine ⟨Pi.single (a, Function.update b j ⟨(b j : ℕ) + 1, h⟩) (c (a, b)), ?_⟩
    rw [frobeniusSum_single]
    simp only [weight, hR1, hR2]
    ring
  · have hbj : (b j : ℕ) + 1 = p := by have := (b j).2; omega
    obtain ⟨R, hR1, hR2⟩ := exists_monomial_eq_pow_mul_and_update p t b j ⟨0, hp⟩
    refine ⟨Pi.single (a, Function.update b j ⟨0, hp⟩) (t j * c (a, b)), ?_⟩
    rw [frobeniusSum_single]
    simp only [weight, hR1, hR2]
    have key : t j ^ p = t j * t j ^ (b j : ℕ) := by rw [← pow_succ']; congr 1; omega
    rw [mul_pow, key]
    simp only [pow_zero]
    ring

theorem exists_sub_frobeniusSum_mem_ker (red : A →+* κ) (s : Fin e → A) (t : Fin m → A) (hsurj : Function.Surjective red)
    (hpb : IsPBasis p (fun i => red (s i))) (z : A) :
    ∃ d, z - frobeniusSum p (weight p s t) d ∈ RingHom.ker red := by
  classical
  have hp := (Fact.out : p.Prime).pos
  have hz : red z ∈ Submodule.span (frobenius κ p).fieldRange
      (Set.range fun a : Fin e → Fin p => ∏ i, red (s i) ^ (a i : ℕ)) := by
    rw [hpb.2]; exact Submodule.mem_top
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hz
  have hk : ∀ a, ∃ k : κ, k ^ p = (f a : κ) := fun a => by
    obtain ⟨k, hk⟩ := (f a).2
    exact ⟨k, by rw [← frobenius_def]; exact hk⟩
  choose k hk using hk
  choose d0 hd0 using fun a => hsurj (k a)
  let b0 : Fin m → Fin p := fun _ => ⟨0, hp⟩
  refine ⟨fun i => if i.2 = b0 then d0 i.1 else 0, ?_⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← hf, frobeniusSum_apply, Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single b0 (fun b hb => by simp [hb, zero_pow (Fact.out : p.Prime).ne_zero])]
  have hm0 : NilpotentLifting.monomial t b0 = 1 := by simp [NilpotentLifting.monomial, b0]
  simp only [ite_true, if_true, weight]
  rw [hm0, mul_one, map_mul, map_pow, hd0, hk]
  simp only [NilpotentLifting.monomial, map_prod, map_pow]
  rfl

theorem exists_sub_frobeniusSum_mem_pow_succ (red : A →+* κ) (s : Fin e → A) (t : Fin m → A) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = Ideal.span (Set.range t)) (hpb : IsPBasis p (fun i => red (s i))) :
    ∀ K : ℕ, ∀ z ∈ Ideal.span (Set.range t) ^ K,
      ∃ d, z - frobeniusSum p (weight p s t) d ∈ Ideal.span (Set.range t) ^ (K + 1) := by
  intro K
  induction K with
  | zero =>
    intro z _
    obtain ⟨d, hd⟩ := exists_sub_frobeniusSum_mem_ker p red s t hsurj hpb z
    exact ⟨d, by rw [zero_add, pow_one, ← hker]; exact hd⟩
  | succ K IH =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hb
      have hZ : ∀ j, ∃ d, t j * (a * g j) - frobeniusSum p (weight p s t) d ∈ Ideal.span (Set.range t) ^ (K + 1 + 1) := by
        intro j
        obtain ⟨d, hd⟩ := IH (a * g j) (Ideal.mul_mem_right _ _ ha)
        obtain ⟨d', hd'⟩ := mul_frobeniusSum_mem_range p s t j d
        refine ⟨d', ?_⟩
        have : t j * (a * g j) - frobeniusSum p (weight p s t) d' = (a * g j - frobeniusSum p (weight p s t) d) * t j := by
          rw [hd']; ring
        rw [this, pow_succ _ (K + 1)]
        exact Ideal.mul_mem_mul hd (Ideal.subset_span ⟨j, rfl⟩)
      choose d hd using hZ
      refine ⟨∑ j, d j, ?_⟩
      rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : a * (g j • t j) = t j * (a * g j) := by rw [smul_eq_mul]; ring
      rw [this]; exact hd j
    · rintro x y ⟨d1, h1⟩ ⟨d2, h2⟩
      exact ⟨d1 + d2, by rw [map_add]; convert add_mem h1 h2 using 1; ring⟩

theorem exists_sub_frobeniusSum_mem_pow (red : A →+* κ) (s : Fin e → A) (t : Fin m → A) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = Ideal.span (Set.range t)) (hpb : IsPBasis p (fun i => red (s i))) :
    ∀ K : ℕ, ∀ a : A, ∃ d, a - frobeniusSum p (weight p s t) d ∈ Ideal.span (Set.range t) ^ K := by
  intro K
  induction K with
  | zero => intro a; exact ⟨0, by simp⟩
  | succ K IH =>
    intro a
    obtain ⟨d, hd⟩ := IH a
    obtain ⟨d', hd'⟩ := exists_sub_frobeniusSum_mem_pow_succ p red s t hsurj hker hpb K _ hd
    exact ⟨d + d', by rw [map_add, ← sub_sub]; exact hd'⟩

theorem frobeniusSum_weight_surjective (red : A →+* κ) (s : Fin e → A) (t : Fin m → A) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = Ideal.span (Set.range t)) (hpb : IsPBasis p (fun i => red (s i)))
    (hpre : ∀ f : ℕ → A, (∀ k, f (k + 1) - f k ∈ Ideal.span (Set.range t) ^ k) →
      ∃ L, ∀ k, f k - L ∈ Ideal.span (Set.range t) ^ k)
    (hsep : ∀ y : A, (∀ k, y ∈ Ideal.span (Set.range t) ^ k) → y = 0) :
    Function.Surjective (frobeniusSum p (weight p s t)) := by
  have hp := (Fact.out : p.Prime).pos
  set n := Ideal.span (Set.range t) with hn
  set F := frobeniusSum p (weight p s t) with hFdef
  let J : ℕ → Ideal A := fun k => Ideal.span ((fun u => u ^ p) '' ((n ^ k : Ideal A) : Set A))
  have hJ0 : J 0 = ⊤ := (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨1, by simp, one_pow p⟩)
  have hJn : ∀ k, J k ≤ n ^ k := fun k => Ideal.span_le.mpr (by
    rintro _ ⟨u, hu, rfl⟩; exact Ideal.pow_mem_of_mem _ hu p hp)
  have hF : ∀ k (c : (Fin e → Fin p) × (Fin m → Fin p) → A), (∀ i, c i ∈ n ^ k) → F c ∈ n ^ k :=
    fun k c hc => Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hc i) p hp)
  obtain ⟨K, hK⟩ : ∃ K, n ^ K ≤ J 1 := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      exact ⟨p, Ideal.subset_span ⟨t j, by rw [pow_one]; exact Ideal.subset_span ⟨j, rfl⟩, rfl⟩⟩))
      (Submodule.fg_span (Set.finite_range t))
  have hone : ∀ a, ∃ d, a - F d ∈ J 1 := fun a => by
    obtain ⟨d, hd⟩ := exists_sub_frobeniusSum_mem_pow p red s t hsurj hker hpb K a
    exact ⟨d, hK hd⟩
  have hjmul : ∀ k, ∀ u ∈ n ^ k, ∀ y ∈ J 1, u ^ p * y ∈ J (k + 1) := by
    intro k u hu y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      rw [← mul_pow]
      refine Ideal.subset_span ⟨u * v, ?_, rfl⟩
      rw [pow_succ]
      exact Ideal.mul_mem_mul hu (by simpa using hv)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
  have hstep : ∀ k z, z ∈ J k → ∃ c : (Fin e → Fin p) × (Fin m → Fin p) → A,
      (∀ i, c i ∈ n ^ k) ∧ z - F c ∈ J (k + 1) := by
    intro k z hz
    suffices H : ∀ a, ∃ c : (Fin e → Fin p) × (Fin m → Fin p) → A, (∀ i, c i ∈ n ^ k) ∧ a * z - F c ∈ J (k + 1) by
      simpa using H 1
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      intro a
      obtain ⟨d, hd⟩ := hone a
      refine ⟨fun i => u * d i, fun i => Ideal.mul_mem_right _ _ hu, ?_⟩
      rw [hFdef, frobeniusSum_const_mul, ← hFdef]
      have : a * u ^ p - u ^ p * F d = u ^ p * (a - F d) := by ring
      rw [this]; exact hjmul k u hu _ hd
    | zero => intro a; exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      intro a
      obtain ⟨c1, hc1, h1⟩ := hx a
      obtain ⟨c2, hc2, h2⟩ := hy a
      exact ⟨c1 + c2, fun i => add_mem (hc1 i) (hc2 i), by rw [map_add]; convert add_mem h1 h2 using 1; ring⟩
    | smul b x _ hx =>
      intro a
      obtain ⟨c, hc, h⟩ := hx (a * b)
      exact ⟨c, hc, by rw [smul_eq_mul, ← mul_assoc]; exact h⟩
  exact surjective_of_approx_step F n J hJ0 hJn hF hstep hpre hsep

end

end FrobeniusSumApproximation

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
