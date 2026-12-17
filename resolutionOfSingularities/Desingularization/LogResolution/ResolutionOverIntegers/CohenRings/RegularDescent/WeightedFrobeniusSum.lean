import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusSumApproximation
universe u

open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace FrobeniusSumApproximation

variable {A : Type*} [CommRing A]

def weight (p : ℕ) {e m : ℕ} (s : Fin e → A) (t : Fin m → A) (i : (Fin e → Fin p) × (Fin m → Fin p)) : A :=
  NilpotentLifting.monomial s i.1 * NilpotentLifting.monomial t i.2

theorem ncard_range_le {m : ℕ} (t : Fin m → A) : (Set.range t).ncard ≤ m := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

theorem span_range_eq_span_range_tail {m : ℕ} (f : Fin (m + 1) → A) (h0 : f 0 = 0) :
    Ideal.span (Set.range f) = Ideal.span (Set.range (Fin.tail f)) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => rw [h0]; exact zero_mem _
    | succ j => exact Ideal.subset_span ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j.succ, rfl⟩

theorem monomial_cons {p m : ℕ} (t : Fin (m + 1) → A) (j : Fin p) (b : Fin m → Fin p) :
    NilpotentLifting.monomial t (Fin.cons j b : Fin (m + 1) → Fin p) = t 0 ^ (j : ℕ) * NilpotentLifting.monomial (Fin.tail t) b := by
  simp [NilpotentLifting.monomial, Fin.prod_univ_succ, Fin.tail]

theorem eq_of_add_one_eq_natCast_succ {m : ℕ} (d : WithBot ℕ∞) (h : d + 1 = ((m + 1 : ℕ) : WithBot ℕ∞)) :
    d = (m : WithBot ℕ∞) := by
  induction d using WithBot.recBotCoe with
  | bot =>
    have hne : ((m + 1 : ℕ) : WithBot ℕ∞) ≠ ⊥ := WithBot.natCast_ne_bot (m + 1)
    exact absurd h.symm (by push_cast at hne ⊢; exact hne)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      have ht : (⊤ : ℕ∞) = (m + 1 : ℕ) := WithBot.coe_injective (by simpa using h)
      exact (ENat.top_ne_natCast (m + 1) ht).elim
    | coe n =>
      have h' : n + 1 = m + 1 := by exact_mod_cast h
      have : n = m := by omega
      subst this
      rfl

theorem isDomain_of_maximalIdeal_eq_span_of_ringKrullDim_eq {m : ℕ} [IsLocalRing A] [IsNoetherianRing A] (t : Fin m → A)
    (hmax : maximalIdeal A = Ideal.span (Set.range t)) (hdim : ringKrullDim A = m) : IsDomain A := by
  have : IsRegularLocalRing A := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A (by
    rw [hdim, hmax]
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
      (ncard_range_le t))
  exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain A

theorem sum_pow_mul_weight_eq_sum_cons {p e m : ℕ} (s : Fin e → A) (t : Fin (m + 1) → A)
    (c : (Fin e → Fin p) × (Fin (m + 1) → Fin p) → A) :
    ∑ i, c i ^ p * weight p s t i =
      ∑ i : (Fin e → Fin p) × (Fin m → Fin p), ∑ j : Fin p,
        c (i.1, Fin.cons j i.2) ^ p * weight p s (Fin.tail t) i * t 0 ^ (j : ℕ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin p)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, weight, monomial_cons]
  ring

theorem eq_zero_of_sum_pow_mul_weight_eq_zero (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {e : ℕ} (m : ℕ) :
    ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (red : A →+* κ) (s : Fin e → A)
      (t : Fin m → A), Function.Surjective red → RingHom.ker red = Ideal.span (Set.range t) →
      ringKrullDim A = m → IsPBasis p (fun i => red (s i)) →
      ∀ c : (Fin e → Fin p) × (Fin m → Fin p) → A, ∑ i, c i ^ p * weight p s t i = 0 → c = 0 := by
  induction m with
  | zero =>
    intro A _ _ _ red s t hsurj hker hdim hpb c hc
    have hinj : Function.Injective red := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have : a ∈ RingHom.ker red := ha
      rw [hker, Set.range_eq_empty, Ideal.span_empty] at this
      exact (Submodule.mem_bot _).mp this
    let b0 : Fin 0 → Fin p := Fin.elim0
    have hc2 : ∑ a : Fin e → Fin p, red (c (a, b0)) ^ p * ∏ i, red (s i) ^ (a i : ℕ) = 0 := by
      have h := congrArg red hc
      rw [map_zero, Fintype.sum_prod_type, map_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_eq_single b0 (fun b hb => absurd (Subsingleton.elim b b0) hb)]
      simp [weight, NilpotentLifting.monomial, map_prod]
    have hli := Fintype.linearIndependent_iff.mp hpb.1
      (fun a => ⟨red (c (a, b0)) ^ p, ⟨red (c (a, b0)), frobenius_def p _⟩⟩) (by
        rw [← hc2]
        refine Finset.sum_congr rfl fun a _ => ?_
        rfl)
    funext ⟨a, b⟩
    have hb : b = b0 := Subsingleton.elim _ _
    subst hb
    have h1 := hli a
    have h2 : red (c (a, b0)) ^ p = 0 := by
      have := congrArg Subtype.val h1
      simpa using this
    have h3 : red (c (a, b0)) = 0 := pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp h2
    have h4 : c (a, b0) = 0 := hinj (by rw [h3, map_zero])
    simpa using h4
  | succ m IH =>
    intro A _ _ _ red s t hsurj hker hdim hpb c hc
    have hmax : maximalIdeal A = Ideal.span (Set.range t) := by
      rw [← hker]
      exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective red hsurj)).symm
    haveI hdom : IsDomain A := isDomain_of_maximalIdeal_eq_span_of_ringKrullDim_eq t hmax hdim
    have hx0 : t 0 ≠ 0 := by
      intro h0
      have hle : (maximalIdeal A).spanFinrank ≤ m := by
        rw [hmax, span_range_eq_span_range_tail t h0]
        exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
          (ncard_range_le _)
      have h1 := ringKrullDim_le_spanFinrank_maximalIdeal A
      rw [hdim] at h1
      have h2 : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) := h1.trans (by exact_mod_cast hle)
      have h3 : m + 1 ≤ m := by exact_mod_cast h2
      omega
    have hxm : t 0 ∈ maximalIdeal A := by
      rw [hmax]
      exact Ideal.subset_span ⟨0, rfl⟩
    have hIt : Ideal.span {t 0} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal A).ne_top
        (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hxm))
    haveI : Nontrivial (A ⧸ Ideal.span {t 0}) := Ideal.Quotient.nontrivial_iff.mpr hIt
    haveI : IsLocalRing (A ⧸ Ideal.span {t 0}) :=
      IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have hIker : Ideal.span {t 0} ≤ RingHom.ker red := by
      rw [hker]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨0, rfl⟩)
    let redB : A ⧸ Ideal.span {t 0} →+* κ :=
      Ideal.Quotient.lift (Ideal.span {t 0}) red (fun a ha => hIker ha)
    have hsurjB : Function.Surjective redB := fun k => by
      obtain ⟨a, ha⟩ := hsurj k
      exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.lift_mk _ _ _).trans ha⟩
    have hkerB : RingHom.ker redB =
        Ideal.span (Set.range (fun j => Ideal.Quotient.mk (Ideal.span {t 0}) (Fin.tail t j))) := by
      rw [Ideal.ker_quotient_lift, hker, Ideal.map_span, ← Set.range_comp]
      exact span_range_eq_span_range_tail (Ideal.Quotient.mk (Ideal.span {t 0}) ∘ t)
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    have hdimB : ringKrullDim (A ⧸ Ideal.span {t 0}) = m := by
      have := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hx0) hxm
      rw [hdim] at this
      exact eq_of_add_one_eq_natCast_succ _ this
    have hpbB : IsPBasis p (fun i => redB (Ideal.Quotient.mk (Ideal.span {t 0}) (s i))) := by
      exact hpb
    have IHB := IH (A ⧸ Ideal.span {t 0}) redB (fun i => Ideal.Quotient.mk _ (s i))
      (fun j => Ideal.Quotient.mk _ (Fin.tail t j)) hsurjB hkerB hdimB hpbB
    have hmod : ∀ d : (Fin e → Fin p) × (Fin m → Fin p) → A,
        t 0 ∣ ∑ i, d i ^ p * weight p s (Fin.tail t) i → ∀ i, t 0 ∣ d i := by
      intro d hd i
      have h0 := IHB (fun i => Ideal.Quotient.mk _ (d i)) (by
        have : Ideal.Quotient.mk (Ideal.span {t 0}) (∑ i, d i ^ p * weight p s (Fin.tail t) i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
        simpa [map_sum, map_mul, map_pow, weight, NilpotentLifting.monomial, map_prod] using this)
      have := congrFun h0 i
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
    have hsep : ∀ y : A, (∀ k : ℕ, t 0 ^ k ∣ y) → y = 0 := by
      intro y hy
      have hinf := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {t 0}) hIt
      have : y ∈ ⨅ k : ℕ, Ideal.span {t 0} ^ k := Submodule.mem_iInf _ |>.mpr fun k => by
        rw [Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr (hy k)
      rw [hinf] at this
      exact (Submodule.mem_bot _).mp this
    have hc' := (sum_pow_mul_weight_eq_sum_cons s t c).symm.trans hc
    have hz := eq_zero_of_sum_pow_mul_pow_eq_zero p (t 0) hx0 _ hmod hsep (fun i j => c (i.1, Fin.cons j i.2)) hc'
    funext ⟨a, b⟩
    have := congrFun (congrFun hz (a, Fin.tail b)) (b 0)
    simpa [Fin.cons_self_tail] using this

end FrobeniusSumApproximation

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
