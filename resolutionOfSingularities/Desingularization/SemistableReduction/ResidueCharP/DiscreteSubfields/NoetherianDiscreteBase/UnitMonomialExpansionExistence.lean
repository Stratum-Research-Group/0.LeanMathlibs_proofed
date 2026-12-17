import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.UnitMonomialExpansion

open scoped BigOperators
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion

namespace MonomialHasseSystem
variable {A : Type u} [CommRing A] [IsLocalRing A] {σ : Type} [Fintype σ] [DecidableEq σ] (S : MonomialHasseSystem A σ)

private theorem exists_sum_mul_monomial_of_mem_span (P : ℤ × (σ → ℤ) → Prop) {z : A}
    (hz : z ∈ Ideal.span {x | ∃ p, P p ∧ x = S.mon p}) :
    ∃ (G : Finset (ℤ × (σ → ℤ))) (f : ℤ × (σ → ℤ) → A), (∀ p ∈ G, P p) ∧ z = ∑ p ∈ G, f p * S.mon p := by
  have hset : {x | ∃ p, P p ∧ x = S.mon p} = S.mon '' {p | P p} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  rw [hset, Ideal.span, Finsupp.mem_span_image_iff_linearCombination] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  refine ⟨c.support, c, fun p hp => ?_, ?_⟩
  · exact (Finsupp.mem_supported _ _).1 hc hp
  · rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rfl

private theorem hasUnitMonomialExpansion_succ (hA : S.HasApproxConstantLifts) (n0 j i : ℕ) (hji : j ≤ i) {x : A} (h : S.HasUnitMonomialExpansion n0 i j x) :
    S.HasUnitMonomialExpansion n0 (i + 1) j x := by
  classical
  obtain ⟨F, l, hF, hz⟩ := h
  obtain ⟨G, f, hG, hzG⟩ := S.exists_sum_mul_monomial_of_mem_span (fun p => S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ i) (by
    have := S.maximalIdeal_pow_le_span_monomial i hz
    simpa only [and_assoc] using this)
  choose l' hl'm hl'c using fun p => hA n0 (f p)
  let G' : Finset (ℤ × (σ → ℤ)) :=
    G.filter fun p => S.mon p ∉ maximalIdeal A ^ (i + 1) ∧ f p ∉ maximalIdeal A
  have hG' : ∀ p, p ∈ G' ↔ p ∈ G ∧ S.mon p ∉ maximalIdeal A ^ (i + 1) ∧ f p ∉ maximalIdeal A :=
    fun p => Finset.mem_filter
  have hdisj : Disjoint F G' := by
    rw [Finset.disjoint_left]
    intro p hpF hpG
    exact (hF p hpF).2.2.1 (hG p ((hG' p).1 hpG).1).2
  refine ⟨F ∪ G', fun p => if p ∈ F then l p else l' p, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with hpF | hpG
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hF p hpF
      simp only [if_pos hpF]
      exact ⟨h1, h2, fun hm => h3 (Ideal.pow_le_pow_right (Nat.le_succ i) hm), h4, h5⟩
    · have hpF : p ∉ F := fun hpF => Finset.disjoint_left.1 hdisj hpF hpG
      obtain ⟨hpG0, hm, hf⟩ := (hG' p).1 hpG
      simp only [if_neg hpF]
      refine ⟨(hG p hpG0).1, Ideal.pow_le_pow_right hji (hG p hpG0).2, hm, hl'c p, ?_⟩
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hl
      apply hf
      have := Ideal.add_mem _ (hl'm p) hl
      rwa [sub_add_cancel] at this
  · rw [Finset.sum_union hdisj]
    have e1 : ∑ p ∈ F, (if p ∈ F then l p else l' p) * S.mon p = ∑ p ∈ F, l p * S.mon p :=
      Finset.sum_congr rfl fun p hp => by rw [if_pos hp]
    have e2 : ∑ p ∈ G', (if p ∈ F then l p else l' p) * S.mon p = ∑ p ∈ G', l' p * S.mon p :=
      Finset.sum_congr rfl fun p hp => by
        rw [if_neg fun hpF => Finset.disjoint_left.1 hdisj hpF hp]
    have e3 : ∑ p ∈ G', l' p * S.mon p =
        ∑ p ∈ G, if (S.mon p ∉ maximalIdeal A ^ (i + 1) ∧ f p ∉ maximalIdeal A)
          then l' p * S.mon p else 0 :=
      Finset.sum_filter _ _
    rw [e1, e2, ← sub_sub, hzG, e3, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun p hp => ?_
    split_ifs with hc
    · rw [← sub_mul, pow_succ']
      exact Ideal.mul_mem_mul (hl'm p) (hG p hp).2
    · rw [sub_zero]
      by_cases hm : S.mon p ∈ maximalIdeal A ^ (i + 1)
      · exact Ideal.mul_mem_left _ _ hm
      · have hf : f p ∈ maximalIdeal A := by
          by_contra hf
          exact hc ⟨hm, hf⟩
        rw [pow_succ']
        exact Ideal.mul_mem_mul hf (hG p hp).2

end MonomialHasseSystem

theorem unitMonomialExpansionExists : UnitMonomialExpansionExists.{u} := by
  intro A _ _ σ _ _ S hA n0 j t
  induction t with
  | zero =>
    intro x hx
    exact ⟨∅, fun _ => 0, fun p hp => absurd hp (Finset.notMem_empty p), by simpa using hx⟩
  | succ t ih =>
    intro x hx
    exact S.hasUnitMonomialExpansion_succ hA n0 j (j + t) (Nat.le_add_right j t) (ih x hx)

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
