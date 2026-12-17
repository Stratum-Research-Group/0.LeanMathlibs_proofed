import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ValuativeCriterion

section
variable {P : Type u} [CommRing P] (bb : Ideal P) (f : P)

noncomputable abbrev invElement : Localization.Away f := IsLocalization.Away.invSelf f

def gradedPiece (j : ℕ) : Submodule P (Localization.Away f) where
  carrier := {x | ∃ c ∈ bb ^ j, x = algebraMap P _ c * invElement f ^ j}
  add_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c + d, add_mem hc hd, by rw [map_add, add_mul]⟩
  zero_mem' := ⟨0, zero_mem _, by rw [map_zero, zero_mul]⟩
  smul_mem' := by
    rintro a _ ⟨c, hc, rfl⟩
    exact ⟨a * c, Ideal.mul_mem_left _ a hc, by rw [Algebra.smul_def, map_mul, mul_assoc]⟩

theorem gradedPiece_mul_mem {i j : ℕ} {x y : Localization.Away f} (hx : x ∈ gradedPiece bb f i) (hy : y ∈ gradedPiece bb f j) :
    x * y ∈ gradedPiece bb f (i + j) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨c * d, ?_, ?_⟩
  · rw [pow_add]
    exact Ideal.mul_mem_mul hc hd
  · rw [map_mul, pow_add]
    ring

def blowupChartGenerators : Set (Localization.Away f) := {x | ∃ b ∈ bb, x = algebraMap P _ b * invElement f}

def blowupChart : Subalgebra P (Localization.Away f) := Algebra.adjoin P (blowupChartGenerators bb f)

def exceptionalIdeal : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) := Ideal.span {s | (s : Localization.Away f) ∈ blowupChartGenerators bb f}

theorem blowupChartGenerators_subset_gradedPiece_one : blowupChartGenerators bb f ⊆ gradedPiece bb f 1 := by
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨b, by rwa [pow_one], by rw [pow_one]⟩

theorem mul_mem_iSup_gradedPiece_add (d : ℕ) {x y : Localization.Away f} (hx : x ∈ ⨆ i, gradedPiece bb f i)
    (hy : y ∈ ⨆ j, gradedPiece bb f (j + d)) : x * y ∈ ⨆ j, gradedPiece bb f (j + d) := by
  refine Submodule.iSup_induction (gradedPiece bb f) (motive := fun x => x * y ∈ ⨆ j, gradedPiece bb f (j + d)) hx
    (fun i x hx => ?_) (by rw [zero_mul]; exact zero_mem _)
    (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  refine Submodule.iSup_induction (fun j => gradedPiece bb f (j + d))
    (motive := fun y => x * y ∈ ⨆ j, gradedPiece bb f (j + d)) hy
    (fun j y hy => ?_) (by rw [mul_zero]; exact zero_mem _)
    (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
  exact Submodule.mem_iSup_of_mem (i + j) (by rw [add_assoc]; exact gradedPiece_mul_mem bb f hx hy)

theorem mem_iSup_gradedPiece_of_mem_blowupChart {x : Localization.Away f} (hx : x ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) : x ∈ ⨆ j, gradedPiece bb f j := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.mem_iSup_of_mem 1 (blowupChartGenerators_subset_gradedPiece_one bb f hx)
  | algebraMap r =>
    exact Submodule.mem_iSup_of_mem 0
      ⟨r, by rw [pow_zero, Ideal.one_eq_top]; trivial, by rw [pow_zero, mul_one]⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => simpa using mul_mem_iSup_gradedPiece_add bb f 0 hx (by simpa using hy)

theorem mem_iSup_gradedPiece_succ_of_mem_exceptionalIdeal {s : _root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f} (hs : s ∈ exceptionalIdeal bb f) :
    (s : Localization.Away f) ∈ ⨆ j, gradedPiece bb f (j + 1) := by
  induction hs using Submodule.span_induction with
  | mem s hs => exact Submodule.mem_iSup_of_mem 0 (by rw [zero_add]; exact blowupChartGenerators_subset_gradedPiece_one bb f hs)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul a s _ hs => exact mul_mem_iSup_gradedPiece_add bb f 1 (mem_iSup_gradedPiece_of_mem_blowupChart bb f a.2) hs

theorem mem_integralClosure_of_one_mem_iSup (h : (1 : Localization.Away f) ∈ ⨆ j, gradedPiece bb f (j + 1)) :
    f ∈ integralClosureOfIdeal bb := by
  classical
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 h
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hs
  have hc : ∀ i, ∃ c ∈ bb ^ (i + 1),
      (μ i : Localization.Away f) = algebraMap P _ c * invElement f ^ (i + 1) :=
    fun i => (μ i).2
  choose c hcm hce using hc
  set N := s.sup id + 1 with hNdef
  have hN : ∀ i ∈ s, i + 1 ≤ N := fun i hi => Nat.succ_le_succ (Finset.le_sup (f := id) hi)
  have hfu : algebraMap P (Localization.Away f) f * invElement f = 1 := IsLocalization.Away.mul_invSelf f
  have key : algebraMap P (Localization.Away f) (f ^ N - ∑ i ∈ s, c i * f ^ (N - (i + 1))) = 0 := by
    have e1 : (1 : Localization.Away f) = ∑ i ∈ s, algebraMap P _ (c i) * invElement f ^ (i + 1) := by
      rw [← hμ]; exact Finset.sum_congr rfl fun i _ => hce i
    rw [map_sub, map_sum, map_pow, ← mul_one (algebraMap P _ f ^ N), e1, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_mul, map_pow, show algebraMap P (Localization.Away f) f ^ N =
      algebraMap P _ f ^ (N - (i + 1)) * algebraMap P _ f ^ (i + 1) by
        rw [← pow_add, Nat.sub_add_cancel (hN i hi)]]
    have : algebraMap P (Localization.Away f) f ^ (i + 1) * invElement f ^ (i + 1) = 1 := by
      rw [← mul_pow, hfu, one_pow]
    linear_combination (algebraMap P _ f ^ (N - (i + 1)) * algebraMap P _ (c i)) * this
  obtain ⟨⟨_, M, rfl⟩, hM⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) _).1 key
  change f ^ M * _ = 0 at hM
  have hsub : s ⊆ Finset.range (M + N + 1) := fun i hi =>
    Finset.mem_range.2 (by have := hN i hi; omega)
  refine ⟨M + N + 1, fun j => if 0 < j ∧ j - 1 ∈ s then -c (j - 1) else 0, by omega,
    fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · have := hcm (j - 1)
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hj.1)] at this
      exact neg_mem this
    · exact zero_mem _
  · set n := M + N + 1 with hn
    have e2 : ∑ t ∈ Finset.range n,
        (if 0 < n - t ∧ n - t - 1 ∈ s then -c (n - t - 1) else 0) * f ^ t
        = -∑ i ∈ s, c i * f ^ (n - 1 - i) := by
      rw [← Finset.sum_range_reflect
        (fun t => (if 0 < n - t ∧ n - t - 1 ∈ s then -c (n - t - 1) else 0) * f ^ t) n]
      rw [Finset.sum_congr rfl (g := fun i => if i ∈ s then -(c i * f ^ (n - 1 - i)) else 0) ?_]
      · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Finset.sum_neg_distrib]
      · intro t ht
        have ht' := Finset.mem_range.1 ht
        have e : n - (n - 1 - t) = t + 1 := by omega
        rw [e, Nat.add_sub_cancel]
        simp only [Nat.succ_pos, true_and]
        split_ifs <;> ring
    rw [e2]
    have e3 : ∑ i ∈ s, c i * f ^ (n - 1 - i) =
        f ^ (M + 1) * ∑ i ∈ s, c i * f ^ (N - (i + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hN i hi
      rw [show n - 1 - i = (M + 1) + (N - (i + 1)) by omega, pow_add]
      ring
    rw [e3, show f ^ n = f ^ (M + 1) * f ^ N by rw [← pow_add]; congr 1; omega]
    linear_combination f * hM

theorem exceptionalIdeal_ne_top (hf : f ∉ integralClosureOfIdeal bb) : exceptionalIdeal bb f ≠ ⊤ := by
  intro h
  have := mem_iSup_gradedPiece_succ_of_mem_exceptionalIdeal bb f (s := 1) (by rw [h]; trivial)
  rw [OneMemClass.coe_one] at this
  exact hf (mem_integralClosure_of_one_mem_iSup bb f this)

theorem div_mem_blowupChart {b : P} (hb : b ∈ bb) : algebraMap P _ b * invElement f ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f :=
  Algebra.subset_adjoin ⟨b, hb, rfl⟩

theorem div_mul_eq_algebraMap {b : P} (hb : b ∈ bb) :
    (⟨_, div_mem_blowupChart bb f hb⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) * algebraMap P (_root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) f =
      algebraMap P (_root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) b := by
  apply Subtype.ext
  change algebraMap P (Localization.Away f) b * invElement f * algebraMap P _ f = algebraMap P _ b
  rw [mul_assoc, mul_comm (invElement f), IsLocalization.Away.mul_invSelf, mul_one]

theorem div_mem_exceptionalIdeal {b : P} (hb : b ∈ bb) : (⟨_, div_mem_blowupChart bb f hb⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) ∈ exceptionalIdeal bb f :=
  Ideal.subset_span ⟨b, hb, rfl⟩

theorem algebraMap_mem_nonZeroDivisors_blowupChart {T : P} (hT : T ∈ nonZeroDivisors P) :
    algebraMap P (_root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) T ∈ nonZeroDivisors (_root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) := by
  have h : algebraMap P (Localization.Away f) T ∈ nonZeroDivisors (Localization.Away f) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers f) (Localization.Away f) hT
  rw [mem_nonZeroDivisors_iff] at h ⊢
  exact ⟨fun x hx => Subtype.ext (h.1 x (congrArg Subtype.val hx)),
    fun x hx => Subtype.ext (h.2 x (congrArg Subtype.val hx))⟩

theorem finiteType_blowupChart {k : Type u} [Field k] [Algebra k P] (hP : Algebra.FiniteType k P)
    (hbb : bb.FG) : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) := by
  classical
  obtain ⟨G, hG⟩ := hbb
  have hPS : Algebra.FiniteType P (_root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f) := by
    rw [← Subalgebra.fg_iff_finiteType]
    refine ⟨G.image fun b => algebraMap P (Localization.Away f) b * invElement f, le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨b, hG ▸ Ideal.subset_span hb, rfl⟩
    · rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart, Algebra.adjoin_le_iff]
      rintro _ ⟨b, hb, rfl⟩
      rw [← hG] at hb
      induction hb using Submodule.span_induction with
      | mem x hx => exact Algebra.subset_adjoin (by rw [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
      | zero => rw [map_zero, zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]
        exact Subalgebra.smul_mem _ hx a
  exact Algebra.FiniteType.trans hP hPS

end

end ValuativeCriterion
end Desingularization.FunctorialResolution.FormalTubes
