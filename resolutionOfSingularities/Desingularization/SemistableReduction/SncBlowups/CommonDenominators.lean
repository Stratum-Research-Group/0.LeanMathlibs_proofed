import Desingularization.SemistableReduction.SncBlowups.RenameVariables
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem essFiniteType_of_fg_of_isFrac {A : Subalgebra k K} (hfg : A.FG) (hfr : SpansFractionField A) : Algebra.EssFiniteType k K := by
  obtain ⟨s, hs⟩ := hfg
  rw [Algebra.essFiniteType_iff]
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
  rw [hs]
  refine ⟨b, hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
  rwa [div_mul_cancel₀ a hb0]

theorem mem_ring_of_eq_top {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤) (x : K) : x ∈ η.R := hR ▸ Algebra.mem_top

def valuationSubalgebra (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) : Subalgebra k K where
  carrier := {f | η.v f ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    show η.v (a * b) ≤ 1
    rw [η.mul a (mem_ring_of_eq_top hR a) b (mem_ring_of_eq_top hR b)]
    exact mul_le_one₀ ha (η.nonneg b) hb
  add_mem' := fun {a b} ha hb => (η.add a (mem_ring_of_eq_top hR a) b (mem_ring_of_eq_top hR b)).trans (max_le ha hb)
  algebraMap_mem' := fun c => η.triv c

theorem isValuationSubring_of_ring_eq_top {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤) : IsValuationSubalgebra (valuationSubalgebra η hR) := by
  intro x
  by_cases hx : x = 0
  · subst hx
    exact Or.inl (zero_mem _)
  by_cases h : η.v x ≤ 1
  · exact Or.inl h
  · right
    show η.v x⁻¹ ≤ 1
    have h1 := η.mul x (mem_ring_of_eq_top hR x) x⁻¹ (mem_ring_of_eq_top hR _)
    rw [mul_inv_cancel₀ hx, η.one] at h1
    have h2 := η.nonneg x⁻¹
    rw [not_le] at h
    nlinarith

theorem apply_eq_one_of_isUnitIn {η : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : η.HasCenter R) {b : K} (hb : Desingularization.LogRegularModels.IsUnitIn R b) : η.v b = 1 := by
  have h1 := (hc.2 b hb.1).1
  have h2 : ¬ η.v b < 1 := fun h => ((hc.2 b hb.1).2.1 h) hb
  linarith [not_lt.1 h2]

theorem isUnitIn_of_toFun_eq_one {η : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : η.HasCenter R) {b : K} (hbR : b ∈ R) (hb : η.v b = 1) :
    Desingularization.LogRegularModels.IsUnitIn R b := by
  by_contra h
  have := ((hc.2 b hbR).2.2 h)
  linarith

theorem exists_common_denominator_adjoin (S : Subalgebra k K) (Q : K → Prop) (h1 : Q 1) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (s : Finset K) (hs : ∀ g ∈ s, ∃ c ∈ S, Q c ∧ g * c ∈ S) :
    ∃ b ∈ S, Q b ∧ ∀ f ∈ Algebra.adjoin k (s : Set K), ∃ t : ℕ, f * b ^ t ∈ S := by
  classical
  choose! c hcS hQ hgc using hs
  have hb : (∏ g ∈ s, c g) ∈ S := prod_mem fun g hg => hcS g hg
  refine ⟨∏ g ∈ s, c g, hb, Finset.prod_induction _ Q hmul h1 hQ, ?_⟩
  intro f hf
  refine Algebra.adjoin_induction (fun g hg => ?_) (fun r => ?_) (fun x y _ _ hx hy => ?_)
    (fun x y _ _ hx hy => ?_) hf
  · refine ⟨1, ?_⟩
    rw [pow_one, ← Finset.mul_prod_erase s c hg, ← mul_assoc]
    exact mul_mem (hgc g hg) (prod_mem fun g' hg' => hcS g' (Finset.mem_of_mem_erase hg'))
  · exact ⟨0, by rw [pow_zero, mul_one]; exact S.algebraMap_mem r⟩
  · obtain ⟨t1, h1⟩ := hx
    obtain ⟨t2, h2⟩ := hy
    refine ⟨t1 + t2, ?_⟩
    have e : (x + y) * (∏ g ∈ s, c g) ^ (t1 + t2) =
        x * (∏ g ∈ s, c g) ^ t1 * (∏ g ∈ s, c g) ^ t2 + y * (∏ g ∈ s, c g) ^ t2 * (∏ g ∈ s, c g) ^ t1 := by ring
    rw [e]
    exact add_mem (mul_mem h1 (pow_mem hb _)) (mul_mem h2 (pow_mem hb _))
  · obtain ⟨t1, h1⟩ := hx
    obtain ⟨t2, h2⟩ := hy
    refine ⟨t1 + t2, ?_⟩
    have e : (x * y) * (∏ g ∈ s, c g) ^ (t1 + t2) =
        (x * (∏ g ∈ s, c g) ^ t1) * (y * (∏ g ∈ s, c g) ^ t2) := by ring
    rw [e]
    exact mul_mem h1 h2

theorem exists_common_denominator_of_fg {A S : Subalgebra k K} (hA : A.FG) (Q : K → Prop) (h1 : Q 1)
    (hmul : ∀ a b, Q a → Q b → Q (a * b)) (hs : ∀ g ∈ A, ∃ c ∈ S, Q c ∧ g * c ∈ S) :
    ∃ b ∈ S, Q b ∧ ∀ f ∈ A, ∃ t : ℕ, f * b ^ t ∈ S := by
  obtain ⟨s, hs'⟩ := hA
  obtain ⟨b, hb, hQ, hf⟩ := exists_common_denominator_adjoin S Q h1 hmul s (fun g hg => hs g (hs' ▸ Algebra.subset_adjoin hg))
  exact ⟨b, hb, hQ, fun f hf' => hf f (hs'.symm ▸ hf')⟩

theorem exists_ne_zero_common_denominator {A S : Subalgebra k K} (hA : A.FG) (hS : SpansFractionField S) :
    ∃ b ∈ S, b ≠ 0 ∧ ∀ f ∈ A, ∃ t : ℕ, f * b ^ t ∈ S := by
  refine exists_common_denominator_of_fg hA (· ≠ 0) one_ne_zero (fun a b ha hb => mul_ne_zero ha hb) fun g _ => ?_
  obtain ⟨a, ha, c, hc, hc0, rfl⟩ := hS g
  exact ⟨c, hc, hc0, by rwa [div_mul_cancel₀ a hc0]⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
