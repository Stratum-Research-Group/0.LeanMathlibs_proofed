import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem smul_eq_coe_mul (R : Subalgebra vk.integer K) (a : R) (x : K) : a • x = (a : K) * x := rfl

theorem subset_span (R : Subalgebra vk.integer K) (S : Set K) : S ⊆ span R S := Submodule.subset_span

theorem zero_mem_span (R : Subalgebra vk.integer K) (S : Set K) : (0 : K) ∈ span R S := Submodule.zero_mem _

theorem add_mem_span {R : Subalgebra vk.integer K} {S : Set K} {x y : K} (hx : x ∈ span R S) (hy : y ∈ span R S) :
    x + y ∈ span R S := Submodule.add_mem _ hx hy

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ span R S) :
    a * x ∈ span R S := Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

theorem span_subset_of_subset_of_closed {R : Subalgebra vk.integer K} {S T : Set K} (hS : S ⊆ T) (h0 : (0 : K) ∈ T)
    (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) (hmul : ∀ a ∈ R, ∀ x ∈ T, a * x ∈ T) : span R S ⊆ T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x hx y hy
  | smul a x _ hx => exact hmul a a.2 x hx

theorem span_subset_subalgebra_of_subset {R : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ R) : span R S ⊆ R :=
  span_subset_of_subset_of_closed hS (zero_mem R) (fun _ hx _ hy => add_mem hx hy) (fun _ ha _ hx => mul_mem ha hx)

theorem span_mono {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ T) : span R S ⊆ span R T :=
  Submodule.span_mono h

theorem span_mono_subalgebra {R R' : Subalgebra vk.integer K} {S : Set K} (h : R ≤ R') : span R S ⊆ span R' S :=
  span_subset_of_subset_of_closed (subset_span _ _) (zero_mem_span _ _) (fun _ hx _ hy => add_mem_span hx hy)
    (fun _ ha _ hx => mul_mem_span (h ha) hx)

theorem span_span_self (R : Subalgebra vk.integer K) (S : Set K) : span R (span R S) = span R S :=
  Set.Subset.antisymm (span_subset_of_subset_of_closed subset_rfl (zero_mem_span _ _) (fun _ hx _ hy => add_mem_span hx hy)
    (fun _ ha _ hx => mul_mem_span ha hx)) (subset_span _ _)

theorem span_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) : span R' (span R S) = span R' S :=
  Set.Subset.antisymm (by
      calc span R' (span R S) ⊆ span R' (span R' S) := span_mono (span_mono_subalgebra h)
        _ = _ := span_span_self _ _) (span_mono (subset_span _ _))

theorem mem_span_singleton {R : Subalgebra vk.integer K} {m x : K} : x ∈ span R {m} ↔ ∃ a ∈ R, x = a * m := by
  change x ∈ Submodule.span R {m} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩

theorem span_contraction_eq_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) :
    span R {f | f ∈ R ∧ f ∈ span R' S} = {f | f ∈ R ∧ f ∈ span R' S} :=
  Set.Subset.antisymm (span_subset_of_subset_of_closed subset_rfl ⟨zero_mem R, zero_mem_span _ _⟩
    (fun _ hx _ hy => ⟨add_mem hx.1 hy.1, add_mem_span hx.2 hy.2⟩)
    (fun _ ha _ hx => ⟨mul_mem ha hx.1, mul_mem_span (h ha) hx.2⟩)) (subset_span _ _)

theorem isUnitIn_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem pow_mem_span_of_le {R : Subalgebra vk.integer K} {S : Set K} {x : K} {n i : ℕ} (hx : x ∈ R) (hn : n ≤ i)
    (h : x ^ n ∈ span R S) : x ^ i ∈ span R S := by
  have e : x ^ i = x ^ (i - n) * x ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
  rw [e]
  exact mul_mem_span (pow_mem hx _) h

theorem span_radical {R : Subalgebra vk.integer K} {I : Set K} : span R (radical R I) = radical R I := by
  refine Set.Subset.antisymm (span_subset_of_subset_of_closed subset_rfl ⟨zero_mem R, 1, by simpa using zero_mem_span R I⟩ ?_ ?_)
    (subset_span _ _)
  · rintro x ⟨hx, n, hn⟩ y ⟨hy, m, hm⟩
    refine ⟨add_mem hx hy, n + m, ?_⟩
    rw [add_pow]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases le_or_gt n i with h | h
    · have := mul_mem_span (S := I) (mul_mem (pow_mem hy (n + m - i)) (natCast_mem R ((n + m).choose i)))
        (pow_mem_span_of_le hx h hn)
      have e : x ^ i * y ^ (n + m - i) * ((n + m).choose i : K) = y ^ (n + m - i) * ((n + m).choose i : K) * x ^ i := by ring
      rw [e]; exact this
    · have h2 : m ≤ n + m - i := by omega
      have := mul_mem_span (S := I) (mul_mem (pow_mem hx i) (natCast_mem R ((n + m).choose i)))
        (pow_mem_span_of_le hy h2 hm)
      have e : x ^ i * y ^ (n + m - i) * ((n + m).choose i : K) = x ^ i * ((n + m).choose i : K) * y ^ (n + m - i) := by ring
      rw [e]; exact this
  · rintro a ha x ⟨hx, n, hn⟩
    refine ⟨mul_mem ha hx, n, ?_⟩
    rw [mul_pow]; exact mul_mem_span (pow_mem ha n) hn

theorem radical_mono {R R' : Subalgebra vk.integer K} {I I' : Set K} (h : R ≤ R') (hI : I ⊆ span R' I') :
    radical R I ⊆ radical R' I' := by
  rintro x ⟨hx, n, hn⟩
  refine ⟨h hx, n, ?_⟩
  have h1 := span_mono_subalgebra (S := I) h hn
  have h2 : span R' I ⊆ span R' I' := by
    calc span R' I ⊆ span R' (span R' I') := span_mono hI
      _ = _ := span_span_self _ _
  exact h2 h1

theorem subset_radical {R : Subalgebra vk.integer K} {I : Set K} (hI : I ⊆ R) : I ⊆ radical R I :=
  fun x hx => ⟨hI hx, 1, by simpa using subset_span R I hx⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
