import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.BlowupModelConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Submodule
open scoped Pointwise
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem toFun_zero_of_isCentredAt {w : LocalSeminorm k K} {S} (h : w.IsCentredAt S) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem toFun_le_of_mem_span {w : LocalSeminorm k K} {S} (h : w.IsCentredAt S) {A : Set K} (hA : A ⊆ S) {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ f ∈ A, w.v f ≤ t) : ∀ f ∈ span S A, f ∈ S ∧ w.v f ≤ t := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact ⟨hA hx, hv x hx⟩
  | zero => exact ⟨zero_mem _, by rw [toFun_zero_of_isCentredAt h]; exact ht⟩
  | add x y _ _ a b => exact ⟨add_mem a.1 b.1, (w.add x (h.1 a.1) y (h.1 b.1)).trans (max_le a.2 b.2)⟩
  | smul r x _ a =>
    refine ⟨mul_mem r.2 a.1, ?_⟩
    show w.v ((r : K) * x) ≤ t
    rw [w.mul _ (h.1 r.2) _ (h.1 a.1)]
    have := (h.2 r r.2).1
    nlinarith [w.nonneg r, w.nonneg x, a.2]

theorem mem_of_mem_span {S : Subalgebra k K} {A : Set K} (hA : A ⊆ S) : ∀ f ∈ span S A, f ∈ S := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact hA hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem r.2 a

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R S} (hS : w.IsCentredAt S) (h : Dominates S R) : w.IsCentredAt R := by
  refine ⟨h.1.trans hS.1, fun f hf => ⟨(hS.2 f (h.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (h.1 hf)).2]
  exact ⟨fun a b => a ⟨h.1 hf, b.2.1, h.1 b.2.2⟩, fun a => (h.2 ⟨hf, a⟩).2⟩

theorem span_span_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) :
    span S ((span R A : Submodule R K) : Set K) = span S A := by
  apply le_antisymm _ (span_mono subset_span)
  rw [span_le]
  intro x hx
  induction hx using span_induction with
  | mem x hx => exact subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact smul_mem (span S A) ⟨r, h r.2⟩ a

theorem span_idealMul {R S : Subalgebra k K} (h : R ≤ S) (I J : IdealSheaf k K) :
    span S (idealMul I J R) = span S (I R) * span S (J R) := by
  rw [span_mul_span]
  refine (span_span_of_le h _).trans (congrArg _ ?_)
  ext x; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem span_idealAdd {R S : Subalgebra k K} (h : R ≤ S) (I J : IdealSheaf k K) :
    span S (idealAdd I J R) = span S (I R) ⊔ span S (J R) := by
  rw [← span_union]; exact span_span_of_le h _

theorem span_idealPow {R S : Subalgebra k K} (h : R ≤ S) (I : IdealSheaf k K) (n : ℕ) :
    span S (idealPow I n R) = span S (I R) ^ n := by
  unfold idealPow
  rw [span_pow, span_pow]; exact span_span_of_le h _

theorem le_localizationAt (A : Subalgebra k K) (p) : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
