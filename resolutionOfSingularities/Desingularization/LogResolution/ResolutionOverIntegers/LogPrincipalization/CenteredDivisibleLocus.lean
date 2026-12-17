import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace NormalizationAtCenters
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_point_and_toFun_le_of_mem_spanIn (w : LocalSeminorm k K) {R : Subalgebra k K} (hR : ∀ r ∈ R, r ∈ w.R ∧ w.v r ≤ 1) {S : Set K} {c : ℝ}
    (hc : 0 ≤ c) (hS : ∀ x ∈ S, x ∈ w.R ∧ w.v x ≤ c) : ∀ x ∈ spanIn R S, x ∈ w.R ∧ w.v x ≤ c := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero =>
    refine ⟨zero_mem _, ?_⟩
    rw [(w.supp 0 (zero_mem _)).mpr (fun h => h.2.1 rfl)]
    exact hc
  | add x y _ _ hx hy =>
    exact ⟨add_mem hx.1 hy.1, (w.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    obtain ⟨h1, h2⟩ := hR r r.2
    refine ⟨mul_mem h1 hx.1, ?_⟩
    rw [w.mul _ h1 _ hx.1]
    calc w.v r * w.v x ≤ 1 * c := mul_le_mul h2 hx.2 (w.nonneg _) zero_le_one
      _ = c := one_mul c

theorem mem_point_and_toFun_le_one_of_isCentredAt {w : LocalSeminorm k K} {R : Subalgebra k K} (h : w.IsCentredAt R) : ∀ r ∈ R, r ∈ w.R ∧ w.v r ≤ 1 :=
  fun r hr => ⟨h.1 hr, (h.2 r hr).1⟩

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R R0 : Subalgebra k K} (hc : w.IsCentredAt R) (hd : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0) :
    w.IsCentredAt R0 := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    exact ((hc.2 f (hd.1 hf)).2.mp hlt) (isUnitIn_mono hd.1 hU)
  · intro hnU
    exact (hc.2 f (hd.1 hf)).2.mpr (hd.2 ⟨hf, hnU⟩).2
end
end NormalizationAtCenters

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
