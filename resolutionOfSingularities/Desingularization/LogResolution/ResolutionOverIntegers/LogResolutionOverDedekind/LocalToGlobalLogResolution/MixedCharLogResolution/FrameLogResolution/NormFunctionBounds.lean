import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.AdmissibleIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_point_of_eq_top (w : LocalSeminorm k K) (hw : w.R = ⊤) (y : K) : y ∈ w.R := by
  rw [hw]
  trivial

theorem toFun_zero (w : LocalSeminorm k K) (hw : w.R = ⊤) : w.v 0 = 0 :=
  (w.supp 0 (mem_point_of_eq_top w hw 0)).2 (fun h => h.2.1 rfl)

theorem toFun_pow (w : LocalSeminorm k K) (hw : w.R = ⊤) (f : K) : ∀ n : ℕ, w.v (f ^ n) = w.v f ^ n
  | 0 => by simp [w.one]
  | n + 1 => by
    rw [pow_succ, w.mul _ (mem_point_of_eq_top w hw _) _ (mem_point_of_eq_top w hw _), toFun_pow w hw f n, pow_succ]

theorem toFun_le_of_mem_span (w : LocalSeminorm k K) (hw : w.R = ⊤) {T : Subalgebra k K} (hc : w.IsCentredAt T)
    {s : Set K} {c : ℝ} (hc0 : 0 ≤ c) (hs : ∀ x ∈ s, w.v x ≤ c) :
    ∀ x ∈ Submodule.span T s, w.v x ≤ c := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero =>
    rw [toFun_zero w hw]
    exact hc0
  | add y z _ _ hy hz =>
    exact (w.add y (mem_point_of_eq_top w hw y) z (mem_point_of_eq_top w hw z)).trans (max_le hy hz)
  | smul t y _ hy =>
    show w.v ((t : K) * y) ≤ c
    rw [w.mul _ (mem_point_of_eq_top w hw _) _ (mem_point_of_eq_top w hw _)]
    have ht : w.v (t : K) ≤ 1 := (hc.2 t t.2).1
    calc w.v t * w.v y ≤ 1 * c := mul_le_mul ht hy (w.nonneg _) zero_le_one
      _ = c := one_mul c

theorem toFun_le_mul_of_mem_mul (w : LocalSeminorm k K) (hw : w.R = ⊤) {T : Subalgebra k K} (hc : w.IsCentredAt T)
    {M N : Submodule T K} {c d : ℝ} (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hM : ∀ x ∈ M, w.v x ≤ c) (hN : ∀ x ∈ N, w.v x ≤ d) : ∀ x ∈ M * N, w.v x ≤ c * d := by
  rw [Submodule.mul_eq_span_mul_set]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds.toFun_le_of_mem_span w hw hc (mul_nonneg hc0 hd0) ?_
  rintro x ⟨a, ha, b, hb, rfl⟩
  rw [w.mul _ (mem_point_of_eq_top w hw _) _ (mem_point_of_eq_top w hw _)]
  exact mul_le_mul (hM a ha) (hN b hb) (w.nonneg _) hc0

theorem toFun_le_one_of_mem_one (w : LocalSeminorm k K) {T : Subalgebra k K} (hc : w.IsCentredAt T) :
    ∀ x ∈ (1 : Submodule T K), w.v x ≤ 1 := by
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp hx
  exact (hc.2 y y.2).1

theorem toFun_le_pow_of_mem_pow (w : LocalSeminorm k K) (hw : w.R = ⊤) {T : Subalgebra k K} (hc : w.IsCentredAt T)
    {M : Submodule T K} {c : ℝ} (hc0 : 0 ≤ c) (hM : ∀ x ∈ M, w.v x ≤ c) :
    ∀ n : ℕ, ∀ x ∈ M ^ n, w.v x ≤ c ^ n
  | 0 => by simpa using toFun_le_one_of_mem_one w hc
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact toFun_le_mul_of_mem_mul w hw hc (pow_nonneg hc0 n) hc0 (toFun_le_pow_of_mem_pow w hw hc hc0 hM n) hM

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds
