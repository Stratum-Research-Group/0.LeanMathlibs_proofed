import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem pos_of_boundaryIdeal_eq_span (hI : IdealSheafProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} (hw : w ∈ F.tube F.X)
    {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.IsCentredAt R) {m : K} (hmR : m ∈ R)
    (hm : F.π R = spanIn R {m}) : 0 < w.v m := by
  rcases (w.nonneg m).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨h1, h2, -⟩ := hw
  have e := hI.gen F.var F.idl hR h1 hc.1
  rw [e, hm] at h2
  have hv0 : w.v 0 = 0 := (w.supp 0 (zero_mem _)).2 (fun hU => hU.2.1 rfl)
  have key : ∀ f ∈ Submodule.span w.R (spanIn R {m}), f ∈ w.R ∧ w.v f = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      refine ⟨mul_mem (hc.1 a.2) (hc.1 hmR), ?_⟩
      rw [show a • m = (a : K) * m from rfl, w.mul _ (hc.1 a.2) _ (hc.1 hmR), ← h, mul_zero]
    | zero => exact ⟨zero_mem _, hv0⟩
    | add x y _ _ a b =>
      refine ⟨add_mem a.1 b.1, le_antisymm ?_ (w.nonneg _)⟩
      have hxy := w.add x a.1 y b.1
      rw [a.2, b.2, max_self] at hxy
      exact hxy
    | smul r x _ a =>
      refine ⟨mul_mem r.2 a.1, ?_⟩
      rw [show r • x = (r : K) * x from rfl, w.mul _ r.2 _ a.1, a.2, mul_zero]
  have h1v := (key 1 h2).2
  rw [w.one] at h1v
  exact one_ne_zero h1v

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence
