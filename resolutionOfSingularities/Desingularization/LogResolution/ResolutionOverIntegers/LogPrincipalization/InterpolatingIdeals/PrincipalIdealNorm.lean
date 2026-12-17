import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeOfChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealPow_eq_span_pow_of_eq_span_singleton {J : IdealSheaf k K} {R : Subalgebra k K} {g : K} (h : J R = spanIn R {g}) (n : ℕ) :
    idealPow J n R = spanIn R {g ^ n} := by
  unfold idealPow spanIn; rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isMonomialIdealAt_of_eq_spanIn_singleton {π J : IdealSheaf k K} {R : Subalgebra k K} {m : K} (h : J R = spanIn R {m})
    (hm : m ∈ boundaryMonoid π R) : IsMonomialIdealAt π J R := by
  unfold IsMonomialIdealAt
  have hmJ : m ∈ J R := by rw [h]; exact Submodule.subset_span (Set.mem_singleton m)
  apply Set.Subset.antisymm
  · have hsp : spanIn R {m} ⊆ spanIn R (J R ∩ boundaryMonoid π R) :=
      Submodule.span_mono (Set.singleton_subset_iff.2 ⟨hmJ, hm⟩)
    intro x hx; rw [h] at hx; exact hsp hx
  · intro x hx
    have hle : Submodule.span R (J R ∩ boundaryMonoid π R) ≤ Submodule.span R {m} :=
      Submodule.span_le.2 (fun y hy => by have h1 := hy.1; rw [h] at h1; exact h1)
    rw [h]; exact hle hx

theorem pow_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {m : K} (hm : m ∈ boundaryMonoid π R) (n : ℕ) :
    m ^ n ∈ boundaryMonoid π R := by
  refine ⟨R.pow_mem hm.1 n, pow_ne_zero n hm.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, e, he⟩ := hm.2.2 hf
  refine ⟨hfR, e * n, ?_⟩
  have he' : f ^ e ∈ Submodule.span R ({m} : Set K) := he
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 he'
  have : f ^ (e * n) = (a ^ n : R) • m ^ n := by
    rw [pow_mul, ← ha]
    change ((a : K) * m) ^ n = ((a ^ n : R) : K) * m ^ n
    rw [mul_pow]; push_cast; ring
  show f ^ (e * n) ∈ Submodule.span R ({m ^ n} : Set K)
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem localSeminorm_le_of_mem_spanIn (w : LocalSeminorm k K) {R : Subalgebra k K} (hRw : R ≤ w.R) (hR1 : ∀ a ∈ R, w.v a ≤ 1)
    {T : Set K} (hT : T ⊆ R) {c : ℝ} (hc : 0 ≤ c) (hTc : ∀ t ∈ T, w.v t ≤ c) :
    ∀ x ∈ spanIn R T, w.v x ≤ c := by
  intro x hx
  suffices h : x ∈ R ∧ w.v x ≤ c from h.2
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hT hy, hTc y hy⟩
  | zero =>
    refine ⟨R.zero_mem, ?_⟩
    have : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)
    rw [this]; exact hc
  | add y z _ _ hy hz =>
    exact ⟨R.add_mem hy.1 hz.1, (w.add y (hRw hy.1) z (hRw hz.1)).trans (max_le hy.2 hz.2)⟩
  | smul r y _ hy =>
    show (r : K) * y ∈ R ∧ w.v ((r : K) * y) ≤ c
    refine ⟨R.mul_mem r.2 hy.1, ?_⟩
    rw [w.mul _ (hRw r.2) _ (hRw hy.1)]
    calc w.v r * w.v y ≤ 1 * c := mul_le_mul (hR1 r r.2) hy.2 (w.nonneg _) zero_le_one
      _ = c := one_mul c

theorem idealNorm_eq_of_eq_spanIn_singleton [FaithfulSMul k K] {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} {w : LocalSeminorm k K} {R₀ : Subalgebra k K} {g : K}
    (hR₀ : R₀ ∈ W) (hc : w.IsCentredAt R₀) (hJ : J R₀ = spanIn R₀ {g}) (hg : g ∈ R₀) :
    idealNorm W J w = w.v g := by
  unfold idealNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨R₀, hR₀, hc, g, ?_, rfl⟩, ?_⟩
  · rw [hJ]; exact Submodule.subset_span (Set.mem_singleton g)
  rintro t ⟨R, hR, hcR, f, hf, rfl⟩
  obtain rfl := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.eq_of_isCentredAt hW hR hR₀ hcR hc
  rw [hJ] at hf
  have hf' : f ∈ Submodule.span R ({g} : Set K) := hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf'
  show w.v ((r : K) * g) ≤ w.v g
  rw [w.mul _ (hc.1 r.2) _ (hc.1 hg)]
  exact mul_le_of_le_one_left (w.nonneg g) (hc.2 r r.2).1
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
