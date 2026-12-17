import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullPullbackDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.LiesOverBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 := by
  by_cases h : (0 : K) ∈ w.R
  · exact (w.supp 0 h).2 (fun hu => hu.2.1 rfl)
  · exact w.junk 0 h

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R R0 : Subalgebra k K} (c : w.IsCentredAt R) (d : Dominates R R0) : w.IsCentredAt R0 := by
  refine ⟨le_trans d.1 c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨d.1 hu.1, hu.2.1, d.1 hu.2.2⟩
  · intro h hu
    exact (d.2 ⟨hf, h⟩).2 hu

theorem toFun_le_of_mem_spanIn {w : LocalSeminorm k K} (hR : w.R = ⊤) {ξ : Subalgebra k K} (hc : w.IsCentredAt ξ) {S : Set K} {c : ℝ}
    (hc0 : 0 ≤ c) (hS : ∀ s ∈ S, w.v s ≤ c) {g : K} (hg : g ∈ spanIn ξ S) : w.v g ≤ c := by
  have hall : ∀ x : K, x ∈ w.R := fun x => by rw [hR]; trivial
  unfold spanIn at hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [toFun_zero]; exact hc0
  | add x y _ _ hx hy => exact (w.add x (hall x) y (hall y)).trans (max_le hx hy)
  | smul a x _ hx =>
    show w.v ((a : K) * x) ≤ c
    rw [w.mul _ (hall _) x (hall x)]
    have ha : w.v (a : K) ≤ 1 := (hc.2 a a.2).1
    calc w.v (a : K) * w.v x ≤ 1 * c := mul_le_mul ha hx (w.nonneg x) zero_le_one
      _ = c := one_mul c

theorem mul_mem_boundaryMonoid_of_isUnitIn {π : IdealSheaf k K} {ξ : Subalgebra k K} {g h c : K} (hg : g ∈ boundaryMonoid π ξ) (hcU : IsUnitIn ξ c)
    (hh : h = c * g) : h ∈ boundaryMonoid π ξ := by
  obtain ⟨hgξ, hg0, hrad⟩ := hg
  obtain ⟨hcξ, hc0, hci⟩ := hcU
  refine ⟨hh ▸ ξ.mul_mem hcξ hgξ, hh ▸ mul_ne_zero hc0 hg0, fun f hf => ?_⟩
  obtain ⟨hfξ, n, hn⟩ := hrad hf
  refine ⟨hfξ, n, ?_⟩
  unfold spanIn at hn ⊢
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine Submodule.mem_span_singleton.2 ⟨a * ⟨c⁻¹, hci⟩, ?_⟩
  rw [← ha, hh]
  show ((a : K) * c⁻¹) * (c * g) = (a : K) * g
  field_simp

theorem isOpenSubspace_self {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hWe⟩, -⟩ := hW
  have hR' := hR
  rw [hWe] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hWe]
  exact Set.subset_biUnion_of_mem hA

theorem normalizedBlowup_liesOver (W : PointSpace k K) (J : IdealSheaf k K) : StablePrincipalization.LiesOver (normalizedBlowup W J) W := by
  intro R hR
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hR
  exact ⟨R0, hR0, hd⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.LiesOverBoundary
