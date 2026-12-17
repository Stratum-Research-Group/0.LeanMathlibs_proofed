import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.Normalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Submodule
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_boundaryMonoid_of_span_eq_span_singleton (hIs : IdealSheafProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {J : IdealSheaf k K} (hJc : IsCosupportedIn F.X J (pullback F.X F.π))
    {R₀ R : Subalgebra k K} (h0 : R₀ ∈ F.X) (hl : IsLocalSubalgebra R) (d : Dominates R R₀) {g : K} (g0 : g ≠ 0) (gR : g ∈ R)
    (hg : span R (J R₀) = span R {g}) : g ∈ boundaryMonoid (pullback F.X F.π) R := by
  refine ⟨gR, g0, ?_⟩
  rw [hIs.pull_at F.var h0 hl d]
  refine PrincipalAtCenter.spanIn_subset_radical_of_subset gR fun f hf => ?_
  obtain ⟨fR, n, hn⟩ := hJc R₀ h0 (by rw [hIs.pull_self F.var F.idl h0]; exact hf)
  refine ⟨d.1 fR, n, ?_⟩
  have := mem_spanIn_of_le d.1 hn
  show f ^ n ∈ (span R {g} : Set K)
  rw [← hg]; exact this

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (h : m ∈ boundaryMonoid π R) (h' : m' ∈ boundaryMonoid π R) :
    m * m' ∈ boundaryMonoid π R := by
  refine ⟨mul_mem h.1 h'.1, mul_ne_zero h.2.1 h'.2.1, fun f hf => ?_⟩
  obtain ⟨fR, a, ha⟩ := h.2.2 hf
  obtain ⟨-, b, hb⟩ := h'.2.2 hf
  obtain ⟨s, hs⟩ := mem_span_singleton.1 ha
  obtain ⟨t, ht⟩ := mem_span_singleton.1 hb
  refine ⟨fR, a + b, mem_span_singleton.2 ⟨s * t, ?_⟩⟩
  have e1 : (s : K) * m = f ^ a := hs
  have e2 : (t : K) * m' = f ^ b := ht
  show ((s * t : R) : K) * (m * m') = f ^ (a + b)
  rw [pow_add, ← e1, ← e2]; push_cast; ring

theorem pow_succ_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {m : K} (h : m ∈ boundaryMonoid π R) : ∀ n : ℕ, m ^ (n + 1) ∈ boundaryMonoid π R
  | 0 => by rw [zero_add, pow_one]; exact h
  | n + 1 => by rw [pow_succ]; exact mul_mem_boundaryMonoid (pow_succ_mem_boundaryMonoid h n) h

theorem span_singleton_pow {R : Subalgebra k K} (g : K) (n : ℕ) : span R {g} ^ n = span R {g ^ n} := by
  rw [span_pow, Set.singleton_pow]

theorem span_singleton_mul_span_singleton {R : Subalgebra k K} (g g' : K) : span R {g} * span R {g'} = span R {g * g'} := by
  rw [span_mul_span, Set.singleton_mul_singleton]

theorem exists_span_eq_span_singleton_of_isPrincipalAt (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) {w : LocalSeminorm k K} {R₀ R : Subalgebra k K} (h0 : R₀ ∈ X) (c0 : w.IsCentredAt R₀) (c : w.IsCentredAt R)
    (d : Dominates R R₀) (hpos : 0 < idealNorm X J w) (hp : IsPrincipalAt (pullback X J) R) :
    ∃ g, g ≠ 0 ∧ g ∈ R ∧ span R (J R₀) = span R {g} := by
  obtain ⟨g, hg⟩ := hp
  rw [hIs.pull_at hX h0 (hP.cen_loc c) d] at hg
  have e : span R (J R₀) = span R {g} := SetLike.coe_injective hg
  obtain ⟨sJ, ⟨f, hf, ef⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP hX hJ h0 c0
  have gR : g ∈ R := mem_of_mem_span_of_subset (fun x hx => d.1 (sJ hx)) g (by rw [e]; exact mem_span_singleton_self g)
  refine ⟨g, fun g0 => ?_, gR, e⟩
  have : f ∈ span R {g} := by rw [← e]; exact subset_span hf
  rw [g0, span_singleton_eq_bot.2 rfl, mem_bot] at this
  rw [ef, this, toFun_zero_of_isCentredAt c0] at hpos; exact lt_irrefl 0 hpos
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
