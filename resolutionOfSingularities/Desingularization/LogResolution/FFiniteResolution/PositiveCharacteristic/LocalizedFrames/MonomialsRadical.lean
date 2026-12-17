import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.IteratedPullbackIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m f : K} : f ∈ spanIn R {m} ↔ ∃ r ∈ R, f = r * m := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem subset_radicalIn_of_eq_spanIn {S : Subalgebra k K} {P : Set K} {p m : K} (hP : P = spanIn S {p}) (hp : p ∈ radicalIn S {m}) :
    P ⊆ radicalIn S {m} := by
  intro f hf
  rw [hP, mem_spanIn_singleton_iff] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  obtain ⟨hpS, n, hn⟩ := hp
  rw [mem_spanIn_singleton_iff] at hn
  obtain ⟨s, hs, e⟩ := hn
  refine ⟨mul_mem hr hpS, n, mem_spanIn_singleton_iff.2 ⟨r ^ n * s, mul_mem (pow_mem hr n) hs, ?_⟩⟩
  rw [mul_pow, e]
  ring

theorem mem_monomials_of_mem_radicalIn {X : BirationalSpace k K} {π : IdealSheaf k K} {S : Subalgebra k K} {p m : K}
    (hP : pullback X π S = spanIn S {p}) (hm : m ∈ S) (h0 : m ≠ 0) (hp : p ∈ radicalIn S {m}) : m ∈ monomials (pullback X π) S :=
  ⟨hm, h0, subset_radicalIn_of_eq_spanIn hP hp⟩

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ monomials π R) (hb : b ∈ monomials π R) :
    a * b ∈ monomials π R := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, n', hn'⟩ := hb.2.2 hf
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨r', hr', e'⟩ := mem_spanIn_singleton_iff.1 hn'
  exact ⟨hfR, n + n', mem_spanIn_singleton_iff.2 ⟨r * r', mul_mem hr hr', by rw [pow_add, e, e']; ring⟩⟩

theorem pow_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {a : K} (ha : a ∈ monomials π R) :
    ∀ n : ℕ, 0 < n → a ^ n ∈ monomials π R
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simpa using ha
  | n + 2, _ => by
    rw [pow_succ]
    exact mul_mem_monomials (pow_mem_monomials ha (n + 1) (Nat.succ_pos _)) ha

theorem pullback_congr {X : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ X, I R = J R) (S : Subalgebra k K) :
    pullback X I S = pullback X J S := by
  unfold pullback
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem pullback_eq_spanIn_singleton (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} {R S : Subalgebra k K} {p : K}
    (hR : R ∈ X) (hJ : J R = spanIn R {p}) (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR : Dominates S R) : pullback X J S = spanIn S {p} := by
  rw [L.idls.pull_at hX hR hS hSR, hJ, spanIn_spanIn_of_le hSR.1]

theorem mem_pullback_of_dominates {X : BirationalSpace k K} {J : IdealSheaf k K} {R S : Subalgebra k K} (hR : R ∈ X) (hSR : Dominates S R) {f : K}
    (hf : f ∈ J R) : f ∈ pullback X J S :=
  Submodule.subset_span ⟨R, hR, hSR, hf⟩

theorem mem_monomials_of_dominates (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {R₀ R S : Subalgebra k K} {p m : K}
    (hR₀ : R₀ ∈ X) (hπ : π R₀ = spanIn R₀ {p}) (hR : BirationalSubalgebras.IsLocalSubalgebra R) (hRR₀ : Dominates R R₀) (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hSR : Dominates S R) (hm : m ∈ monomials (pullback X π) R) : m ∈ monomials (pullback X π) S := by
  have hpR : p ∈ pullback X π R := by
    rw [pullback_eq_spanIn_singleton L hX hR₀ hπ hR hRR₀]
    exact Submodule.subset_span rfl
  obtain ⟨hpRR, n, hn⟩ := hm.2.2 hpR
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_monomials_of_mem_radicalIn (pullback_eq_spanIn_singleton L hX hR₀ hπ hS (dominates_trans hSR hRR₀)) (hSR.1 hm.1) hm.2.1
    ⟨hSR.1 hpRR, n, mem_spanIn_singleton_iff.2 ⟨r, hSR.1 hr, e⟩⟩

theorem toFun_pos_of_mem_monomials (L : CommutativeAlgebraHypotheses k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} (hpp : BoundaryIdealPrincipal F) {x R₀ : Subalgebra k K} {m : K}
    (hR₀ : R₀ ∈ F.X) (hxR₀ : Dominates x R₀) (hm : m ∈ monomials (pullback F.X F.π) x) {w : SeminormPoint k K} (hw : w ∈ F.tube {x}) :
    0 < w.v m := by
  obtain ⟨hwX, h1, x', hx', hc⟩ := hw
  rw [Set.mem_singleton_iff] at hx'
  subst hx'
  obtain ⟨p, hp⟩ := hpp R₀ hR₀
  have hle : R₀ ≤ w.R := hxR₀.1.trans hc.1
  have e := L.idls.gen F.var F.idl hR₀ hwX hle
  rw [hp, spanIn_spanIn_of_le hle] at e
  rw [e, mem_spanIn_singleton_iff] at h1
  obtain ⟨r, hr, e1⟩ := h1
  have hpx : p ∈ pullback F.X F.π x' := mem_pullback_of_dominates hR₀ hxR₀ (by rw [hp]; exact Submodule.subset_span rfl)
  obtain ⟨-, n, hn⟩ := hm.2.2 hpx
  obtain ⟨s, hs, e2⟩ := mem_spanIn_singleton_iff.1 hn
  have hmw : m ∈ w.R := hc.1 hm.1
  have hu : IsUnitIn w.R m := by
    refine ⟨hmw, hm.2.1, ?_⟩
    have : m⁻¹ = r ^ n * s := by
      have h1' : (1 : K) = r ^ n * s * m := by rw [mul_assoc, ← e2, ← mul_pow, ← e1, one_pow]
      field_simp [hm.2.1]
      linear_combination h1'
    rw [this]
    exact mul_mem (pow_mem hr n) (hc.1 hs)
  rcases (w.nonneg m).lt_or_eq with h | h
  · exact h
  · exact absurd ((w.supp m hmw).1 h.symm) (not_not.2 hu)
end

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
