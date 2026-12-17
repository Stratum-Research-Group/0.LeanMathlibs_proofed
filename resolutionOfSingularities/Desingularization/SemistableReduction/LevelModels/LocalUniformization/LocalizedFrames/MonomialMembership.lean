import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PullbackIdealSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_span_singleton_iff {R : Subalgebra vk.integer K} {m f : K} : f ∈ span R {m} ↔ ∃ r ∈ R, f = r * m := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem subset_radical_of_eq_span {S : Subalgebra vk.integer K} {P : Set K} {p m : K} (hP : P = span S {p}) (hp : p ∈ radical S {m}) :
    P ⊆ radical S {m} := by
  intro f hf
  rw [hP, mem_span_singleton_iff] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  obtain ⟨hpS, n, hn⟩ := hp
  rw [mem_span_singleton_iff] at hn
  obtain ⟨s, hs, e⟩ := hn
  refine ⟨mul_mem hr hpS, n, mem_span_singleton_iff.2 ⟨r ^ n * s, mul_mem (pow_mem hr n) hs, ?_⟩⟩
  rw [mul_pow, e]
  ring

theorem mem_monomials_of_mem_radical_span {X : ModelSpace vk K} {π : IdealSheaf vk K} {S : Subalgebra vk.integer K} {p m : K}
    (hP : pullback X π S = span S {p}) (hm : m ∈ S) (h0 : m ≠ 0) (hp : p ∈ radical S {m}) : m ∈ monomials (pullback X π) S :=
  ⟨hm, h0, subset_radical_of_eq_span hP hp⟩

theorem mul_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {a b : K} (ha : a ∈ monomials π R) (hb : b ∈ monomials π R) :
    a * b ∈ monomials π R := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, n', hn'⟩ := hb.2.2 hf
  obtain ⟨r, hr, e⟩ := mem_span_singleton_iff.1 hn
  obtain ⟨r', hr', e'⟩ := mem_span_singleton_iff.1 hn'
  exact ⟨hfR, n + n', mem_span_singleton_iff.2 ⟨r * r', mul_mem hr hr', by rw [pow_add, e, e']; ring⟩⟩

theorem pow_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {a : K} (ha : a ∈ monomials π R) :
    ∀ n : ℕ, 0 < n → a ^ n ∈ monomials π R
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simpa using ha
  | n + 2, _ => by
    rw [pow_succ]
    exact mul_mem_monomials (pow_mem_monomials ha (n + 1) (Nat.succ_pos _)) ha

theorem pullback_congr {X : ModelSpace vk K} {I J : IdealSheaf vk K} (h : ∀ R ∈ X, I R = J R) (S : Subalgebra vk.integer K) :
    pullback X I S = pullback X J S := by
  unfold pullback
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem pullback_eq_span_of_dominates (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} {R S : Subalgebra vk.integer K} {p : K}
    (hR : R ∈ X) (hJ : J R = span R {p}) (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hSR : Dominates S R) : pullback X J S = span S {p} := by
  rw [L.idls.pull_at hX hR hS hSR, hJ, span_span_of_le hSR.1]

theorem mem_pullback_of_dominates {X : ModelSpace vk K} {J : IdealSheaf vk K} {R S : Subalgebra vk.integer K} (hR : R ∈ X) (hSR : Dominates S R) {f : K}
    (hf : f ∈ J R) : f ∈ pullback X J S :=
  Submodule.subset_span ⟨R, hR, hSR, hf⟩

theorem mem_monomials_of_dominates (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {π : IdealSheaf vk K} {R₀ R S : Subalgebra vk.integer K} {p m : K}
    (hR₀ : R₀ ∈ X) (hπ : π R₀ = span R₀ {p}) (hR : CommutativeAlgebra.IsLocalSubalgebra R) (hRR₀ : Dominates R R₀) (hS : CommutativeAlgebra.IsLocalSubalgebra S)
    (hSR : Dominates S R) (hm : m ∈ monomials (pullback X π) R) : m ∈ monomials (pullback X π) S := by
  have hpR : p ∈ pullback X π R := by
    rw [pullback_eq_span_of_dominates L hX hR₀ hπ hR hRR₀]
    exact Submodule.subset_span rfl
  obtain ⟨hpRR, n, hn⟩ := hm.2.2 hpR
  obtain ⟨r, hr, e⟩ := mem_span_singleton_iff.1 hn
  exact mem_monomials_of_mem_radical_span (pullback_eq_span_of_dominates L hX hR₀ hπ hS (dominates_trans hSR hRR₀)) (hSR.1 hm.1) hm.2.1
    ⟨hSR.1 hpRR, n, mem_span_singleton_iff.2 ⟨r, hSR.1 hr, e⟩⟩

theorem toFun_pos_of_mem_monomials (L : AlgebraicLemmas vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} (hpp : BoundaryIdealIsPrincipal F) {x R₀ : Subalgebra vk.integer K} {m : K}
    (hR₀ : R₀ ∈ F.X) (hxR₀ : Dominates x R₀) (hm : m ∈ monomials (pullback F.X F.π) x) {w : SeminormPoint vk K} (hw : w ∈ F.tube {x}) :
    0 < w.v m := by
  obtain ⟨hwX, h1, x', hx', hc⟩ := hw
  rw [Set.mem_singleton_iff] at hx'
  subst hx'
  obtain ⟨p, hp⟩ := hpp R₀ hR₀
  have hle : R₀ ≤ w.R := hxR₀.1.trans hc.1
  have e := L.idls.gen F.var F.idl hR₀ hwX hle
  rw [hp, span_span_of_le hle] at e
  rw [e, mem_span_singleton_iff] at h1
  obtain ⟨r, hr, e1⟩ := h1
  have hpx : p ∈ pullback F.X F.π x' := mem_pullback_of_dominates hR₀ hxR₀ (by rw [hp]; exact Submodule.subset_span rfl)
  obtain ⟨-, n, hn⟩ := hm.2.2 hpx
  obtain ⟨s, hs, e2⟩ := mem_span_singleton_iff.1 hn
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

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
