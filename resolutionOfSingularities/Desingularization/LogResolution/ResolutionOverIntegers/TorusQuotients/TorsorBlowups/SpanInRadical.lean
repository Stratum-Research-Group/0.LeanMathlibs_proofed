import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LogBlowupOpenInModel
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace NumeratorDenominatorIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ r : R, (r : K) * m = x := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem add_mem_radicalIn {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radicalIn {R : Subalgebra k K} {m x : K} (r : R) (hx : x ∈ radicalIn R {m}) : (r : K) * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton.1 ha
  refine mem_spanIn_singleton.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]; push_cast; ring

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radicalIn hm ha hb
  | smul r a _ ha => exact mul_mem_radicalIn r ha

theorem spanIn_mono_subalgebra {R S : Subalgebra k K} (h : R ≤ S) (X : Set K) : spanIn R X ⊆ spanIn S X := by
  intro x hx
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : (r • a : K) = ((⟨r, h r.2⟩ : S) • a) := rfl
    rw [this]; exact Submodule.smul_mem _ _ ha

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (X : Set K) : spanIn S (spanIn R X) = spanIn S X := by
  apply le_antisymm
  · show Submodule.span S (spanIn R X) ≤ Submodule.span S X
    rw [Submodule.span_le]; exact spanIn_mono_subalgebra h X
  · exact Submodule.span_mono (Submodule.subset_span)

theorem subset_spanIn {R : Subalgebra k K} {X : Set K} : X ⊆ spanIn R X := Submodule.subset_span

theorem spanIn_spanIn (R : Subalgebra k K) (X : Set K) : spanIn R (spanIn R X) = spanIn R X := by
  unfold spanIn; simp

theorem spanIn_union_spanIn (R : Subalgebra k K) (X Y : Set K) :
    spanIn R (spanIn R X ∪ spanIn R Y) = spanIn R (X ∪ Y) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem spanIn_union_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (X Y : Set K) :
    spanIn S (spanIn R X ∪ spanIn R Y) = spanIn S (X ∪ Y) := by
  have e1 := spanIn_spanIn_of_le h X
  have e2 := spanIn_spanIn_of_le h Y
  unfold spanIn at e1 e2 ⊢
  rw [Submodule.span_union, Submodule.span_union, SetLike.coe_injective e1, SetLike.coe_injective e2]

theorem radicalIn_mono {R S : Subalgebra k K} (h : R ≤ S) {m : K} : radicalIn R {m} ⊆ radicalIn S {m} := by
  rintro x ⟨hx, n, hn⟩
  exact ⟨h hx, n, spanIn_mono_subalgebra h _ hn⟩

theorem pullback_mono {W : PointSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R ⊆ J R) (S : Subalgebra k K) :
    pullback W I S ⊆ pullback W J S := by
  unfold pullback spanIn
  apply Submodule.span_mono
  rintro f ⟨R, hR, hd, hf⟩
  exact ⟨R, hR, hd, h R hR hf⟩

theorem isMonomialIdealAt_idealAdd {π a b : IdealSheaf k K} {R : Subalgebra k K} {m₁ m₂ : K} (ha : a R = spanIn R {m₁})
    (hb : b R = spanIn R {m₂}) (h₁ : m₁ ∈ boundaryMonoid π R) (h₂ : m₂ ∈ boundaryMonoid π R) : IsMonomialIdealAt π (idealAdd a b) R := by
  have e : idealAdd a b R = spanIn R {m₁, m₂} := by
    unfold idealAdd; rw [ha, hb, spanIn_union_spanIn]; rfl
  have h₁' : m₁ ∈ idealAdd a b R ∩ boundaryMonoid π R := ⟨by rw [e]; exact subset_spanIn (by simp), h₁⟩
  have h₂' : m₂ ∈ idealAdd a b R ∩ boundaryMonoid π R := ⟨by rw [e]; exact subset_spanIn (by simp), h₂⟩
  apply le_antisymm
  · show idealAdd a b R ⊆ _
    conv_lhs => rw [e]
    have hs : ({m₁, m₂} : Set K) ⊆ idealAdd a b R ∩ boundaryMonoid π R := by
      intro x hx
      rcases hx with rfl | hx
      · exact h₁'
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact h₂'
    intro x hx
    unfold spanIn at hx ⊢
    exact Submodule.span_mono hs hx
  · show spanIn R (idealAdd a b R ∩ boundaryMonoid π R) ⊆ idealAdd a b R
    conv_rhs => rw [e]
    intro x hx
    have : spanIn R (idealAdd a b R ∩ boundaryMonoid π R) ⊆ spanIn R (idealAdd a b R) := by
      unfold spanIn; exact Submodule.span_mono Set.inter_subset_left
    have hx' := this hx
    rw [e, spanIn_spanIn] at hx'
    exact hx'

theorem isLogRegularPrincipal_of_isStrictNormalCrossingsPrincipal {π : IdealSheaf k K} {R : Subalgebra k K} (h : IsStrictNormalCrossingsPrincipal π R) : IsLogRegularPrincipal π R :=
  ⟨⟨h.1.choose⟩, h.2⟩

theorem isOpenSubspace_self (hv : VarietyProperties k) [FaithfulSMul k K] {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem isLocalSubalgebra_of_mem (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) [FaithfulSMul k K] {W : PointSpace k K} (hW : IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hv.pt hW hR
  exact (hb.spec_iff.mp hRA).1

end
end NumeratorDenominatorIdeals
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
