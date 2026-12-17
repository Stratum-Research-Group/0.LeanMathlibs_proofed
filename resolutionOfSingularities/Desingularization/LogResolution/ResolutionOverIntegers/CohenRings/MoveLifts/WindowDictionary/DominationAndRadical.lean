import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RestrictionOfUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace LiftConstOnBlowupTransfer

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (A : Subalgebra k K) : Dominates A A := ⟨le_rfl, subset_rfl⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {x : K} (hx : x ∈ R) (f : K) :
    f ∈ radicalIn R {x} ↔ ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ (Ideal.span {(⟨x, hx⟩ : R)}).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    change f ^ n ∈ Submodule.span R {x} at hn
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    rw [Ideal.mem_span_singleton']
    refine ⟨c, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, SubmonoidClass.mk_pow]
    rw [← hc]; rfl
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
    change f ^ n ∈ Submodule.span R {x}
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    have h := congrArg Subtype.val hc
    simp only [Subalgebra.coe_mul, SubmonoidClass.mk_pow] at h
    rw [← h]; rfl

theorem spanIn_subset_radicalIn {S R : Subalgebra k K} (hSR : S ≤ R) {x : K} (hx : x ∈ R) {G : Set K}
    (hG : G ⊆ radicalIn R {x}) : spanIn S G ⊆ radicalIn R {x} := by
  intro f hf
  change f ∈ Submodule.span S G at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact hG hy
  | zero => exact (mem_radicalIn_singleton_iff hx 0).2 ⟨R.zero_mem, by
      have h0 : (⟨0, R.zero_mem⟩ : R) = 0 := rfl
      rw [h0]; exact Ideal.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha1, ha2⟩ := (mem_radicalIn_singleton_iff hx a).1 ha
    obtain ⟨hb1, hb2⟩ := (mem_radicalIn_singleton_iff hx b).1 hb
    exact (mem_radicalIn_singleton_iff hx _).2 ⟨R.add_mem ha1 hb1, by
      have hab : (⟨a + b, R.add_mem ha1 hb1⟩ : R) = ⟨a, ha1⟩ + ⟨b, hb1⟩ := rfl
      rw [hab]; exact Ideal.add_mem _ ha2 hb2⟩
  | smul s a _ ha =>
    obtain ⟨ha1, ha2⟩ := (mem_radicalIn_singleton_iff hx a).1 ha
    have hs : (s : K) ∈ R := hSR s.2
    have e : s • a = (s : K) * a := rfl
    rw [e]
    exact (mem_radicalIn_singleton_iff hx _).2 ⟨R.mul_mem hs ha1, by
      have hm : (⟨(s : K) * a, R.mul_mem hs ha1⟩ : R) = ⟨(s : K), hs⟩ * ⟨a, ha1⟩ := rfl
      rw [hm]; exact Ideal.mul_mem_left _ _ ha2⟩

theorem pullback_subset_of_dominates {W : PointSpace k K} {J : IdealSheaf k K} {R R' : Subalgebra k K} (d : Dominates R' R) :
    pullback W J R ⊆ pullback W J R' := by
  intro f hf
  change f ∈ Submodule.span R _ at hf
  change f ∈ Submodule.span R' _
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨T, hT, dT, hy⟩ := hy
    exact Submodule.subset_span ⟨T, hT, dominates_trans d dT, hy⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul s a _ ha =>
    have e : s • a = (⟨(s : K), d.1 s.2⟩ : R') • a := rfl
    rw [e]; exact Submodule.smul_mem _ _ ha

end

end LiftConstOnBlowupTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
