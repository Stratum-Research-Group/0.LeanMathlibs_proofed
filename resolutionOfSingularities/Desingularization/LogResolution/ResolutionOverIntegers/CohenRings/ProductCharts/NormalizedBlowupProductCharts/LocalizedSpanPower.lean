import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UniformizerPowerHypothesis
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace BallRepresentatives.RestrictedVariables.ContractionDescent.LocalPowerMembership

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_ideal_span_of_mem_span {A : Subalgebra k K} {S : Set K} (hSA : S ⊆ A) {y : K}
    (hy : y ∈ Submodule.span A S) :
    ∃ h : y ∈ A, (⟨y, h⟩ : A) ∈ Ideal.span {a : A | (a : K) ∈ S} := by
  induction hy using Submodule.span_induction with
  | mem s hs => exact ⟨hSA hs, Ideal.subset_span hs⟩
  | zero => exact ⟨zero_mem _, by convert (Ideal.span {a : A | (a : K) ∈ S}).zero_mem⟩
  | add x y _ _ a b =>
    obtain ⟨h1, m1⟩ := a
    obtain ⟨h2, m2⟩ := b
    exact ⟨add_mem h1 h2, by convert Ideal.add_mem _ m1 m2⟩
  | smul r x _ a =>
    obtain ⟨h1, m1⟩ := a
    exact ⟨mul_mem r.2 h1, by convert Ideal.mul_mem_left _ r m1⟩

theorem coe_mem_span_of_mem_ideal_span {A : Subalgebra k K} {S : Set K} {a : A}
    (ha : a ∈ Ideal.span {a : A | (a : K) ∈ S}) : (a : K) ∈ Submodule.span A S := by
  induction ha using Submodule.span_induction with
  | mem s hs => exact Submodule.subset_span hs
  | zero => simp
  | add x y _ _ a b => simpa using Submodule.add_mem _ a b
  | smul r x _ a =>
    have := Submodule.smul_mem _ r a
    exact this

theorem exists_pow_mem_spanIn_of_forall_localizationAt {A : Subalgebra k K} {S : Set K} (hSA : S ⊆ A) {x : K} (hxA : x ∈ A)
    (h : ∀ p : Ideal A, p.IsPrime → (∀ a : A, (a : K) ∈ S → a ∈ p) →
      ∃ n : ℕ, x ^ n ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A p) S) :
    ∃ m : ℕ, x ^ m ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn A S := by
  let J : Ideal A := Ideal.span {a : A | (a : K) ∈ S}
  have hrad : (⟨x, hxA⟩ : A) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine Submodule.mem_sInf.2 fun q hq => ?_
    obtain ⟨hJq, hqp⟩ := hq
    by_contra hx
    obtain ⟨n, hn⟩ := h q hqp (fun a ha => hJq (Ideal.subset_span ha))
    obtain ⟨b, hb, hbU, hbx⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_span_iff_of_isLocalizationOf (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalizationOf_localizationAt hqp)).1 hn
    obtain ⟨hmA, hmJ⟩ := exists_mem_ideal_span_of_mem_span hSA hbx
    have hbq : (⟨b, hb⟩ : A) ∉ q := fun hbq => ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hqp ⟨b, hb⟩).1 hbq) hbU
    have e : (⟨b * x ^ n, hmA⟩ : A) = ⟨b, hb⟩ * (⟨x, hxA⟩ : A) ^ n := Subtype.ext (by simp)
    have hm := hJq hmJ
    rw [e] at hm
    rcases hqp.mem_or_mem hm with h1 | h1
    · exact hbq h1
    · exact hx (hqp.mem_of_pow_mem n h1)
  obtain ⟨m, hm⟩ := hrad
  refine ⟨m, ?_⟩
  have := coe_mem_span_of_mem_ideal_span hm
  simp only [SubmonoidClass.mk_pow] at this
  exact this

theorem pullback_subset_pullback_of_dominates {k L : Type u} [CommRing k] [Field L] [Algebra k L] {W : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k L}
    {J : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k L} {R0 R' : Subalgebra k L} (hd : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R0) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J R0 ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J R' := by
  intro f hf
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at *
  have h1 : f ∈ Submodule.span R' {f | ∃ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R0 R ∧ f ∈ J R} := by
    induction hf using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul r x _ a => exact Submodule.smul_mem _ (⟨r, hd.1 r.2⟩ : R') a
  refine Submodule.span_mono ?_ h1
  rintro g ⟨R, hR, hdR, hg⟩
  exact ⟨R, hR, ⟨le_trans hdR.1 hd.1, fun z hz => hd.2 (hdR.2 hz)⟩, hg⟩

end BallRepresentatives.RestrictedVariables.ContractionDescent.LocalPowerMembership

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
