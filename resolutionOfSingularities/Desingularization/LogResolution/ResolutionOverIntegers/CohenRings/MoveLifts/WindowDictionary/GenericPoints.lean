import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation (subalgebraPiece subalgebraGradedAlgebra isHomogeneous_of_mem_minimalPrimes)

universe u

namespace ComponentAdjacency

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.localizationAt_le_of_le {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q := by
  apply Algebra.adjoin_mono
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨b, fun hq => hb (h hq), rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.exists_finite_generic_points (hb : ChartAxioms k) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {S : Set K} (hSA : S ⊆ A)
    {π : IdealSheaf k K} (hπ : ∀ R ∈ spec A, π R = spanIn R S) {V : PointSpace k K} (hAV : spec A ⊆ V) :
    ∃ E : Set (Subalgebra k K), E.Finite ∧ ∀ R ∈ spec A, (R ∈ V ∧ (1 : K) ∉ π R) →
      ∃ η ∈ E, (η ∈ V ∧ (1 : K) ∉ π η) ∧ R ≤ η := by
  have : IsNoetherianRing A := (hb.chart hA).1
  refine ⟨(fun q => localizationAt A q) '' (spanIdeal A S).minimalPrimes,
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A (spanIdeal A S)).image _, ?_⟩
  rintro R ⟨p, hp, rfl⟩ hZ
  have hIp := (localizationAt_mem_zeroLocus_iff_ideal_le hb hA hSA hπ hAV hp).1 hZ
  have := hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hIp
  exact ⟨localizationAt A q, ⟨q, hq, rfl⟩, (localizationAt_mem_zeroLocus_iff_ideal_le hb hA hSA hπ hAV hq.1.1).2 hq.1.2, localizationAt_le_of_le hqp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.exists_homogeneous_isUnit_neighborhood_subset (hb : ChartAxioms k) {j : ℕ} (G : TorusGrading k K j) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hAi : G.IsHomogeneous A) {S : Set K} (hSA : S ⊆ A) (hSh : ∀ f ∈ S, IsHomogeneous G f) {π : IdealSheaf k K}
    (hπ : ∀ R ∈ spec A, π R = spanIn R S) {V : PointSpace k K} (hAV : spec A ⊆ V) (C : PointSpace k K)
    (hC : ∀ R ∈ C, ∀ R', (R' ∈ V ∧ (1 : K) ∉ π R') → (R ≤ R' ∨ R' ≤ R) → R' ∈ C)
    {R : Subalgebra k K} (hR : R ∈ spec A) (hRC : (R ∈ V ∧ (1 : K) ∉ π R) → R ∈ C) :
    ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ ∀ R' ∈ spec A, IsUnitIn R' f → (R' ∈ V ∧ (1 : K) ∉ π R') → R' ∈ C := by
  classical
  have : IsNoetherianRing A := (hb.chart hA).1
  obtain ⟨p, hp, rfl⟩ := hR
  have hM := Ideal.finite_minimalPrimes_of_isNoetherianRing A (spanIdeal A S)
  let B : Set (Ideal A) := {q | q ∈ (spanIdeal A S).minimalPrimes ∧ localizationAt A q ∉ C}
  have hB : B.Finite := hM.subset (fun q hq => hq.1)
  have hg : ∀ q ∈ B, ∃ g : A, g ∈ q ∧ g ∉ p ∧ IsHomogeneous G (g : K) := by
    rintro q ⟨hq, hqC⟩
    refine exists_homogeneous_mem_not_mem_of_isHomogeneous G hAi ?_ ?_
    · let := subalgebraGradedAlgebra G A hAi
      exact isHomogeneous_of_mem_minimalPrimes (subalgebraPiece G A) (isHomogeneous_ideal_span_of_homogeneous G hAi hSh) hq
    · intro hqp
      have hIp : spanIdeal A S ≤ p := hq.1.2.trans hqp
      have hRC' := hRC ((localizationAt_mem_zeroLocus_iff_ideal_le hb hA hSA hπ hAV hp).2 hIp)
      exact hqC (hC _ hRC' _ ((localizationAt_mem_zeroLocus_iff_ideal_le hb hA hSA hπ hAV hq.1.1).2 hq.1.2) (Or.inl (localizationAt_le_of_le hqp)))
  choose! g hgq hgp hgh using hg
  let f : A := ∏ q ∈ hB.toFinset, g q
  refine ⟨(f : K), f.2, ?_, ?_, ?_⟩
  · have e : (f : K) = ∏ q ∈ hB.toFinset, (g q : K) := by simp [f]
    rw [e]
    exact Finset.prod_induction _ (fun x : K => ∃ l, x ∈ G.pc l)
      (fun a b ⟨l, ha⟩ ⟨l', hb'⟩ => ⟨l + l', G.mul l l' a b ha hb'⟩) ⟨0, G.one⟩
      (fun q hq => hgh q (hB.mem_toFinset.1 hq))
  · rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hp f]
    intro hfp
    have := hp
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_mem_iff).1 hfp
    exact hgp q (hB.mem_toFinset.1 hq) hqp
  · rintro R' ⟨p', hp', rfl⟩ hu hZ'
    have hfp' : f ∉ p' := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hp' f).1 hu
    have hIp' : spanIdeal A S ≤ p' := (localizationAt_mem_zeroLocus_iff_ideal_le hb hA hSA hπ hAV hp').1 hZ'
    have := hp'
    obtain ⟨q, hq, hqp'⟩ := Ideal.exists_minimalPrimes_le hIp'
    by_contra hR'C
    have hqC : localizationAt A q ∉ C := fun hηC => hR'C (hC _ hηC _ hZ' (Or.inr (localizationAt_le_of_le hqp')))
    have hqB : q ∈ B := ⟨hq, hqC⟩
    apply hfp'
    apply hqp'
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem g (hB.mem_toFinset.2 hqB)
    show (∏ q ∈ hB.toFinset, g q) ∈ q
    rw [hc]
    exact Ideal.mul_mem_right _ _ (hgq q hqB)

end ComponentAdjacency

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
