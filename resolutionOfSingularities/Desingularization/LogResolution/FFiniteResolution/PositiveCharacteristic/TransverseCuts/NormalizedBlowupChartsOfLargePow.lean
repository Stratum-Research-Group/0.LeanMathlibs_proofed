import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.EventualPowQuotients
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.NormalBlowupChartsOfLargePow
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isIntegral_of_mem_normalization (hB : SubalgebraSpecProperties k) {A1 : Subalgebra k K} {z : K} (hz : z ∈ GlobalPresentations.normalization A1) :
    IsIntegral A1 z :=
  hB.normal_val.mpr fun O hO hle =>
    (Algebra.adjoin_le (fun _ hx => hB.normal_val.mp hx O hO hle) : GlobalPresentations.normalization A1 ≤ O) hz

lemma fg_adjoin_union_of_finite {A : Subalgebra k K} {X : Set K} (hA : A.FG) (hX : X.Finite) :
    (Algebra.adjoin k ((A : Set K) ∪ X)).FG := by
  classical
  obtain ⟨t, ht⟩ := hA
  refine ⟨t ∪ hX.toFinset, ?_⟩
  rw [Finset.coe_union, Set.Finite.coe_toFinset]
  apply le_antisymm
  · refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_)
    rw [← ht]; exact Algebra.subset_adjoin
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rw [← ht]
      exact fun x hx => (Algebra.adjoin_mono Set.subset_union_left :
        Algebra.adjoin k (t : Set K) ≤ Algebra.adjoin k ((t : Set K) ∪ X)) hx
    · exact fun x hx => Algebra.subset_adjoin (Or.inr hx)

lemma adjoin_integralClosureIdeal_pow_le_normalizedBlowupChart (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) {A : Subalgebra k K} {S : Set K} {a : K} (ha0 : a ≠ 0) (d : ℕ) :
    Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) ≤ normalizedBlowupChart A S a := by
  set A1 := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / a) '' S) with hA1
  have hAA1 : A ≤ A1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨h, hh, rfl⟩)
  · show x ∈ Algebra.adjoin k {x | IsIntegral A1 x}
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A1) (x := ⟨x, hAA1 hx⟩))
  · show h / a ^ d ∈ Algebra.adjoin k {x | IsIntegral A1 x}
    refine Algebra.subset_adjoin (hB.normal_val.mpr fun O hO hle => ?_)
    have hS : ∀ s ∈ S, ∃ y ∈ O, s = a * y := fun s hs =>
      ⟨s / a, hle (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)), by field_simp⟩
    obtain ⟨y, hy, hxy⟩ := exists_eq_pow_mul_of_mem_spanIn_span_pow (le_trans hAA1 hle) hS d ((hI.val.mp hh) O hO (le_trans hAA1 hle))
    rw [hxy, mul_div_cancel_left₀ _ (pow_ne_zero _ ha0)]
    exact hy

lemma exists_normalizedBlowupChart_le_adjoin_pow (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) (hNF : NormalizationFinite k) {A : Subalgebra k K} {S : Set K} (hA : GlobalPresentations.IsAffineChart A)
    (hS : S.Finite) {a : K} (ha : a ∈ S) (ha0 : a ≠ 0) :
    ∃ e, ∀ d ≥ e, normalizedBlowupChart A S a ≤ Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) := by
  set A1 := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / a) '' S) with hA1
  have hAA1 : A ≤ A1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfg : A1.FG := fg_adjoin_union_of_finite hA.1 (hS.image _)
  have hfr : IsFractionSubalgebra A1 := fun x => by
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA.2.1 x
    exact ⟨p, hAA1 hp, q, hAA1 hq, hq0, rfl⟩
  obtain ⟨-, T, hT, hTe⟩ := hNF hfg hfr
  have hz : ∀ z ∈ T, ∃ e, ∀ d ≥ e, z * a ^ d ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) :=
    fun z hzT => exists_mul_pow_mem_integralClosureIdeal ha ha0 (isIntegral_of_mem_normalization hB (by
      rw [← SetLike.mem_coe, hTe]; exact Submodule.subset_span hzT))
  choose! e he using hz
  refine ⟨max 1 (hT.toFinset.sup e), fun d hd => ?_⟩
  set B := Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) with hBdef
  have hAB : A ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hicl : ∀ x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K), x / a ^ d ∈ B :=
    fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hspan : ∀ x ∈ (Submodule.span A S ^ d : Submodule A K),
      x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) :=
    fun x hx => hI.span.2.2.1 (Submodule.subset_span hx)
  have hA1B : A1 ≤ B := Algebra.adjoin_le (by
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hAB hx
    · have h := Submodule.mul_mem_mul (Submodule.subset_span hs : s ∈ Submodule.span A S)
        (pow_mem_span_pow (A := A) ha (d - 1))
      rw [← pow_succ', show d - 1 + 1 = d by omega] at h
      have := hicl _ (hspan _ h)
      have e2 : s / a = s * a ^ (d - 1) / a ^ d := by
        rw [show a ^ d = a * a ^ (d - 1) by rw [← pow_succ']; congr 1; omega]
        field_simp
      show s / a ∈ B
      rw [e2]; exact this)
  have hGeneratorsMem : ∀ z ∈ T, z ∈ B := fun z hzT => by
    have h := hicl _ (he z hzT d (le_trans (Finset.le_sup (hT.mem_toFinset.mpr hzT))
      (le_trans (le_max_right _ _) hd)))
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ ha0)] at h
  intro x hx
  have hx' : x ∈ spanIn A1 T := by rw [← hTe]; exact hx
  unfold spanIn at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem z hz => exact hGeneratorsMem z hz
  | zero => exact B.zero_mem
  | add _ _ _ _ h h' => exact B.add_mem h h'
  | smul c x _ h => exact B.mul_mem (hA1B c.2) h

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.NormalBlowupChartsOfLargePow

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem normalBlowupChartsOfLargePow_of_normalizationFinite {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) (hNF : NormalizationFinite k) :
    NormalBlowupChartsOfLargePow k := by
  intro K _ _ A S hA hS _
  have key : ∀ a, ∃ e, a ∈ S → a ≠ 0 → ∀ d ≥ e, normalizedBlowupChart A S a ≤ Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) := fun a => by
    by_cases h : a ∈ S ∧ a ≠ 0
    · obtain ⟨e, he⟩ := NormalBlowupChartsOfLargePow.exists_normalizedBlowupChart_le_adjoin_pow hB hI hNF hA hS h.1 h.2
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using key
  refine ⟨hS.toFinset.sup e, fun d hd a ha ha0 => le_antisymm
    (he a ha ha0 d (le_trans (Finset.le_sup (hS.mem_toFinset.mpr ha)) hd))
    (NormalBlowupChartsOfLargePow.adjoin_integralClosureIdeal_pow_le_normalizedBlowupChart hB hI ha0 d)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
