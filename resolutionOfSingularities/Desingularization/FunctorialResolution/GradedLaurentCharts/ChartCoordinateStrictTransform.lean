import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateSystem
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.ExceptionalCoordinates
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddIndices
import Desingularization.FunctorialResolution.GradedLaurentCharts.SaturationIdeals
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateStrictTransform
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {J : Ideal R} {c : K} {n : Fin r → ℤ}
variable (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)) [Q.IsPrime]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_some {A U : Type*} [CommRing A] [CommRing U] (ψ : A →+* U) {d : ℕ} (y : Fin d → A)
    (O : Finset (Fin d)) (zh : U) (t : Fin d → U) (j : Fin d) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t (some j) = if j ∈ O then t j else ψ (y j) := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_none {A U : Type*} [CommRing A] [CommRing U] (ψ : A →+* U) {d : ℕ} (y : Fin d → A)
    (O : Finset (Fin d)) (zh : U) (t : Fin d → U) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t none = zh := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransform_parameter_mem (hc : c ≠ 0) (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) [IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)]
    (hzQ : (⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) ∈ Q) {d : ℕ} (y : Fin d → R)
    (hOJ : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → y j ∈ J) {p : ℕ} (w : Fin p → Localization.AtPrime Q)
    (hw : Ideal.span (Set.range w) = maximalIdeal _) (hdimw : ringKrullDim (Localization.AtPrime Q) = p)
    (ι : {j : Option (Fin d) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) j ∈ maximalIdeal (Localization.AtPrime Q)} → Fin p)
    (hιi : Function.Injective ι)
    (hwι : ∀ j, w (ι j) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) j.1)
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (kk : Fin d)
    (hGk : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G).map (algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n)))))) =
      Ideal.span {algebraMap R _ (y kk)})
    (hGP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G ≤ Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n)))) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) c n G)).map (algebraMap _ (Localization.AtPrime Q)) =
      Ideal.span {(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) (some kk))} := by
  classical
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_strictTransformSet_eq_saturation Q (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR) G, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_idealOfSet_eq_map_map _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q hGR, hGk, Ideal.map_span,
    Set.image_singleton, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_some]
  have hzm : (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩) ∈
      maximalIdeal (Localization.AtPrime Q) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr hzQ
  have hyk : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q (algebraMap R _ (y kk)) ∈ maximalIdeal (Localization.AtPrime Q) := by
    have h1 : algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n))))) (y kk) ∈
        maximalIdeal _ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hGP (hGk ▸ Ideal.mem_span_singleton_self _)
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.comap_chartLocalizationMap_maximalIdeal _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q] at h1
    exact h1
  have hnone : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
      (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) none ∈ maximalIdeal (Localization.AtPrime Q) := hzm
  by_cases hk : kk ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y
  · rw [if_pos hk]
    have hk' := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_oddIndices y kk).mp hk
    have hprod : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q (algebraMap R _ (y kk)) =
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩) *
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ kk := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter_of_odd Q y hOJ hk']
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_of_mem Q hc hzR (hOJ kk hk')
    rw [hprod]
    by_cases htk : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ kk ∈ maximalIdeal (Localization.AtPrime Q)
    · have hsome : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) (some kk) ∈ maximalIdeal (Localization.AtPrime Q) := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_some, if_pos hk]
        exact htk
      have hab : ι ⟨some kk, hsome⟩ ≠ ι ⟨none, hnone⟩ := fun h' => by
        have := congrArg Subtype.val (hιi h')
        simp at this
      have hsat := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.saturation_span_parameter_eq w hw hdimw hab
      rw [hwι, hwι, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_some, if_pos hk, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_none] at hsat
      apply le_antisymm
      · rintro u ⟨N, hN⟩
        rw [← hsat]
        exact ⟨N, Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _) hN⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact ⟨1, by rw [pow_one, mul_comm]; exact Ideal.mem_span_singleton_self _⟩
    · have hu : IsUnit (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ kk) := by
        by_contra hnu
        exact htk ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      rw [Ideal.span_singleton_eq_top.mpr hu, eq_top_iff]
      intro u _
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      refine ⟨1, ?_⟩
      have : u * (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩) ^ 1 =
          (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩) *
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ kk * (v * u) := by
        rw [pow_one, mul_assoc, ← mul_assoc (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ kk), hv, one_mul, mul_comm]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [if_neg hk]
    have hsome : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) (some kk) ∈ maximalIdeal (Localization.AtPrime Q) := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_some, if_neg hk]
      exact hyk
    have hab : ι ⟨some kk, hsome⟩ ≠ ι ⟨none, hnone⟩ := fun h' => by
      have := congrArg Subtype.val (hιi h')
      simp at this
    have hsat := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.saturation_span_parameter_eq w hw hdimw hab
    rw [hwι, hwι, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_some, if_neg hk, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_none] at hsat
    exact hsat

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateStrictTransform
