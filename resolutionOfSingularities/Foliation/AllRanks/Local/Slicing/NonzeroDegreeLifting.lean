import Foliation.AllRanks.Local.Slicing.NonzeroDegreeLiftImage

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts

section

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D}

theorem gradedSlice_integrallyClosed_and_normalization_le (hL6 : SliceProperties k Ω) {n ρ : ℕ} (Q : SliceLiftChoices P) (hQ : Q.IsAdmissible n ρ) :
    IsIntegrallyClosed (P.sliceScaledNormalization Q.sliceMap) ∧ P.sliceAffineRing Q.sliceMap ≤ P.sliceScaledNormalization Q.sliceMap := by
  obtain ⟨hPH, hGG, hSl, -⟩ := hQ
  have h61 := ((hL6 n ρ E D P hPH hGG).2 Q.sliceAmbient Q.sliceMap hSl).1
  have hreg := h61.1
  obtain ⟨M, hMp, -, hOH⟩ := h61.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · have := hreg.some
    exact Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  · intro a ha
    have h1 : (1 : P.sliceAffineRing Q.sliceMap) ∉ M := fun h => hMp.ne_top ((Ideal.eq_top_iff_one M).mpr h)
    have hloc : a ∈ localizationAt (P.sliceAffineRing Q.sliceMap) M :=
      Algebra.subset_adjoin ⟨⟨a, ha⟩, 1, h1, by simp⟩
    rw [← hOH] at hloc
    exact sliceBaseRing_le_sliceScaledNormalization' Q.sliceMap hloc

end

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SharpSliceIntegrallyClosedContainsBase : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
    IsIntegrallyClosed (P.sliceScaledNormalization Q.sliceMap) ∧ P.sliceAffineRing Q.sliceMap ≤ P.sliceScaledNormalization Q.sliceMap

theorem sharpSliceIntegrallyClosedContainsBase_of_sliceProperties (hL6 : SliceProperties k Ω) : SharpSliceIntegrallyClosedContainsBase k Ω :=
  fun _ _ _ _ _ _ _ Q hQ => gradedSlice_integrallyClosed_and_normalization_le hL6 Q hQ

theorem nonzeroDegreeLifts_of_sharpSliceIntegrallyClosedContainsBase (hF : SharpSliceIntegrallyClosedContainsBase k Ω) : SliceChartNonzeroDegreeApprox k Ω := by
  intro n ρ E _ _ D P Q hQ p kb al' hap hkb hy
  obtain ⟨hIC, hAO⟩ := hF n ρ E D P Q hQ
  obtain ⟨fb, gb, hfbO, ⟨k₀, hk₀, hfbk⟩, hgbA, hgb0, hgbU, hfg⟩ := exists_integral_numerator_monomial_denominator Q hQ hIC hAO p kb al' hkb hy
  exact ⟨fb, gb, hfbO, ⟨k₀, hk₀, hfbk⟩, hgbA, hgb0, hgbU, hfg,
    exists_nonzeroDegree_lift_imgF Q hQ p al' hap fb gb k₀ hk₀ hfbk hgbA hgb0 hgbU hfg⟩

theorem nonzeroDegreeLifts_of_sliceProperties (hL6 : SliceProperties k Ω) : SliceChartNonzeroDegreeApprox k Ω :=
  nonzeroDegreeLifts_of_sharpSliceIntegrallyClosedContainsBase k Ω (sharpSliceIntegrallyClosedContainsBase_of_sliceProperties k Ω hL6)

theorem sliceListLifts_of_sliceProperties (hL6 : SliceProperties k Ω) : SliceListLifts k Ω :=
  sliceListLift_of_parts k Ω sliceChartParamsMemSliceField (sliceChartDegreeZeroApprox k Ω) (nonzeroDegreeLifts_of_sliceProperties k Ω hL6)

end Foliation.AllRanks.Local.Slicing
