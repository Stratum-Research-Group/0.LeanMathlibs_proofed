import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ArtinSchreierInvariants
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have h3 := dist_triangle_right (u m) z (u (M n))
  linarith

theorem orderPAutIsTranslation {p : ℕ} [Fact p.Prime] : Desingularization.SemistableReduction.UniversalPolydiscs.OrderPAutIsTranslation.{u} p := by
  intro j P _ _ _ hM τ a₀ hτ hne hdisp hper
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hM.sph
  have H : DifferenceOperators.IsSmallPeriodicSubstitution p τ a₀ := ⟨fun m => (hτ.1 m).1, hne, (hτ.1 a₀).2, hdisp, hper⟩
  exact ⟨H.coordinates, a₀, constantCoeff (τ a₀), H.isAutFixingOrigin_coordinates, rfl, H.comp_coordinates_eq_add, H.invariantsGeneratedBy_artinSchreierSubst⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields
