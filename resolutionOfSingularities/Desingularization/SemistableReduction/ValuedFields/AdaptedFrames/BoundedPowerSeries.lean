import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralSubstitution
open MvPowerSeries Filter Topology
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

lemma completeSpace_of_sphericallyComplete {F : Type u} [MetricSpace F] (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hN : ∀ k : ℕ, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < 1 / ((k : ℝ) + 1) :=
    fun k => Metric.cauchySeq_iff.1 hu _ (by positivity)
  choose N hN using hN
  let S : Set (F × ℝ) := Set.range fun k => (u (N k), 1 / ((k : ℝ) + 1))
  obtain ⟨a, ha⟩ := h S ⟨_, 0, rfl⟩ (by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    refine ⟨u (max (N k) (N l)), ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      exact (hN k _ (le_max_left _ _) _ le_rfl).le
    · rw [Metric.mem_closedBall]
      exact (hN l _ (le_max_right _ _) _ le_rfl).le)
  have ha' : ∀ k : ℕ, dist a (u (N k)) ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have := Set.mem_iInter₂.1 ha _ ⟨k, rfl⟩
    exact Metric.mem_closedBall.1 this
  refine ⟨a, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨N k, fun n hn => ?_⟩
  calc dist (u n) a ≤ dist (u n) (u (N k)) + dist (u (N k)) a := dist_triangle _ _ _
    _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
        refine add_lt_add_of_lt_of_le (hN k n hn _ le_rfl) ?_
        rw [dist_comm]; exact ha' k
    _ < ε := by linarith

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def boundedNorm : RingNorm (bounded σ P) where
  toFun f := supNorm (f : MvPowerSeries σ P)
  map_zero' := supNorm_zero
  add_le' f g := (supNorm_add_le f.2 g.2).trans (max_le_add_of_nonneg (supNorm_nonneg _) (supNorm_nonneg _))
  neg' f := supNorm_neg _
  mul_le' f g := supNorm_mul_le f.2 g.2
  eq_zero_of_map_eq_zero' f h := Subtype.ext (eq_zero_of_supNorm_eq_zero f.2 h)

noncomputable instance instNormedCommRingBounded : NormedCommRing (bounded σ P) :=
  { (boundedNorm (σ := σ) (P := P)).toNormedRing with mul_comm := mul_comm }

lemma boundedNorm_def (f : bounded σ P) : ‖f‖ = supNorm (f : MvPowerSeries σ P) := rfl

lemma coeff_le_boundedNorm (f : bounded σ P) (I : σ →₀ ℕ) : ‖coeff I (f : MvPowerSeries σ P)‖ ≤ ‖f‖ :=
  norm_coeff_le_supNorm f.2 I

instance instIsUltrametricDistBounded : IsUltrametricDist (bounded σ P) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => supNorm_add_le f.2 g.2

instance instCompleteSpaceBounded [CompleteSpace P] : CompleteSpace (bounded σ P) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : ∀ I, CauchySeq fun n => coeff I (u n : MvPowerSeries σ P) := fun I => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (coeff_le_boundedNorm (u m - u n) I).trans_lt (by rw [← dist_eq_norm]; exact hN m hm n hn)
  choose c hc' using fun I => cauchySeq_tendsto_of_complete (hc I)
  obtain ⟨R, hR⟩ : ∃ R, ∀ n, ‖u n‖ ≤ R := by
    obtain ⟨R, hR⟩ := hu.isBounded_range.exists_norm_le
    exact ⟨R, fun n => hR _ ⟨n, rfl⟩⟩
  let f : MvPowerSeries σ P := fun I => c I
  have hfc : ∀ I, coeff I f = c I := fun I => rfl
  have hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f := ⟨R, fun I => by
    rw [hfc]
    exact le_of_tendsto (hc' I).norm (Eventually.of_forall fun n => (coeff_le_boundedNorm (u n) I).trans (hR n))⟩
  refine ⟨⟨f, hf⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hI : ∀ I, ‖coeff I (u n : MvPowerSeries σ P) - c I‖ ≤ ε / 2 := fun I => by
    have ht : Tendsto (fun m => ‖coeff I (u n : MvPowerSeries σ P) - coeff I (u m : MvPowerSeries σ P)‖)
        atTop (𝓝 ‖coeff I (u n : MvPowerSeries σ P) - c I‖) :=
      ((tendsto_const_nhds (x := coeff I (u n : MvPowerSeries σ P))).sub (hc' I)).norm
    refine le_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
    rw [← map_sub]
    exact (coeff_le_boundedNorm (u n - u m) I).trans (by rw [← dist_eq_norm]; exact (hN n hn m hm).le)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine supNorm_le (by positivity) fun I => ?_
  show ‖coeff I ((u n : MvPowerSeries σ P) - f)‖ ≤ ε / 2
  rw [map_sub, hfc]; exact hI I

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra
