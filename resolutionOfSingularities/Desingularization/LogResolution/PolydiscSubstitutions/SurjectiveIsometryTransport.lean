import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
import Desingularization.LogResolution.ContractionFlows.BaseSeriesCoordinateChange
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_mem_imageAmbientField (x : Y.T.KK) : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact ⟨x, x.2, rfl⟩

lemma imageAmbientField_le_ambientField : Z.N₀ ≤ Z.N := by
  intro x hx
  have h := Z.Z.cst ⟨x, hx⟩ ⟨PowerSeries.C ⟨x, hx⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  have h2 := Z.Z.mem ⟨PowerSeries.C ⟨x, hx⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rw [h] at h2; exact h2

lemma coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have hm : Z.E.i (x : P) ∈ Z.N₀ := embedding_mem_imageAmbientField Z ⟨x, Y.T.le₂ x.2⟩
  have h1 := Z.κ_eq x ⟨PowerSeries.C ⟨_, hm⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ (fun m => by
    rw [hx]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · simp [PowerSeries.coeff_C, hm0.ne'])
  rw [h1, Z.Z.cst ⟨_, hm⟩ _ rfl]

lemma coeffFieldEmbedding_mem_ambientField (x : Y.T.K') : Z.κ x ∈ Z.N := by
  let c : ℕ → Z.N₀ := fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    Z.N₀.mul_mem (Z.N₀.pow_mem (Z.N₀.neg_mem (Z.N₀.one_mem)) _)
      (embedding_mem_imageAmbientField Z ⟨_, Y.T.le₂ (PowerSeries.coeff m (W.ψ x)).2⟩)⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.mk c) := by
    refine ⟨‖x‖, fun I => ?_⟩
    change ‖c (I ())‖ ≤ _
    show ‖(-1) ^ (I ()) * Z.E.i _‖ ≤ _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
    exact W.le x _
  have h1 := Z.κ_eq x ⟨PowerSeries.mk c, hb⟩ (fun m => by simp [c])
  rw [h1]; exact Z.Z.mem _

end

section
variable {A B : Type*}

lemma sphericallyComplete_of_surjective_isometry [PseudoMetricSpace A] [PseudoMetricSpace B] (f : A → B) (hf : Function.Surjective f)
    (hd : ∀ x y, dist (f x) (f y) = dist x y) (hA : Desingularization.AbsorbingWords.SphericallyComplete A) : Desingularization.AbsorbingWords.SphericallyComplete B := by
  intro S hne hpair
  obtain ⟨⟨b, r⟩, hbr⟩ := hne
  obtain ⟨a, rfl⟩ := hf b
  let S' : Set (A × ℝ) := {q | (f q.1, q.2) ∈ S}
  obtain ⟨c, hc⟩ := hA S' ⟨(a, r), hbr⟩ (fun q hq q' hq' => by
    obtain ⟨y, hy1, hy2⟩ := hpair _ hq _ hq'
    obtain ⟨z, rfl⟩ := hf y
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← hd]; exact hy1
    · rw [Metric.mem_closedBall, ← hd]; exact hy2)
  refine ⟨f c, ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  rintro ⟨q1, q2⟩ hq
  obtain ⟨b', rfl⟩ := hf q1
  have := hc (b', q2) hq
  rw [Metric.mem_closedBall] at this ⊢
  rw [hd]; exact this

lemma isOrthonormalPBasis_map_of_surjective_isometry [NormedField A] [NormedField B] (f : A →+* B) (hf : Function.Surjective f)
    (hn : ∀ x, ‖f x‖ = ‖x‖) {p : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → A}
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => f (u m)) := by
  refine ⟨fun y => ?_, fun a J => ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    obtain ⟨a, ha⟩ := hu.1 x
    exact ⟨fun I => f (a I), by rw [ha]; simp [map_sum, map_prod, map_mul, map_pow]⟩
  · choose a' ha' using fun I => hf (a I)
    have e : a = fun I => f (a' I) := funext fun I => (ha' I).symm
    subst e
    obtain ⟨h1, h2⟩ := hu.2 a' J
    refine ⟨?_, fun m => by rw [hn]; exact h2 m⟩
    have : (∑ I, (∏ m, f (u m) ^ (I m : ℕ)) * f (a' I) ^ p) = f (∑ I, (∏ m, u m ^ (I m : ℕ)) * a' I ^ p) := by
      simp [map_sum, map_prod, map_mul, map_pow]
    rw [this, hn, hn]; exact h1
end

end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
