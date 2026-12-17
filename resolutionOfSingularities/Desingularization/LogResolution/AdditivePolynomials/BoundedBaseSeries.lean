import Desingularization.LogResolution.AdditivePolynomials.CombinationSupNormMap
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma norm_eq_of_norm_sub_le {a b : E} {c : ℝ} (hc : c < 1) (h : ‖a - b‖ ≤ c * ‖b‖) : ‖a‖ = ‖b‖ := by
  by_cases hb : b = 0
  · subst hb; simp at h; rw [h]
  have hbp : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hlt : ‖a - b‖ < ‖b‖ := lt_of_le_of_lt h (by nlinarith)
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le hlt.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max (b - a) a
    rw [sub_add_cancel, norm_sub_rev] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact absurd h1 (not_le.2 hlt)
    · exact h1

lemma surjective_of_norm_sub_le [CompleteSpace E] (φ : E →+* E) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (h : ∀ x, ‖φ x - x‖ ≤ c * ‖x‖) : Function.Surjective φ := by
  intro y
  let f : E → E := fun x => y + x - φ x
  have hf : ContractingWith ⟨c, hc0⟩ f := by
    refine ⟨by exact_mod_cast hc, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have e : f x - f x' = -(φ (x - x') - (x - x')) := by simp only [f, map_sub]; ring
    rw [e, norm_neg]
    exact h _
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := f) hf
  refine ⟨ContractingWith.fixedPoint f hf, ?_⟩
  have : y + ContractingWith.fixedPoint f hf - φ (ContractingWith.fixedPoint f hf) =
    ContractingWith.fixedPoint f hf := hfix
  linear_combination -this

lemma eq_zero_of_norm_le_mul_pow {x : E} {A ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ N, ‖x‖ ≤ A * ρ ^ N) : x = 0 := by
  rw [← norm_le_zero_iff]
  have ht : Tendsto (fun k : ℕ => A * ρ ^ k) atTop (𝓝 (A * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul A
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht h
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma boundedEval_mem_coeffField (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g) : Y.ξ f ∈ Y.Kj := by
  rw [Y.Kj_eq]
  exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure ⟨f, g, hf, rfl⟩)

noncomputable def extendBoundedSeries (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀) : Y.O := ⟨baseToAll hj g.1, (Y.O_eq _).2 (hasBoundedCoeffs_baseToAll hj g.2)⟩

noncomputable def ofBoundedBaseSeries : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀ →+* Y.Kj where
  toFun g := ⟨Y.ξ (extendBoundedSeries Y g), boundedEval_mem_coeffField Y _ g.1 rfl⟩
  map_one' := by
    apply Subtype.ext
    show Y.ξ (extendBoundedSeries Y 1) = 1
    rw [show extendBoundedSeries Y 1 = 1 from Subtype.ext (baseToAll_one hj), map_one]
  map_mul' a b := by
    apply Subtype.ext
    show Y.ξ (extendBoundedSeries Y (a * b)) = Y.ξ (extendBoundedSeries Y a) * Y.ξ (extendBoundedSeries Y b)
    rw [show extendBoundedSeries Y (a * b) = extendBoundedSeries Y a * extendBoundedSeries Y b from Subtype.ext (baseToAll_mul hj _ _), map_mul]
  map_zero' := by
    apply Subtype.ext
    show Y.ξ (extendBoundedSeries Y 0) = 0
    rw [show extendBoundedSeries Y 0 = 0 from Subtype.ext (baseToAll_zero hj), map_zero]
  map_add' a b := by
    apply Subtype.ext
    show Y.ξ (extendBoundedSeries Y (a + b)) = Y.ξ (extendBoundedSeries Y a) + Y.ξ (extendBoundedSeries Y b)
    rw [show extendBoundedSeries Y (a + b) = extendBoundedSeries Y a + extendBoundedSeries Y b from Subtype.ext (baseToAll_add hj _ _), Y.ξ.map_add]

lemma ofBoundedBaseSeries_val (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀) : (ofBoundedBaseSeries Y g : P) = Y.ξ (extendBoundedSeries Y g) := rfl

lemma boundedEval_eq_ofBoundedBaseSeries (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g) :
    Y.ξ f = ofBoundedBaseSeries Y ⟨g, hg⟩ := by
  rw [ofBoundedBaseSeries_val]
  congr 1
  exact Subtype.ext hf

lemma norm_ofBoundedBaseSeries (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀) : ‖ofBoundedBaseSeries Y g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
  show ‖Y.ξ (extendBoundedSeries Y g)‖ = _
  rw [Y.ξ_iso]
  exact supNorm_baseToAll hj g.2

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
