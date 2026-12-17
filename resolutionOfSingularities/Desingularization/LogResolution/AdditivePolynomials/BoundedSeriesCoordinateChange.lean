import Desingularization.LogResolution.AdditivePolynomials.CoordinateChange
import Desingularization.BoundedPowerSeries.UnitPolydiscAut
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j} {F : OrthonormalFlagFrame Y.T.toUltrametricSetting}
  (Fr : U.BuiltFrom Y.T.toUltrametricSetting F) (D : DeckGroupAction U)

lemma norm_ofBoundedSeries (g : U.O) : ‖U.jO g‖ = Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h1 := U.orthO 1 (fun _ => 1) (by intro i; simp) (by
    intro c _ i; rw [Fin.sum_univ_one, Subsingleton.elim i 0]; simp) (fun _ => g)
  simp only [Fin.sum_univ_one, map_one, mul_one] at h1
  exact le_antisymm ((h1 _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun _ => le_rfl) ((h1 _ (norm_nonneg _)).1 le_rfl 0)

lemma eq_of_ofBoundedSeries_eq {f g : U.O} (h : U.jO f = U.jO g) : f = g := by
  have hz : U.jO (f - g) = 0 := by rw [map_sub, h, sub_self]
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm ((f - g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by rw [← norm_ofBoundedSeries, hz, norm_zero]
  exact sub_eq_zero.1 (Subtype.ext (by
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_boundedSeries U (f - g)) h0
    simpa using h2))

variable (hKj : Y.Kj = Y.T.K') (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include Fr hKj hw hOnly

lemma coe_mem_completedField (x : U.K') : (x : P) ∈ Y.KKj := Y.Kj_le (by rw [hKj, ← Fr.K']; exact x.2)

theorem comp_coordChange_substSeries_eq_comp {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) {δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₁)
    (hcorr : IsTaylorExpansionOfDeck Y U δ δ₁) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w (substSeries (isBoundedMove_displacement D hδ) m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (Y.w m) := by
  have := completeSpace_of_framedSeriesSetting U
  have hu := coe_mem_completedField Y Fr hKj hw hOnly (U.u m)
  have hdu := coe_mem_completedField Y Fr hKj hw hOnly (restrictSubfield (isBoundedMove_displacement D hδ) (U.u m))
  have hc := hcorr (toAffinoid U (U.u m)) ⟨_, hu⟩ ⟨_, hdu⟩ (U.u m).2 rfl rfl
  rw [fiberCoeff_taylorCompleted_eq_comp_taylor Y Fr hw hKj hOnly (U.u m) _ rfl, fiberCoeff_taylorCompleted_eq_comp_taylor Y Fr hw hKj hOnly _ _ rfl] at hc
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ₁
  rw [U.taylor_baseCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add ha1 h10 h11 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add ha2 h20 h21 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (ha1 m).1.hasBoundedCoeffs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C] at hc
  rw [substSeries, comp_sub_of_hasBoundedCoeffs ha1 h10 h11 (hasBoundedCoeffs_taylor U _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, ← hc]
  ring

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup
