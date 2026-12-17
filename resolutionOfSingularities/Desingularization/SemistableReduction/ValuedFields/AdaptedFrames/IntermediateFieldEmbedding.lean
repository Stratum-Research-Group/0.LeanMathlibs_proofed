import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightSubstitution
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AutomorphismGroup
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) {U : UnitData k p η j} {F : OrthogonalFrame Y.T.toReductionSetting}
  (Fr : U.EquivData Y.T.toReductionSetting F) (D : DeckAction U)

lemma norm_embedding (g : U.O) : ‖U.jO g‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g : series j P) := by
  have h1 := U.orthO 1 (fun _ => 1) (by intro i; simp) (by
    intro c _ i; rw [Fin.sum_univ_one, Subsingleton.elim i 0]; simp) (fun _ => g)
  simp only [Fin.sum_univ_one, map_one, mul_one] at h1
  exact le_antisymm ((h1 _ (supNorm_nonneg _)).2 fun _ => le_rfl) ((h1 _ (norm_nonneg _)).1 le_rfl 0)

lemma embedding_injective {f g : U.O} (h : U.jO f = U.jO g) : f = g := by
  have : U.jO (f - g) = 0 := by rw [map_sub, h, sub_self]
  have h0 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((f - g : U.O) : series j P) = 0 := by rw [← norm_embedding, this, norm_zero]
  exact sub_eq_zero.1 (Subtype.ext (by
    have := eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_valuationRing U (f - g)) h0
    simpa using this))

variable (hKj : Y.Kj = Y.T.K') (hw : IsAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include Fr hKj hw hOnly

lemma mem_intermediateField (x : U.K') : (x : P) ∈ Y.KKj := Y.Kj_le (by rw [hKj, ← Fr.K']; exact x.2)

theorem C_one {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) {δ₁ : Fin j → series j P} (hδ₁ : IsAutomorphism δ₁)
    (hcorr : Correspondence Y U δ δ₁) (m : Fin j) :
    comparison Y.w (galoisElement (mvPolynomialOf D hδ) m) = comparison δ₁ (Y.w m) := by
  have := completeSpace U
  have hu := mem_intermediateField Y Fr hKj hw hOnly (U.u m)
  have hdu := mem_intermediateField Y Fr hKj hw hOnly (fieldDerivation (mvPolynomialOf D hδ) (U.u m))
  have hc := hcorr (residueFieldAlgebra U (U.u m)) ⟨_, hu⟩ ⟨_, hdu⟩ (U.u m).2 rfl rfl
  rw [weight_eq_of_subst Y Fr hw hKj hOnly (U.u m) _ rfl, weight_eq_of_subst Y Fr hw hKj hOnly _ _ rfl] at hc
  obtain ⟨ρ1, h10, h11, ha1⟩ := isAdmissible_of_isAutomorphism hw
  obtain ⟨ρ2, h20, h21, ha2⟩ := isAdmissible_of_isAutomorphism hδ₁
  rw [U.taylorExpansion_unit, comp_add ha1 h10 h11 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), comp_C, comp_X,
    comp_add ha2 h20 h21 (hasBoundedCoeffs_C _) (ha1 m).1.isBounded, comp_C] at hc
  rw [galoisElement, compare_sub ha1 h10 h11 (hasBoundedCoeffs_taylor U _) (hasBoundedCoeffs_C _), comp_C, ← hc]
  ring

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
