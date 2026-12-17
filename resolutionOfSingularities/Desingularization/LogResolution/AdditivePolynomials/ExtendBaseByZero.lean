import Desingularization.BoundedPowerSeries.MonomialEvaluation
import Desingularization.LogResolution.AdditivePolynomials.TaylorLevelProperties
import Desingularization.BoundedPowerSeries.IntegralSubstInverse
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

def extendBaseByZero (_hj : j ≤ n) (a : Fin j → P) : Fin n → P :=
  fun i => if h : (i : ℕ) < j then a ⟨i, h⟩ else 0

lemma extendBaseByZero_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) : extendBaseByZero hj a (Fin.castLE hj m) = a m := by
  simp [extendBaseByZero, Fin.castLE]

lemma extendBaseByZero_of_not_mem_range (hj : j ≤ n) (a : Fin j → P) (i : Fin n) (hi : i ∉ Set.range (Fin.castLE hj)) :
    extendBaseByZero hj a i = 0 := by
  unfold extendBaseByZero
  split_ifs with h
  · exact absurd ⟨⟨i, h⟩, by ext; simp [Fin.castLE]⟩ hi
  · rfl

lemma extendBaseByZero_comp_castLE (hj : j ≤ n) (a : Fin j → P) : extendBaseByZero hj a ∘ Fin.castLE hj = a :=
  funext fun m => extendBaseByZero_castLE hj a m

lemma evalTsum_extendBaseByZero (hj : j ≤ n) (a : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a) f = Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj f 0) := by
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_eq_evalTsum_comp_of_injective (Fin.castLE_injective hj) _ (extendBaseByZero_of_not_mem_range hj a), extendBaseByZero_comp_castLE]
  congr 1
  funext J
  simp [fiberCoeff]

lemma norm_extendBaseByZero_lt_one (hj : j ≤ n) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (i : Fin n) : ‖extendBaseByZero hj a i‖ < 1 := by
  unfold extendBaseByZero; split_ifs
  · exact ha _
  · simp

variable (S : TangentModelData p ι t j) (hj : j ≤ n)

lemma hasBoundedCoeffs_fiberCoeff_seriesMap (h : S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj (S.Φ h) I) :=
  ⟨‖ι h‖, fun _ => S.vc.contr h _⟩

variable [CompleteSpace P]

lemma hasBoundedCoeffs_fiberAt {a : Fin j → P} (ha : ∀ m, ‖a m‖ ≤ 1) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiberAt hj a (S.Φ h)) :=
  ⟨‖ι h‖, fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm ha _ (hasBoundedCoeffs_fiberCoeff_seriesMap S hj h I)).trans
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun _ => S.vc.contr h _)⟩

lemma fiberAt_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : restrictToFiberAt hj (0 : Fin j → P) f = restrictToFiber (j := j) f := by
  funext I
  show Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (fiberCoeff hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp

lemma hasBoundedCoeffs_sum_smul {σ : Type} {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P)
    (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • F s) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hF s)

lemma norm_sum_evalTsum_le_supNorm_of_sameBlock {a' : Fin j → P} (hsb : SameBlock S hj 0 a') {r : ℕ} (c : Fin r → P)
    (h : Fin r → S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ (h s))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFiber (j := j) (S.Φ (h s))) := by
  have ha' : ∀ m, ‖a' m‖ ≤ 1 := fun m => (hsb.1.2.1 m).le
  have e1 : ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ (h s)) =
      coeff 0 (∑ s, c s • restrictToFiberAt hj a' (S.Φ (h s))) := by
    simp only [map_sum, map_smul, smul_eq_mul, evalTsum_extendBaseByZero]
    rfl
  rw [e1]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_sum_smul _ _ fun s => hasBoundedCoeffs_fiberAt S hj ha' _) 0).trans (le_of_eq ?_)
  have := hsb.2 r c h
  unfold blockNorm at this
  rw [← this]
  simp only [fiberAt_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

lemma supNorm_eq_of_coeff_eq_mapDomain {σ τ : Type} (e : σ ≃ τ) (F : MvPowerSeries τ P) (G : MvPowerSeries σ P)
    (h : ∀ I, coeff I G = coeff (Finsupp.mapDomain e I) F) : Desingularization.NonarchimedeanAnalysis.supNorm G = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  have : ∀ I, ‖coeff I G‖ = (fun J => ‖coeff J F‖) ((Finsupp.domCongr e).toEquiv I) := fun I => by
    simp [h, Finsupp.equivMapDomain_eq_mapDomain]
  simp only [this]
  exact (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun J => ‖coeff J F‖)

lemma supNorm_sum_smul_restrictToFiber_eq_expansion (S : TangentModelData p η t j) (H : PolydiscHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : IsHullOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h)))
    {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFiber (j := j) (S.Φ (h s))) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨cv, hcA, hc0, hcex⟩ := hO
  have hs := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hcA hc0
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hc0
  have e1 : ∑ s, c s • Ψ (h s) = subst cv (∑ s, c s • H.ex (h s)) := by
    rw [← MvPowerSeries.coe_substAlgHom hsub, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom, hcex]
  rw [← supNorm_eq_of_coeff_eq_mapDomain e _ (∑ s, c s • Ψ (h s)) (fun I => by simp [map_sum, hΨ]), e1,
    Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_subst_eq hs.1 hs.2 (hasBoundedCoeffs_sum_smul _ _ fun s => Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.hasBoundedCoeffs_of_isRestricted (H.restr _))]

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence
