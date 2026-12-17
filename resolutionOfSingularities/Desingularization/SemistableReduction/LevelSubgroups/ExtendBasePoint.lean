import Desingularization.BoundedPowerSeries.MonomialEvaluation
import Desingularization.SemistableReduction.LevelSubgroups.LevelTaylorProperties
import Desingularization.BoundedPowerSeries.IntegralSubstInverse
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

def extendBasePoint (_hj : j ≤ n) (a : Fin j → P) : Fin n → P :=
  fun i => if h : (i : ℕ) < j then a ⟨i, h⟩ else 0

lemma extendBasePoint_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) : extendBasePoint hj a (Fin.castLE hj m) = a m := by
  simp [extendBasePoint, Fin.castLE]

lemma extendBasePoint_of_not_mem_range (hj : j ≤ n) (a : Fin j → P) (i : Fin n) (hi : i ∉ Set.range (Fin.castLE hj)) :
    extendBasePoint hj a i = 0 := by
  unfold extendBasePoint
  split_ifs with h
  · exact absurd ⟨⟨i, h⟩, by ext; simp [Fin.castLE]⟩ hi
  · rfl

lemma extendBasePoint_comp_castLE (hj : j ≤ n) (a : Fin j → P) : extendBasePoint hj a ∘ Fin.castLE hj = a :=
  funext fun m => extendBasePoint_castLE hj a m

lemma evalAt_extendBasePoint (hj : j ≤ n) (a : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a) f = Desingularization.NonarchimedeanAnalysis.evalTsum a (frameCoeff hj f 0) := by
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_eq_evalTsum_comp_of_injective (Fin.castLE_injective hj) _ (extendBasePoint_of_not_mem_range hj a), extendBasePoint_comp_castLE]
  congr 1
  funext J
  simp [frameCoeff]

lemma norm_extendBasePoint_lt_one (hj : j ≤ n) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (i : Fin n) : ‖extendBasePoint hj a i‖ < 1 := by
  unfold extendBasePoint; split_ifs
  · exact ha _
  · simp

variable (S : PowerSeriesModel p ι t j) (hj : j ≤ n)

lemma hasBoundedCoeffs_fiberCoeff_embedding (h : S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj (S.Φ h) I) :=
  ⟨‖ι h‖, fun _ => S.vc.contr h _⟩

variable [CompleteSpace P]

lemma hasBoundedCoeffs_fiberAt_embedding {a : Fin j → P} (ha : ∀ m, ‖a m‖ ≤ 1) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictFiberAt hj a (S.Φ h)) :=
  ⟨‖ι h‖, fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm ha _ (hasBoundedCoeffs_fiberCoeff_embedding S hj h I)).trans
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun _ => S.vc.contr h _)⟩

lemma fiberAt_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : restrictFiberAt hj (0 : Fin j → P) f = restrictToFrameVariables (j := j) f := by
  funext I
  show Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (frameCoeff hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp

lemma isBdd_sum_smul {σ : Type} {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P)
    (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • F s) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hF s)

lemma norm_sum_evalTsum_le_supNorm_restrictFiber {a' : Fin j → P} (hsb : HasSameFiberSupNorms S hj 0 a') {r : ℕ} (c : Fin r → P)
    (h : Fin r → S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a') (S.Φ (h s))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFrameVariables (j := j) (S.Φ (h s))) := by
  have ha' : ∀ m, ‖a' m‖ ≤ 1 := fun m => (hsb.1.2.1 m).le
  have e1 : ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a') (S.Φ (h s)) =
      coeff 0 (∑ s, c s • restrictFiberAt hj a' (S.Φ (h s))) := by
    simp only [map_sum, map_smul, smul_eq_mul, evalAt_extendBasePoint]
    rfl
  rw [e1]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_sum_smul _ _ fun s => hasBoundedCoeffs_fiberAt_embedding S hj ha' _) 0).trans (le_of_eq ?_)
  have := hsb.2 r c h
  unfold fiberCombinationSupNorm at this
  rw [← this]
  simp only [fiberAt_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

lemma supN_reindex {σ τ : Type} (e : σ ≃ τ) (F : MvPowerSeries τ P) (G : MvPowerSeries σ P)
    (h : ∀ I, coeff I G = coeff (Finsupp.mapDomain e I) F) : Desingularization.NonarchimedeanAnalysis.supNorm G = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  have : ∀ I, ‖coeff I G‖ = (fun J => ‖coeff J F‖) ((Finsupp.domCongr e).toEquiv I) := fun I => by
    simp [h, Finsupp.equivMapDomain_eq_mapDomain]
  simp only [this]
  exact (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun J => ‖coeff J F‖)

lemma supNorm_sum_restrictFiber_eq_expansion (S : PowerSeriesModel p η t j) (H : PolydiscHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : HasResiduePolydisc H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFrameVariables (j := j) (S.Φ h)))
    {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFrameVariables (j := j) (S.Φ (h s))) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨cv, hcA, hc0, hcex⟩ := hO
  have hs := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hcA hc0
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hc0
  have e1 : ∑ s, c s • Ψ (h s) = subst cv (∑ s, c s • H.ex (h s)) := by
    rw [← MvPowerSeries.coe_substAlgHom hsub, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom, hcex]
  rw [← supN_reindex e _ (∑ s, c s • Ψ (h s)) (fun I => by simp [map_sum, hΨ]), e1,
    Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_subst_eq hs.1 hs.2 (isBdd_sum_smul _ _ fun s => Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.hasBoundedCoeffs_of_isRestricted (H.restr _))]

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
