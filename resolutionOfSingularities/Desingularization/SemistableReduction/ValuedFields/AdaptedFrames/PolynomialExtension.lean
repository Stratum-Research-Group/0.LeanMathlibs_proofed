import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MonomialEstimates
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MaximalExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralSubstitution
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

def polynomialExtension (_hj : j ≤ n) (a : Fin j → P) : Fin n → P :=
  fun i => if h : (i : ℕ) < j then a ⟨i, h⟩ else 0

lemma extension_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) : polynomialExtension hj a (Fin.castLE hj m) = a m := by
  simp [polynomialExtension, Fin.castLE]

lemma extension_of_not_mem (hj : j ≤ n) (a : Fin j → P) (i : Fin n) (hi : i ∉ Set.range (Fin.castLE hj)) :
    polynomialExtension hj a i = 0 := by
  unfold polynomialExtension
  split_ifs with h
  · exact absurd ⟨⟨i, h⟩, by ext; simp [Fin.castLE]⟩ hi
  · rfl

lemma extension_comp (hj : j ≤ n) (a : Fin j → P) : polynomialExtension hj a ∘ Fin.castLE hj = a :=
  funext fun m => extension_castLE hj a m

lemma eval_extension (hj : j ≤ n) (a : Fin j → P) (f : series n P) :
    evalAt (polynomialExtension hj a) f = evalAt a (coordinateValuation hj f 0) := by
  rw [eval_extend (Fin.castLE_injective hj) _ (extension_of_not_mem hj a), extension_comp]
  congr 1
  funext J
  simp [coordinateValuation]

lemma norm_extension_lt (hj : j ≤ n) {a : Fin j → P} (ha : IsInDomain a) (i : Fin n) : ‖polynomialExtension hj a i‖ < 1 := by
  unfold polynomialExtension; split_ifs
  · exact ha _
  · simp

variable (S : ChartPredatum p ι t j) (hj : j ≤ n)

lemma hasBoundedCoeffs_vectorCoeff (h : S.M) (I : valuationVector n j →₀ ℕ) : IsBounded (coordinateValuation hj (S.Φ h) I) :=
  ⟨‖ι h‖, fun _ => S.vc.contr h _⟩

variable [CompleteSpace P]

lemma hasBoundedCoeffs_fiber {a : Fin j → P} (ha : ∀ m, ‖a m‖ ≤ 1) (h : S.M) : IsBounded (fiberAt hj a (S.Φ h)) :=
  ⟨‖ι h‖, fun I => (norm_eval_le ha _ (hasBoundedCoeffs_vectorCoeff S hj h I)).trans
    (supNorm_le (norm_nonneg _) fun _ => S.vc.contr h _)⟩

lemma fiber_zero (f : series n P) : fiberAt hj (0 : Fin j → P) f = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f := by
  funext I
  show evalAt (0 : Fin j → P) (coordinateValuation hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  rw [eval_zero_point, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp

lemma hasBoundedCoeffs_sum_smul {σ : Type} {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P)
    (hF : ∀ s, IsBounded (F s)) : IsBounded (∑ s, c s • F s) :=
  hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (hF s)

lemma norm_point_le {a' : Fin j → P} (hsb : IsInSameBlock S hj 0 a') {r : ℕ} (c : Fin r → P)
    (h : Fin r → S.M) :
    ‖∑ s, c s * evalAt (polynomialExtension hj a') (S.Φ (h s))‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ (h s))) := by
  have ha' : ∀ m, ‖a' m‖ ≤ 1 := fun m => (hsb.1.2.1 m).le
  have e1 : ∑ s, c s * evalAt (polynomialExtension hj a') (S.Φ (h s)) =
      coeff 0 (∑ s, c s • fiberAt hj a' (S.Φ (h s))) := by
    simp only [map_sum, map_smul, smul_eq_mul, eval_extension]
    rfl
  rw [e1]
  refine (norm_coeff_le_supNorm (hasBoundedCoeffs_sum_smul _ _ fun s => hasBoundedCoeffs_fiber S hj ha' _) 0).trans (le_of_eq ?_)
  have := hsb.2 r c h
  unfold blockBound at this
  rw [← this]
  simp only [fiber_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

lemma supNorm_reindex {σ τ : Type} (e : σ ≃ τ) (F : MvPowerSeries τ P) (G : MvPowerSeries σ P)
    (h : ∀ I, coeff I G = coeff (Finsupp.mapDomain e I) F) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  have : ∀ I, ‖coeff I G‖ = (fun J => ‖coeff J F‖) ((Finsupp.domCongr e).toEquiv I) := fun I => by
    simp [h, Finsupp.equivMapDomain_eq_mapDomain]
  simp only [this]
  exact (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun J => ‖coeff J F‖)

lemma hull_supNorm (S : ChartPredatum p η t j) (H : NormalHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ valuationVector n j)
    (Ψ : S.M →ₐ[k] series (n - j) P) (hO : LiesOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h)))
    {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ (h s))) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨cv, hcA, hc0, hcex⟩ := hO
  have hs := BoundedSeriesAlgebra.isAutomorphism_integralSubst hcA hc0
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hc0
  have e1 : ∑ s, c s • Ψ (h s) = subst cv (∑ s, c s • H.ex (h s)) := by
    rw [← MvPowerSeries.coe_substAlgHom hsub, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom, hcex]
  rw [← supNorm_reindex e _ (∑ s, c s • Ψ (h s)) (fun I => by simp [map_sum, hΨ]), e1,
    BoundedSeriesAlgebra.supNorm_subst_eq hs.1 hs.2 (hasBoundedCoeffs_sum_smul _ _ fun s => isBounded_of_restrict (H.restr _))]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
