import Desingularization.LogResolution.AdditivePolynomials.IsometricOnCombinations
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) (U : FramedSeriesSetting k p η j)

lemma boundedEval_mem_coeffField_of_eq_baseToAll (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (f : Y.O) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g) : Y.ξ f ∈ Y.Kj := by
  rw [Y.Kj_eq]
  exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure ⟨f, g, hf, rfl⟩)

lemma mem_adjoinRangeClosure_of_mem_coeffField {x : P} (hx : x ∈ U.K') : x ∈ U.AA := U.aff.2.2.1 hx

lemma hasBoundedCoeffs_of_coe_eq_baseToAll {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} {f : Y.O} (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨C, hC⟩ := (Y.O_eq f).1 f.2
  exact ⟨C, fun d => by rw [← coeff_mapDomain_baseToAll hj g d, ← hf]; exact hC _⟩

noncomputable def ofBoundedBaseSeries {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Y.O := ⟨baseToAll hj g, (Y.O_eq _).2 (hasBoundedCoeffs_baseToAll hj hg)⟩

lemma coe_ofBoundedBaseSeries {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : (ofBoundedBaseSeries Y hg : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g := rfl

lemma eq_of_boundedEval_eq {f f' : Y.O} (h : Y.ξ f = Y.ξ f') : f = f' := by
  have h1 := Y.ξ_iso (f - f')
  rw [Y.ξ.map_sub, h, sub_self, norm_zero] at h1
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((f - f' : Y.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) := (Y.O_eq _).1 (f - f').2
  exact sub_eq_zero.1 (Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb h1.symm))

lemma combinationClosure_eq_adjoinRangeClosure (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (hUF : U.BuiltFrom Y.T.toUltrametricSetting F) : combinationClosure U.K' (rangeSubring η) = U.AA := by
  apply SetLike.coe_injective
  rw [hUF.AA]
  show closure (combinationSubring U.K' (rangeSubring η) : Set P) = _
  rw [combinationSubring_eq_closure, hUF.K']
  unfold UltrametricSetting.adjoinRangeClosure
  congr 3

lemma coeffField_eq_of_builtFrom (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (hUF : U.BuiltFrom Y.T.toUltrametricSetting F) (hTop : Y.Kj = Y.T.K') :
    Y.Kj = U.K' := by rw [hTop, hUF.K']

variable {Y U}

def transportEquiv (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) : U.K' ≃+* U.K' :=
  ((RingEquiv.subfieldCongr hK).symm.trans d).trans (RingEquiv.subfieldCongr hK)

lemma transportEquiv_apply (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) (x : U.K') (x' : Y.Kj) (hx : (x' : P) = x) :
    (transportEquiv hK d x : P) = d x' := by
  have : (RingEquiv.subfieldCongr hK).symm x = x' := Subtype.ext hx.symm
  simp only [transportEquiv, RingEquiv.trans_apply, this]; rfl

lemma transportEquiv_symm_apply (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) (x : U.K') (x' : Y.Kj)
    (hx : (x' : P) = x) : ((transportEquiv hK d).symm x : P) = d.symm x' := by
  have : (RingEquiv.subfieldCongr hK).symm x = x' := Subtype.ext hx.symm
  simp only [transportEquiv, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, this]; rfl

lemma isIsometricOnCombinations_transportEquiv_and_symm (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj)
    (h3 : ∀ (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M),
      ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖) :
    IsIsometricOnCombinations (L := rangeSubring η) (transportEquiv hK d : U.K' →+* U.K') ∧ IsIsometricOnCombinations (L := rangeSubring η) ((transportEquiv hK d).symm : U.K' →+* U.K') := by
  constructor
  · refine isIsometricOnCombinations_of_norm_sum_eq (S := Y.S) _ fun r c h => ?_
    have := h3 r (fun s => (RingEquiv.subfieldCongr hK).symm (c s)) h
    have e1 : ∀ s, (transportEquiv hK d (c s) : P) = d ((RingEquiv.subfieldCongr hK).symm (c s)) :=
      fun s => transportEquiv_apply hK d (c s) _ rfl
    simp only [RingEquiv.coe_toRingHom, e1]; exact this
  · refine isIsometricOnCombinations_of_norm_sum_eq (S := Y.S) _ fun r c h => ?_
    have := h3 r (fun s => d.symm ((RingEquiv.subfieldCongr hK).symm (c s))) h
    simp only [RingEquiv.apply_symm_apply] at this
    have e1 : ∀ s, ((transportEquiv hK d).symm (c s) : P) = d.symm ((RingEquiv.subfieldCongr hK).symm (c s)) :=
      fun s => transportEquiv_symm_apply hK d (c s) _ rfl
    simp only [RingEquiv.coe_toRingHom, e1]; exact this.symm

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
