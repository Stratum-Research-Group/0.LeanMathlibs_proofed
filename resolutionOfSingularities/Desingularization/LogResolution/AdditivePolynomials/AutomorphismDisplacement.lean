import Desingularization.LogResolution.AdditivePolynomials.SubfieldCoordinates
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

def coordInClosure (U : FramedSeriesSetting k p η j) (i : Fin j) : U.AA := ⟨U.u i, mem_adjoinRangeClosure_of_mem_coeffField U (U.u i).2⟩

noncomputable def displacement (U : FramedSeriesSetting k p η j) (δ : U.AA ≃+* U.AA) : ℝ := ⨆ i, ‖(δ (coordInClosure U i) : P) - U.u i‖

lemma displacement_nonneg (δ : U.AA ≃+* U.AA) : 0 ≤ displacement U δ := Real.iSup_nonneg fun _ => norm_nonneg _

lemma displacement_eq_iSup_restrictSubfield_baseCoords {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    displacement U δ = ⨆ i, ‖restrictSubfield h (U.u i) - U.u i‖ := rfl

lemma displacement_lt_one {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : displacement U δ < 1 := by
  obtain ⟨c, hc1, hc⟩ := h.near
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  refine lt_of_le_of_lt (Real.iSup_le (fun i => (hc _ (U.u i).2).trans ?_) hc0) (max_lt hc1 (by norm_num))
  have := norm_le_one_of_isOrthonormalPBasis U.opb i
  calc c * ‖((coordInClosure U i : U.AA) : P)‖ ≤ max c 0 * ‖((coordInClosure U i : U.AA) : P)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max c 0 * 1 := mul_le_mul_of_nonneg_left this hc0
    _ = max c 0 := mul_one _

variable (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p)
include hU hT

lemma norm_apply_sub_le_displacement_mul {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (y : U.AA) (hy : (y : P) ∈ U.K') :
    ‖(δ y : P) - y‖ ≤ displacement U δ * ‖(y : P)‖ := by
  have : CompleteSpace U.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  have := norm_sub_le_iSup_mul_norm hU hT U.u U.opb (restrictSubfield h) hc1 hc ⟨y, hy⟩
  rw [← displacement_eq_iSup_restrictSubfield_baseCoords] at this
  exact this

lemma displacement_eq_iSup_restrictSubfield_coordInSubfield (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    displacement U δ = ⨆ i, ‖restrictSubfield h (coordInSubfield hK i) - coordInSubfield hK i‖ := by
  have : CompleteSpace U.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  rw [displacement_eq_iSup_restrictSubfield_baseCoords h]
  exact le_antisymm (iSup_displacement_le_of_isOrthonormalPBasis hU hT (coordInSubfield hK) U.u (isOrthonormalPBasis_coordInSubfield hK) U.opb (restrictSubfield h) hc1 hc)
    (iSup_displacement_le_of_isOrthonormalPBasis hU hT U.u (coordInSubfield hK) U.opb (isOrthonormalPBasis_coordInSubfield hK) (restrictSubfield h) hc1 hc)

lemma displacement_eq_displacement_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) : displacement U δ = Desingularization.LogResolution.DeckTransformations.displacement δ₀ := by
  rw [displacement_eq_iSup_restrictSubfield_coordInSubfield hU hT hK h, Desingularization.LogResolution.DeckTransformations.displacement]
  congr 1; ext i
  exact norm_apply_coeffCoords_sub_of_isInducedByDeck hK hδ₀ hi i

lemma isAdmissibleAut_eq_of_isInducedByDeck (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA) {δ δ' : U.AA ≃+* U.AA}
    (h : IsAdmissibleAut Y U δ) (h' : IsAdmissibleAut Y U δ') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hi : IsInducedByDeck Y U δ₀ δ) (hi' : IsInducedByDeck Y U δ₀ δ') : δ = δ' := by
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  obtain ⟨c', hc1', hc'⟩ := exists_lt_one_norm_restrictSubfield_sub_le h'
  have hres : restrictSubfield h = restrictSubfield h' := by
    refine (hU U.K' (Fin j) (coordInSubfield hK) (isOrthonormalPBasis_coordInSubfield hK) U.K' (restrictSubfield h') (fun x => (norm_restrictSubfield h' x).le)).1
      (restrictSubfield h) (max c c') (max_lt hc1 hc1') (fun x => ?_) (fun i => ?_)
    · have e : restrictSubfield h x - restrictSubfield h' x = (restrictSubfield h x - x) - (restrictSubfield h' x - x) := by ring
      rw [e]
      exact (norm_sub_le_max _ _).trans (max_le
        ((hc x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        ((hc' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
    · apply Subtype.ext
      rw [coe_restrictSubfield, coe_restrictSubfield]
      exact (apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi i).trans (apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi' i).symm
  have hAA : (U.AA : Set P) = closure (combinationSubring U.K' (rangeSubring η) : Set P) := by rw [← hA]; rfl
  have := ringHom_ext_of_isometry U.AA hAA δ.toRingHom δ'.toRingHom h.iso h'.iso (fun y hy => ?_) (fun y hy => ?_)
  · exact RingEquiv.ext fun y => congrArg (fun φ : U.AA →+* U.AA => φ y) this
  · have := congrArg (fun φ : U.K' →+* U.K' => ((φ ⟨y, hy⟩ : U.K') : P)) hres
    exact Subtype.ext this
  · obtain ⟨g, hg⟩ := hy
    have : y = ⟨η g, U.hL g⟩ := Subtype.ext hg.symm
    rw [this]; show δ _ = δ' _; rw [h.fixes_range, h'.fixes_range]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
