import Desingularization.SemistableReduction.LevelSubgroups.SubfieldRestriction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : LevelData p η t j hj .top} {U : FrameSetting k p η j}

def coordinateInClosure (U : FrameSetting k p η j) (i : Fin j) : U.AA := ⟨U.u i, mem_affinoidRing_of_mem_coeffField U (U.u i).2⟩

noncomputable def displacement (U : FrameSetting k p η j) (δ : U.AA ≃+* U.AA) : ℝ := ⨆ i, ‖(δ (coordinateInClosure U i) : P) - U.u i‖

lemma displacement_nonneg (δ : U.AA ≃+* U.AA) : 0 ≤ displacement U δ := Real.iSup_nonneg fun _ => norm_nonneg _

lemma displacement_eq_iSup_baseCoords {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    displacement U δ = ⨆ i, ‖restrictSubfield h (U.u i) - U.u i‖ := rfl

lemma displacement_lt_one {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : displacement U δ < 1 := by
  obtain ⟨c, hc1, hc⟩ := h.near
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  refine lt_of_le_of_lt (Real.iSup_le (fun i => (hc _ (U.u i).2).trans ?_) hc0) (max_lt hc1 (by norm_num))
  have := norm_le_one_of_orthoPB U.opb i
  calc c * ‖((coordinateInClosure U i : U.AA) : P)‖ ≤ max c 0 * ‖((coordinateInClosure U i : U.AA) : P)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max c 0 * 1 := mul_le_mul_of_nonneg_left this hc0
    _ = max c 0 := mul_one _

variable (hU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hT : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p)
include hU hT

lemma norm_apply_sub_le_displacement_mul {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (y : U.AA) (hy : (y : P) ∈ U.K') :
    ‖(δ y : P) - y‖ ≤ displacement U δ * ‖(y : P)‖ := by
  have : CompleteSpace U.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  have := norm_apply_sub_le_iSup_mul_norm hU hT U.u U.opb (restrictSubfield h) hc1 hc ⟨y, hy⟩
  rw [← displacement_eq_iSup_baseCoords] at this
  exact this

lemma displacement_eq_iSup_baseCoordinateInSubfield (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    displacement U δ = ⨆ i, ‖restrictSubfield h (baseCoordinateInSubfield hK i) - baseCoordinateInSubfield hK i‖ := by
  have : CompleteSpace U.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  rw [displacement_eq_iSup_baseCoords h]
  exact le_antisymm (iSup_norm_apply_sub_le_iSup_of_orthoPB hU hT (baseCoordinateInSubfield hK) U.u (orthogonalPBasis_baseCoordinateInSubfield hK) U.opb (restrictSubfield h) hc1 hc)
    (iSup_norm_apply_sub_le_iSup_of_orthoPB hU hT U.u (baseCoordinateInSubfield hK) U.opb (orthogonalPBasis_baseCoordinateInSubfield hK) (restrictSubfield h) hc1 hc)

lemma displacement_eq_displacementNorm (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedBy Y U δ₀ δ) : displacement U δ = displacementNorm δ₀ := by
  rw [displacement_eq_iSup_baseCoordinateInSubfield hU hT hK h, displacementNorm]
  congr 1; ext i
  exact norm_apply_levelCoord_sub_of_isInducedBy hK hδ₀ hi i

lemma eq_of_isInducedBy (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (valueSubring η) = U.AA) {δ δ' : U.AA ≃+* U.AA}
    (h : IsAdmissibleAut Y U δ) (h' : IsAdmissibleAut Y U δ') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hi : IsInducedBy Y U δ₀ δ) (hi' : IsInducedBy Y U δ₀ δ') : δ = δ' := by
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  obtain ⟨c', hc1', hc'⟩ := exists_lt_one_norm_restrictSubfield_sub_le h'
  have hres : restrictSubfield h = restrictSubfield h' := by
    refine (hU U.K' (Fin j) (baseCoordinateInSubfield hK) (orthogonalPBasis_baseCoordinateInSubfield hK) U.K' (restrictSubfield h') (fun x => (norm_restrictSubfield h' x).le)).1
      (restrictSubfield h) (max c c') (max_lt hc1 hc1') (fun x => ?_) (fun i => ?_)
    · have e : restrictSubfield h x - restrictSubfield h' x = (restrictSubfield h x - x) - (restrictSubfield h' x - x) := by ring
      rw [e]
      exact (norm_sub_le_max _ _).trans (max_le
        ((hc x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        ((hc' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
    · apply Subtype.ext
      rw [coe_restrictSubfield, coe_restrictSubfield]
      exact (apply_levelCoord_of_isInducedBy hK hδ₀ hi i).trans (apply_levelCoord_of_isInducedBy hK hδ₀ hi' i).symm
  have hAA : (U.AA : Set P) = closure (combinationSubring U.K' (valueSubring η) : Set P) := by rw [← hA]; rfl
  have := ringHom_eq_of_isometry_of_eqOn U.AA hAA δ.toRingHom δ'.toRingHom h.iso h'.iso (fun y hy => ?_) (fun y hy => ?_)
  · exact RingEquiv.ext fun y => congrArg (fun φ : U.AA →+* U.AA => φ y) this
  · have := congrArg (fun φ : U.K' →+* U.K' => ((φ ⟨y, hy⟩ : U.K') : P)) hres
    exact Subtype.ext this
  · obtain ⟨g, hg⟩ := hy
    have : y = ⟨η g, U.hL g⟩ := Subtype.ext hg.symm
    rw [this]; show δ _ = δ' _; rw [h.apply_range_eq, h'.apply_range_eq]

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
