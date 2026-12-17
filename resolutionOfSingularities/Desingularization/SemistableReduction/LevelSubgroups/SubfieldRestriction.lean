import Desingularization.SemistableReduction.LevelSubgroups.AdmissibleAutomorphisms
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma orthogonalPBasis_congr {P : Type u} [NormedField P] {p j : ℕ} {A B : Subfield P} (h : A = B) (u : Fin j → A)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (⟨u i, h ▸ (u i).2⟩ : B)) := by
  subst h
  exact hu

lemma X_castLE_eq_extendVars_X {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (m : Fin j) :
    (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = extendVars hj (X m) := by
  unfold extendVars
  rw [subst_X (hasSubst_X_castLE hj)]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : LevelData p η t j hj .top} {U : FrameSetting k p η j}

def restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : U.K' →+* U.K' where
  toFun x := ⟨δ ⟨x, mem_affinoidRing_of_mem_coeffField U x.2⟩, (h.stab _).1 x.2⟩
  map_one' := Subtype.ext (by
    have : (⟨((1 : U.K') : P), mem_affinoidRing_of_mem_coeffField U (1 : U.K').2⟩ : U.AA) = 1 := rfl
    simp only [this, map_one]; rfl)
  map_mul' x y := Subtype.ext (by
    have : (⟨((x * y : U.K') : P), mem_affinoidRing_of_mem_coeffField U (x * y).2⟩ : U.AA) =
      ⟨x, mem_affinoidRing_of_mem_coeffField U x.2⟩ * ⟨y, mem_affinoidRing_of_mem_coeffField U y.2⟩ := rfl
    simp only [this, map_mul]; rfl)
  map_zero' := Subtype.ext (by
    have : (⟨((0 : U.K') : P), mem_affinoidRing_of_mem_coeffField U (0 : U.K').2⟩ : U.AA) = 0 := rfl
    simp only [this, map_zero]; rfl)
  map_add' x y := Subtype.ext (by
    have : (⟨((x + y : U.K') : P), mem_affinoidRing_of_mem_coeffField U (x + y).2⟩ : U.AA) =
      ⟨x, mem_affinoidRing_of_mem_coeffField U x.2⟩ + ⟨y, mem_affinoidRing_of_mem_coeffField U y.2⟩ := rfl
    simp only [this, map_add]; rfl)

lemma coe_restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (x : U.K') :
    ((restrictSubfield h x : U.K') : P) = δ ⟨x, mem_affinoidRing_of_mem_coeffField U x.2⟩ := rfl

lemma exists_lt_one_norm_restrictSubfield_sub_le {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    ∃ c : ℝ, c < 1 ∧ ∀ x : U.K', ‖restrictSubfield h x - x‖ ≤ c * ‖x‖ := by
  obtain ⟨c, hc1, hc⟩ := h.near
  exact ⟨c, hc1, fun x => hc ⟨x, mem_affinoidRing_of_mem_coeffField U x.2⟩ x.2⟩

lemma norm_restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (x : U.K') : ‖restrictSubfield h x‖ = ‖x‖ :=
  h.iso ⟨x, mem_affinoidRing_of_mem_coeffField U x.2⟩

def baseCoordinateInSubfield (hK : Y.Kj = U.K') (i : Fin j) : U.K' := ⟨Y.uj i, hK ▸ (Y.uj i).2⟩

lemma orthogonalPBasis_baseCoordinateInSubfield (hK : Y.Kj = U.K') : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (baseCoordinateInSubfield (Y := Y) (U := U) hK) :=
  orthogonalPBasis_congr hK _ Y.opbj

lemma apply_levelCoord_of_isInducedBy (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedBy Y U δ₀ δ) (i : Fin j) :
    (δ ⟨Y.uj i, mem_affinoidRing_of_mem_coeffField U (baseCoordinateInSubfield hK i).2⟩ : P) = Y.ξ (ofBoundedBaseSeries Y (hδ₀.1.1 i).1.hasBoundedCoeffs) := by
  refine hi _ (ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)) _ (X i) rfl ?_ ?_
  · rw [coe_ofBoundedBaseSeries, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  · exact Y.uj_eq i _ (by rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_extendVars_X])

lemma levelCoord_eq_seriesEvaluation_X (i : Fin j) : (Y.uj i : P) = Y.ξ (ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) :=
  Y.uj_eq i _ (by rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_extendVars_X])

lemma norm_apply_levelCoord_sub_of_isInducedBy (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedBy Y U δ₀ δ) (i : Fin j) :
    ‖(δ ⟨Y.uj i, mem_affinoidRing_of_mem_coeffField U (baseCoordinateInSubfield hK i).2⟩ : P) - Y.uj i‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ i - X i) := by
  rw [apply_levelCoord_of_isInducedBy hK hδ₀ hi, levelCoord_eq_seriesEvaluation_X, ← RingHom.map_sub, Y.ξ_iso]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ i) := (hδ₀.1.1 i).1.hasBoundedCoeffs
  show Desingularization.NonarchimedeanAnalysis.supNorm (extendVars hj (δ₀ i) - extendVars hj (X i)) = _
  rw [← extendVars_sub, supNorm_extendVars hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i))]

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
