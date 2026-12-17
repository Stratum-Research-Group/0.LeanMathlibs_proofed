import Desingularization.LogResolution.AdditivePolynomials.DeckSubstitution
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}
  (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def evalTaylorHom [CompleteSpace P] (hK : Y.Kj = U.K') (z : Fin j → P) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    U.K' →+* P where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSubfieldHom hSt hK x)
  map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one z
  map_mul' x y := by simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hasBoundedCoeffs_taylorSubfieldHom hSt hK _) (hasBoundedCoeffs_taylorSubfieldHom hSt hK _)
  map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero z
  map_add' x y := by simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hasBoundedCoeffs_taylorSubfieldHom hSt hK _) (hasBoundedCoeffs_taylorSubfieldHom hSt hK _)

lemma evalTaylorHom_apply [CompleteSpace P] (hK : Y.Kj = U.K') (z : Fin j → P) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (x : U.K') :
    evalTaylorHom hSt hK z hz x = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSubfieldHom hSt hK x) := rfl

theorem comp_deckSubstitution_taylorSubfieldHom (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1)
    (x : U.K') : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x) = taylorSubfieldHom hSt hK (restrictSubfield h x) := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hra0 : 0 ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := le_max_right _ _
  have hra1 : max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 < 1 := max_lt hd (by norm_num)
  have hadm := isAdmissibleSubst_deckSubstitution hSt hK hδ₀ hd
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  have hbT : ∀ y, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSubfieldHom hSt hK y) := hasBoundedCoeffs_taylorSubfieldHom hSt hK
  have key : ∀ b : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b →
      Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x)) = Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h x)) := by
    intro b hb
    obtain ⟨ρb, hρb0, hρb1, hρb⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
    have hadm' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρb (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0)) (deckSubstitution hSt hK hδ₀) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hadm (le_max_right _ _)
    have hτb : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) = b m + Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)) :=
      fun m => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum b (X m + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)) = _
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (hbT _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hτb_le : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) - b m‖ ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := fun m => by
      rw [hτb, add_sub_cancel_left]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans
        (by rw [supNorm_taylorSubfieldHom]; exact norm_deckShiftSubfield_le hK hδ₀ m)
    have hτbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) := fun m => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)‖ < 1
      have e : Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) = (Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) - b m) + b m := by ring
      rw [e]
      exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ((hτb_le m).trans_lt hra1) (hb m))
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm' (le_max_of_le_left hρb0) (max_lt hρb1 hra1)
      (fun m => (hρb m).trans (le_max_left _ _)) (hbT x)]
    have hφn : ∀ y, ‖((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) y‖ ≤ ‖y‖ := fun y => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))‖ ≤ _
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans (by rw [supNorm_taylorSubfieldHom, norm_restrictSubfield])
    have hclose : ∀ y, ‖evalTaylorHom hSt hK _ hτbD y - ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) y‖ ≤
        max (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0) c * ‖y‖ := fun y => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) -
        Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))‖ ≤ _
      have e : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) -
          Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y)) =
          (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) - Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK y)) +
          (Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK y) - Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))) := by ring
      rw [e]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (norm_evalTsum_sub_evalTsum_le hτbD hb hra0 hτb_le (hbT y)).trans ?_
        rw [supNorm_taylorSubfieldHom]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (hbT _) (hbT _), ← map_sub]
        refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans ?_
        rw [supNorm_taylorSubfieldHom, norm_sub_rev]
        exact (hc y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hagree : ∀ i, evalTaylorHom hSt hK _ hτbD (coordInSubfield hK i) =
        ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) (coordInSubfield hK i) := by
      intro i
      show Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK (coordInSubfield hK i)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h (coordInSubfield hK i)))
      have hT : taylorSubfieldHom hSt hK (coordInSubfield hK i) = C (Y.uj i : P) + X i := by
        rw [taylorSubfieldHom_apply hSt hK _ ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ rfl, taylorBase_coeffCoords hSt i]
      rw [restrictSubfield_coordInSubfield hK h hδ₀ hi, map_add, hT, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hτbD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)) (hbT _),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, hτb]
      ring
    have := (hU U.K' (Fin j) (coordInSubfield hK) (isOrthonormalPBasis_coordInSubfield hK) P ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) hφn).1
      (evalTaylorHom hSt hK _ hτbD) _ (max_lt hra1 hc1) hclose hagree
    exact congrArg (fun φ : U.K' →+* P => φ x) this
  have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hra0 hra1.le (hbT x)
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField Y.T.big (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 (hbT _)) fun b hb => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hb1 (hbT _), key b hb, sub_self])

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
