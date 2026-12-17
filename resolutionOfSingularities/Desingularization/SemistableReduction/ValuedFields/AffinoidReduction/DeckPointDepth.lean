import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LiftedPointsSubstitution
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma norm_add_add_le {F : Type*} [NormedField F] [IsUltrametricDist F] {x y z : F} {c : ℝ} (hx : ‖x‖ ≤ c)
    (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ c) : ‖x + y - z‖ ≤ c := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)) ?_)
  rwa [norm_neg]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

section
variable [IsUltrametricDist P]

lemma lift_sub (g h : series j P) (hg : IsBounded g) (hh : IsBounded h) :
    LiftedPoints L (g - h) (hasBoundedCoeffs_sub hg hh) = LiftedPoints L g hg - LiftedPoints L h hh :=
  Subtype.ext (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.lift_sub hj g h)

lemma supNorm_lift (g : series j P) (hg : IsBounded g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((LiftedPoints L g hg : L.O) : series n P) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g :=
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.supNorm_lift hj hg

end

noncomputable def deckPoint (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) (a : Fin j → E'.Q) (δ : Fin j → series j P)
    (hδ : ∀ m, IsBounded (δ m)) : Fin j → E'.Q :=
  fun m => Y.coordinate E' a (LiftedPoints L (δ m) (hδ m)) - E'.i (L.ξ (LiftedPoints L (X m) (hasBoundedCoeffs_X m)))

variable [IsUltrametricDist P]

lemma depth_le (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q] {a : Fin j → E'.Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ m, ‖a m‖ ≤ ρ) {δ : Fin j → series j P} (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m)) {d : ℝ}
    (hd : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m) ≤ d) (m : Fin j) :
    ‖deckPoint Y E' a δ (fun m => (hδ m).isBounded) m‖ ≤ max ρ d := by
  have hb : IsBounded (δ m) := (hδ m).isBounded
  have e1 : deckPoint Y E' a δ (fun m => (hδ m).isBounded) m =
      (Y.coordinate E' a (LiftedPoints L (δ m) hb) - E'.i (L.ξ (LiftedPoints L (δ m) hb))) +
        E'.i (L.ξ (LiftedPoints L (δ m - X m) (hasBoundedCoeffs_sub hb (hasBoundedCoeffs_X m)))) := by
    rw [lift_sub _ _ hb (hasBoundedCoeffs_X m), map_sub, map_sub]
    simp only [deckPoint]; ring
  rw [e1]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (supNorm_subst_sub_le Y E' hρ0 hρ1 ha _).trans ?_
    rw [supNorm_lift]
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m) ≤ 1 := supNorm_le zero_le_one (hδ m)
    exact (mul_le_of_le_one_right hρ0 this).trans (le_max_left _ _)
  · rw [E'.iso, L.ξ_iso, supNorm_lift]
    exact (hd m).trans (le_max_right _ _)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
