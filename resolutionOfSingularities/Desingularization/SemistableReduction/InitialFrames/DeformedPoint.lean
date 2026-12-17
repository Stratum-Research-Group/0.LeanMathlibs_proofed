import Desingularization.SemistableReduction.InitialFrames.TaylorPoint
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.DeckPoints
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma norm_add_sub_le_of_le {F : Type*} [NormedField F] [IsUltrametricDist F] {x y z : F} {c : ℝ} (hx : ‖x‖ ≤ c)
    (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ c) : ‖x + y - z‖ ≤ c := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)) ?_)
  rwa [norm_neg]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

section
variable [IsUltrametricDist P]

lemma extendVarsBounded_sub (g h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) :
    extendVarsBounded L (g - h) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hh) = extendVarsBounded L g hg - extendVarsBounded L h hh :=
  Subtype.ext (Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension.extendVars_sub hj g h)

lemma supNorm_extendVarsBounded (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm ((extendVarsBounded L g hg : L.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = Desingularization.NonarchimedeanAnalysis.supNorm g :=
  Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension.supNorm_extendVars hj hg

end

noncomputable def deformedPoint (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (a : Fin j → E'.Q) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) : Fin j → E'.Q :=
  fun m => Y.taylorPoint E' a (extendVarsBounded L (δ m) (hδ m)) - E'.i (L.ξ (extendVarsBounded L (X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)))

variable [IsUltrametricDist P]

lemma norm_deformedPoint_le (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {a : Fin j → E'.Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ m, ‖a m‖ ≤ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m)) {d : ℝ}
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ d) (m : Fin j) :
    ‖deformedPoint Y E' a δ (fun m => (hδ m).hasBoundedCoeffs) m‖ ≤ max ρ d := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m) := (hδ m).hasBoundedCoeffs
  have e1 : deformedPoint Y E' a δ (fun m => (hδ m).hasBoundedCoeffs) m =
      (Y.taylorPoint E' a (extendVarsBounded L (δ m) hb) - E'.i (L.ξ (extendVarsBounded L (δ m) hb))) +
        E'.i (L.ξ (extendVarsBounded L (δ m - X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)))) := by
    rw [extendVarsBounded_sub _ _ hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), map_sub, map_sub]
    simp only [deformedPoint]; ring
  rw [e1]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (norm_taylorPoint_sub_embedding_le Y E' hρ0 hρ1 ha _).trans ?_
    rw [supNorm_extendVarsBounded]
    have : Desingularization.NonarchimedeanAnalysis.supNorm (δ m) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m)
    exact (mul_le_of_le_one_right hρ0 this).trans (le_max_left _ _)
  · rw [E'.iso, L.ξ_iso, supNorm_extendVarsBounded]
    exact (hd m).trans (le_max_right _ _)

end
end Desingularization.SemistableReduction.AffinoidFrames.DeckPoints
