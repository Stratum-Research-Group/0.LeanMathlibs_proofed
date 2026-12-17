import Desingularization.SemistableReduction.PolydiscInvariance.TorusInvariantData
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCenter_of_le {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} (hSR : S ≤ R) (hη : η.HasCenter R) (hηS : η.HasCenter S)
    (hη₁ : η₁.HasCenter R) : η₁.HasCenter S := by
  refine ⟨le_trans hSR hη₁.1, fun f hf => ⟨(hη₁.2 f (hSR hf)).1, ?_⟩⟩
  have e : Desingularization.LogRegularModels.IsUnitIn R f ↔ Desingularization.LogRegularModels.IsUnitIn S f := by
    constructor
    · intro hu
      exact ExtendedPresentation.isUnitIn_of_toFun_eq_one hηS hf (ExtendedPresentation.toFun_eq_one_of_isUnitIn hη hu)
    · exact ExtendedPresentation.isUnitIn_of_le hSR
  rw [(hη₁.2 f (hSR hf)).2, e]

def recentre {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (h : η₁.HasCenter C.R) : LogCoordinateSystem η₁ :=
  { C with cen := h }

theorem exists_isCoordinateTranslation_extendsFixing (hR : RegularChartLogCoordCorrespondence k) (hGE : GaussExtensionProperties k) (hAU : CoordinateLineExtends k) {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {m₀ : ℝ}
    {η₁p : Desingularization.LogRegularModels.SeminormPoint k (RatFunc K)} {R₁ : Subalgebra k (RatFunc K)} {R : Subalgebra k K} (hU : IsGaussExtensionToRatFunc η₁ m₀ η₁p R₁ R)
    (hm1 : m₀ < 1) (C : LogCoordinateSystem η) (hCR : C.R ≤ R) (hη : η.HasCenter R) (hη₁ : η₁.HasCenter R) (l : C.CoordinateIndex)
    (α : SeriesAlgHom k K Unit) (hax : C.IsCoordinateTranslation l α) :
    ∃ (C' : LogCoordinateSystem η₁p) (l' : C'.CoordinateIndex) (α' : SeriesAlgHom k (RatFunc K) Unit), C'.IsCoordinateTranslation l' α' ∧
      ExtendsFixing (toRatFunc k K) ![RatFunc.X] α α' ∧ IsDeformation α' := by
  set C₁ := recentre C (hasCenter_of_le hCR hη C.cen hη₁)
  have hres : IsRestriction (toRatFunc k K) η₁p η₁ := hU.gext.1
  obtain ⟨C', hr, hc, hd, -, hx, hy, hW⟩ := hR.adj C₁ (toRatFunc k K) ![RatFunc.X] isPureTranscendentalExtension_toRatFunc hres (fun a => by
    rw [Fin.fin_one_eq_zero a]
    refine ⟨?_, ?_⟩
    · rw [hU.top]; exact ExtendedPresentation.isUnitIn_top RatFunc.X_ne_zero
    · simp only [Matrix.cons_val_fin_one]; rw [hU.vX]; exact hm1)
  obtain ⟨α', hm, hext⟩ := (hGE.extM isPureTranscendentalExtension_toRatFunc).1 α hax.1
  exact ⟨C', liftCoordinateIndex hr hc hd l, α', hAU C₁ C' (toRatFunc k K) ![RatFunc.X] hr hc hd isPureTranscendentalExtension_toRatFunc hx hy hW l α α' hax hext, hext, hm⟩

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
