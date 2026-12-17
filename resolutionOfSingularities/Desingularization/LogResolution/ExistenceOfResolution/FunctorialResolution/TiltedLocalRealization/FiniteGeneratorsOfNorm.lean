import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.HenselianTiltLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.FiniteGeneratorsOfNorm
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_finite_generators_norm {S : Type u} [CommRing S] [IsNoetherianRing (S ⧸ Ideal.span {((p : ℕ) : S)})] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S)
    (Jb : tb.Vb.X.IdealSheafData) :
    ∃ G : Finset (S ⧸ Ideal.span {((p : ℕ) : S)}), (0 : S ⧸ Ideal.span {((p : ℕ) : S)}) ∈ G ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
        (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point τb) Jb = ((G.sup fun g => Vp.v (τb g) : ℝ≥0) : ℝ) := by
  classical
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (Jb.comap tb.e.inv)
  obtain ⟨G₀, hG₀⟩ := (IsNoetherian.noetherian I : I.FG)
  refine ⟨insert 0 G₀, Finset.mem_insert_self _ _, fun O _ _ _ Vp τb => ?_⟩
  have hspan : I = Ideal.span ((insert 0 G₀ : Finset _) : Set (S ⧸ Ideal.span {((p : ℕ) : S)})) := by
    rw [← hG₀, Finset.coe_insert, Ideal.span_insert_zero]
  have hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Jb.comap (tb.point τb)) = ((I.map τb : Ideal O) : Set O) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point
    rw [Scheme.IdealSheafData.comap_comp, hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt
  rw [hset]
  have hmap : I.map τb = Ideal.span ((fun g => τb g) '' ((insert 0 G₀ : Finset _) : Set _)) := by
    rw [hspan, Ideal.map_span]
  refine le_antisymm (csSup_le ⟨((Vp.v 0 : ℝ≥0) : ℝ), 0, (I.map τb).zero_mem, rfl⟩ ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, hmap] at ha
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_sup_of_mem_span Vp.v Vp.le_one _ _ ha
  · have hbdd : BddAbove ((fun a : O => (Vp.v a : ℝ)) '' (I.map τb : Set O)) :=
      ⟨1, by rintro _ ⟨a, -, rfl⟩; exact_mod_cast Vp.le_one a⟩
    obtain ⟨g, hg, hgmax⟩ := Finset.exists_max_image (insert 0 G₀) (fun g => Vp.v (τb g))
      ⟨0, Finset.mem_insert_self _ _⟩
    have hsup : ((insert 0 G₀).sup fun g => Vp.v (τb g)) = Vp.v (τb g) :=
      le_antisymm (Finset.sup_le hgmax) (Finset.le_sup (f := fun g => Vp.v (τb g)) hg)
    rw [hsup]
    refine le_csSup hbdd ⟨τb g, ?_, rfl⟩
    exact Ideal.mem_map_of_mem τb (by rw [hspan]; exact Ideal.subset_span hg)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.FiniteGeneratorsOfNorm
