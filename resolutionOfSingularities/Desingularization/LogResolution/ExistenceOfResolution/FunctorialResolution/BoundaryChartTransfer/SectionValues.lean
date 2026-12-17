import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryZariskiCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.SectionValues
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.globalSectionsSpecIso_eval_congr {T : CommRingCat.{u}} {Z : Scheme.{u}} {f f' : Spec T ⟶ Z} (e : f = f') (U : Z.Opens)
    (h : f ⁻¹ᵁ U = ⊤) (h' : f' ⁻¹ᵁ U = ⊤) (t : Γ(Z, U)) :
    (Scheme.ΓSpecIso T).hom.hom (((Spec T).presheaf.map (homOfLE h.ge).op).hom ((f.app U).hom t)) =
      (Scheme.ΓSpecIso T).hom.hom (((Spec T).presheaf.map (homOfLE h'.ge).op).hom ((f'.app U).hom t)) := by
  subst e
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.germ_app_congr_of_eq {A Z : Scheme.{u}} {f f' : A ⟶ Z} (e : f = f') (U : Z.Opens) (x : A) (hx : x ∈ f ⁻¹ᵁ U)
    (hx' : x ∈ f' ⁻¹ᵁ U) (t : Γ(Z, U)) :
    (A.presheaf.germ (f ⁻¹ᵁ U) x hx).hom ((f.app U).hom t) = (A.presheaf.germ (f' ⁻¹ᵁ U) x hx').hom ((f'.app U).hom t) := by
  subst e
  rfl

section
variable {p : ℕ} [Fact p.Prime] {V Y : Scheme.{u}} (ρ : V ⟶ Y) (UB : Y.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)]
  {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χB.c]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.section_value_eq_function (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB)) (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB)
    (hgenV : genericPoint (ρ ⁻¹ᵁ UB) ∈ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)) (s : χB.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField MV (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) hgenV ((ρ.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s) := by
  set x' : (ρ ⁻¹ᵁ UB : Scheme.{u}) := genericPoint (ρ ⁻¹ᵁ UB)
  have E : (ρ ∣_ UB) ≫ UB.ι = (ρ ⁻¹ᵁ UB).ι ≫ ρ := morphismRestrict_ι ρ UB
  have hx1 : x' ∈ ((ρ ∣_ UB) ≫ UB.ι) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB := by rw [E]; exact hgenV
  have hx2 : (ρ ∣_ UB).base x' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB := hx1
  have h1 := hC x' ((UB : Scheme.{u}).presheaf.germ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) _ hx2 |>.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s))
  have h2 : MB.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField ((ρ ∣_ UB).base x')).hom
      (((UB : Scheme.{u}).presheaf.germ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) _ hx2).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s))) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField_germ MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) _ hx2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s)
  rw [← h2, ← h1, Scheme.Hom.germ_stalkMap_apply]
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField_germ MV ((ρ ∣_ UB) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) x' hx2 (((ρ ∣_ UB).app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s))
  change MV.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x').hom _) = _ at h3
  rw [h3]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField
  simp only [RingHom.comp_apply]
  congr 1
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.germ_app_congr_of_eq E (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) x' hx1 hgenV (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s)).symm

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltPoint_comp_eq (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (jB : χB.S →+* WittVector p O)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB) {ξ : WittVector p O} (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) :
    ∃ hB : Ideal.span {jB (χB.C.equation p)} = Ideal.span {ξ},
    (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) ≫ ρ =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {jB (χB.C.equation p)}) jB
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) ≫
        CommRingCat.ofHom (Ideal.quotEquivOfEq hB).toRingHom) ≫ χB.c := by
  obtain ⟨hI1, hI2⟩ := hI
  refine ⟨hI1.symm.trans h, ?_⟩
  have e : CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom =
      CommRingCat.ofHom (Ideal.quotEquivOfEq hI1).toRingHom ≫
        CommRingCat.ofHom (Ideal.quotEquivOfEq (hI1.symm.trans h)).toRingHom := by
    ext x
    simp [Ideal.quotEquivOfEq_mk]
  rw [e, Spec.map_comp, Category.assoc, Category.assoc, hI2]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Spec.map_comp, Category.assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.preimage_chartImage_eq_top (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (jB : χB.S →+* WittVector p O)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB) {ξ : WittVector p O} (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) :
    (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) ⁻¹ᵁ (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) = ⊤ := by
  obtain ⟨hB, G⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltPoint_comp_eq ρ χB χ j jB hI h
  have : ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) ≫ ρ) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB = ⊤ := by
    rw [G, eq_top_iff]
    intro x _
    exact ⟨_, trivial, rfl⟩
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.section_value_eq_untilt (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (jB : χB.S →+* WittVector p O) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB) {ξ : WittVector p O}
    (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ})
    (hU : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) ⁻¹ᵁ (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) = ⊤)
    (s : χB.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)
      (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) hU ((ρ.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s)) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (Ideal.Quotient.mk _ (jB s)) := by
  obtain ⟨hB, G⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltPoint_comp_eq ρ χB χ j jB hI h
  have hU' : (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {jB (χB.C.equation p)}) jB
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) ≫
        CommRingCat.ofHom (Ideal.quotEquivOfEq hB).toRingHom) ≫ χB.c) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB = ⊤ := by
    rw [← G]
    exact hU
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue
  congr 1
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.globalSectionsSpecIso_eval_congr G (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) hU hU' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s)).trans
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections_eval χB _ hU' s).trans (by simp [Ideal.quotEquivOfEq_mk]))

end

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.SectionValues
