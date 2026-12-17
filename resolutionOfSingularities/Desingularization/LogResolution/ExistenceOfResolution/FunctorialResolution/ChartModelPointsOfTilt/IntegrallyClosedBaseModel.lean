import Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.NormalizedBlowupPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.DominatedPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.ModelsOverPrimeField
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.TiltBaseModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.NormalizedBlowupsOfCoproducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafLocalGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImageChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImageSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.IntegrallyClosedBaseModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Pointwise

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.normalizedBlowupSet_mono {W W' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {J J' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (hW : W ⊆ W') (hJ : ∀ R ∈ W, J R = J' R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup W J ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup W' J' := by
  rintro R' ⟨R, hR, j, hj, hj0, A, hA, hR'A, hd⟩
  rw [hJ R hR] at hj hA
  exact ⟨R, hW hR, j, hj, hj0, A, hA, hR'A, hd⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_image_ideal_span {Rb R' : Subalgebra k K} (h : Rb ≤ R') (T : Set Rb) :
    Submodule.span R' (Rb.val '' (Ideal.span T : Set Rb)) = Submodule.span R' (Rb.val '' T) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have e : Rb.val (a • x) = (⟨((a : Rb) : K), h a.2⟩ : R') • Rb.val x := by
        simp [smul_eq_mul]; rfl
      rw [SetLike.mem_coe, e]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_image_pow {Rb R' : Subalgebra k K} (h : Rb ≤ R') (S T : Set Rb) (e : ℕ)
    (hT : Ideal.span T = Ideal.span S ^ e) :
    Submodule.span R' (Rb.val '' T) = (Submodule.span R' (Rb.val '' S)) ^ e := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_image_ideal_span h T, hT]
  have e1 : (Ideal.span S ^ e : Ideal Rb) = Ideal.span (S ^ e) := by
    rw [Ideal.span, Submodule.span_pow]
  rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_image_ideal_span h, Set.image_pow, Submodule.span_pow]

end

section
variable {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hb : Function.Bijective R.doubleChart.ιb)
  [IsDomain (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))]
  (hs : ∀ z : R.SpecialField, ∃ x y, z = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb x / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb y) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_apply_germ (h : genericPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) ∈ (⊤ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).Opens)) (a : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S, ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).φ (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).presheaf.germ ⊤ (genericPoint _) h).hom a) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))).hom.hom a) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specModelOverPrimeField_apply_germ (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)})) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField_injective R hb) hs
    (tb.e.inv ≫ tb.Vb.s) ((Scheme.ΓSpecIso _).hom.hom a)
  rw [← this]
  congr 2
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_point_mem (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).point x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.point_mem_spec_sectionsImage (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb) (isAffineOpen_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S)) (show x ∈ ⊤ from trivial)
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsImage (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb) ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem (show x ∈ ⊤ from trivial)) = R.doubleChart.Rb := by
    ext z
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_sectionsImage]
    constructor
    · rintro ⟨a, rfl⟩
      show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).φ _ ∈ _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_apply_germ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField_mem R hb _
    · intro hz
      obtain ⟨r, hr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.exists_tiltRingToField_eq R hb ⟨z, hz⟩
      refine ⟨(Scheme.ΓSpecIso _).inv.hom r, ?_⟩
      show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).φ _ = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_apply_germ]; simp [hr]
  rwa [hA] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_ideal (J : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).IdealSheafData) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).idealOfSheaf J ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).point x) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).point x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec J) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.idealOfSheaf_point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb) J (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) x trivial]
  congr 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_apply_germ R hb hs tb _ a).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_apply_germ R hb hs tb _ a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_isIntegrallyClosed (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R.doubleChart.Rb) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) : IsIntegrallyClosed ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).point x) := by
  obtain ⟨q, hq, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_point_mem R hb hs tb x
  rw [hx]
  have hle : R.doubleChart.Rb ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R.doubleChart.Rb q := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isIntegrallyClosed_of_isNormal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isFractionRing_of_isFractionField fun z => ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt_of_isIntegral hq hC.2.2)
  obtain ⟨a, ha, b, hb', hb0, e⟩ := hC.2.1 z
  exact ⟨a, hle ha, b, hle hb', hb0, e⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.IntegrallyClosedBaseModel
