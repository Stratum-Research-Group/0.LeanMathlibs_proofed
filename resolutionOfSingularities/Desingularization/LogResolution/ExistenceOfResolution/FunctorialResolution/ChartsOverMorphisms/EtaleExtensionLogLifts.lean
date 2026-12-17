import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S''] [Algebra.Etale χ.S S'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk (x : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'' (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap χ.S S'' x) :=
  Ideal.quotientMap_mk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleModPMap_mk (x : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleModPMap χ S'' (p := p) (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap χ.S S'' x) :=
  Ideal.quotientMap_mk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.algebraMap_monomial (e : Fin χ.n → ℕ) :
    algebraMap χ.S S'' (∏ i, χ.C.coord i ^ e i) = ∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').coord i ^ e i := by
  simp only [map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_map : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'')) ≫ χ.c := rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_isStrict {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n))
    (γ : Fin χ.n → ℕ) (h : χ.IsStrictWithColours X L γ) (S'' : Type u) [CommRing S''] [Algebra χ.S S''] [Algebra.Etale χ.S S'']
    (hd1 : IsDomain (S'' ⧸ Ideal.span {((p : ℕ) : S'')}))
    (hd2 : IsDomain (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}))
    (hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S'', f.FiniteType) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').IsStrictWithColours X L γ := by
  obtain ⟨-, -, -, hαγ, hπ, hT, hγ, hcol⟩ := h
  refine ⟨hd1, hd2, hft, hαγ, ?_, ?_, hγ, fun n => ⟨(hcol n).1, ?_⟩⟩
  · change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'')) ≫ χ.c)) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}) (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').coord i ^ χ.C.α i)} : Set (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}))
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq _ _ _ hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.algebraMap_monomial]
  · change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.Tm.comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'')) ≫ χ.c)) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}) (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').coord i ^ γ i)} : Set (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}))
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq _ _ _ hT, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.algebraMap_monomial]
  · change (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'')) ≫ χ.c).base ⁻¹' X.B n = ⋃ l ∈ L n,
      (Spec (CommRingCat.of (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}))).zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}))).inv
          (Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').coord l))}
    show (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S''))).base ⁻¹' (χ.c.base ⁻¹' X.B n) = _
    rw [(hcol n).2, Set.preimage_iUnion₂]
    refine Set.iUnion₂_congr fun l _ => ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk]
    rfl

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S''] [Algebra.Etale χ.S S'']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionLogLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'') where
  Φ := algebraMap χ.S S''
  a := fun i l => if i = l ∧ l ∈ χ.C.xs then 1 else 0
  a_zero := by
    intro i l hl
    have hl' : l ∉ χ.C.xs := hl
    simp [hl']
  u := fun _ => 1
  u_unit := fun _ => isUnit_one
  hx := by
    intro i hi
    rw [mul_one, Finset.prod_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [hi, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord]
  v := 1
  v_unit := isUnit_one
  map_relation := by rw [one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining]
  wπ := 1
  wπ_unit := isUnit_one
  hπ := by rw [mul_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.algebraMap_monomial]; rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_over {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n))
    (S'' : Type u) [CommRing S''] [Algebra χ.S S''] [Algebra.Etale χ.S S''] (w'' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').Domain) (w : χ.Domain)
    (hw : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S''))).base w'' = w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X X (𝟙 X.V) χ L (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'') L w'' w := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionLogLift χ S'', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleModPMap χ S'', Ideal.quotientMap_comp_mk _, Ideal.quotientMap_comp_mk _, ?_, hw, ?_,
    fun m => ?_⟩
  · rw [Category.comp_id]; rfl
  · have : Etale (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleModPMap χ S'' (p := p)))) :=
      HasRingHomProperty.Spec_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_etaleModPMap χ S'')
    change Smooth (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleModPMap χ S'' (p := p))))
    infer_instance
  · rw [Set.preimage_iUnion₂]
    refine Set.iUnion₂_congr fun l _ => ?_
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus
    erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleModPMap_mk]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
