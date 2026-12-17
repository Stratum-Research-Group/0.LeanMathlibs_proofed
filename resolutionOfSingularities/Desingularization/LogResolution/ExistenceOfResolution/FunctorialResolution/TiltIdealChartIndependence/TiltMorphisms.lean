import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ClosedPointValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.BallStability
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.TiltMorphisms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.hom_to_spec_prime_field_ext {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (a b : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p))) : a = b := by
  apply ext_to_Spec
  ext x
  have key : x = ((x.down.val : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) := by
    obtain ⟨y⟩ := x
    apply ULift.ext
    show y = (((y.val : ℕ) : ULift.{u} (ZMod p))).down
    rw [ULift.down_natCast]
    simp
  rw [key, map_natCast, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isNowhereDense_zeroLocus_singleton {R : Type u} [CommRing R] [IsDomain R] (f : R) (hf : f ≠ 0) :
    IsNowhereDense (PrimeSpectrum.zeroLocus {f} : Set (PrimeSpectrum R)) := by
  rw [(PrimeSpectrum.isClosed_zeroLocus _).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hb : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ interior (PrimeSpectrum.zeroLocus {f}) :=
    ((PrimeSpectrum.le_iff_specializes _ x).1 bot_le).mem_open isOpen_interior hx
  have h2 := interior_subset hb
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at h2
  exact hf ((Submodule.mem_bot R).1 h2)

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism {S S' : Type u} [CommRing S] [CommRing S'] (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S') (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S)
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')})) : tb'.Vb.X ⟶ tb.Vb.X :=
  tb'.e.hom ≫ Spec.map (CommRingCat.ofHom φb) ≫ tb.e.inv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.smooth_tiltMorphism {S S' : Type u} [CommRing S] [CommRing S'] (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S') (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S)
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (h : Smooth (Spec.map (CommRingCat.ofHom φb))) : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb φb) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.point_comp_tiltMorphism {O : Type u} [CommRing O] {S S' : Type u} [CommRing S] [CommRing S'] (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S')
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (τ : (S' ⧸ Ideal.span {((p : ℕ) : S')}) →+* O) : tb'.point τ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb φb = tb.point (τ.comp φb) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.preimage_column_tiltMorphism {n n' s : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S') (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S)
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')})) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S')
    (L : Fin s → Finset (Fin n)) (L' : Fin s → Finset (Fin n'))
    (h : ∀ m, (Spec.map (CommRingCat.ofHom φb)).base ⁻¹' (⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p C' l)
    (m : Fin s) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb φb).base ⁻¹' tb.colour C L m = tb'.colour C' L' m := by
  ext x
  have e : tb.e.hom.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb φb).base x) = (Spec.map (CommRingCat.ofHom φb)).base (tb'.e.hom.base x) := by
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism tb' tb φb ≫ tb.e.hom).base x = _
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tiltMorphism
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.colour, Set.mem_preimage]
  rw [e, ← h m, Set.mem_preimage]

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : S ⧸ Ideal.span {((p : ℕ) : S)} :=
  Ideal.Quotient.mk _ (∏ i, C.coord i ^ C.α i)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialZeroLocus {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : Set tb.Vb.X :=
  tb.e.hom.base ⁻¹' PrimeSpectrum.zeroLocus
    ({_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP (p := p) C} : Set (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)})))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomial_eval_residue {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ) = τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP C) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom
  simp only [RingHom.comp_apply, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tilt_iso_point {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (τ : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O)
    (x : Spec (CommRingCat.of O)) : tb.e.hom.base ((tb.point τ).base x) = (Spec.map (CommRingCat.ofHom τ)).base x := by
  show (tb.point τ ≫ tb.e.hom).base x = _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.exists_closed_point (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : ∃ x : Spec (CommRingCat.of O), IsClosed ({x} : Set (Spec (CommRingCat.of O))) := by
  have : Nontrivial O := ⟨⟨0, 1, fun h => by
    have := congrArg Vp.v h
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩
  obtain ⟨M, hM⟩ := Ideal.exists_maximal O
  exact ⟨⟨M, hM.isPrime⟩, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hM⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.closed_point_unique (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x y : Spec (CommRingCat.of O)) (hx : IsClosed ({x} : Set (Spec (CommRingCat.of O))))
    (hy : IsClosed ({y} : Set (Spec (CommRingCat.of O)))) : x = y := by
  apply PrimeSpectrum.ext
  ext b
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.mem_closedPoint_iff_valuation_lt_one Vp x hx b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.mem_closedPoint_iff_valuation_lt_one Vp y hy b]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isClosed_monomialZeroLocus {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialZeroLocus C tb) :=
  (PrimeSpectrum.isClosed_zeroLocus _).preimage tb.e.hom.base.hom.continuous

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.mem_monomialZeroLocus {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (y : tb.Vb.X) :
    y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialZeroLocus C tb ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP (p := p) C ∈ (tb.e.hom.base y).asIdeal := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialZeroLocus
  exact (PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isNowhereDense_preimage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {g : α → β}
    (hc : Continuous g) (ho : IsOpenMap g) {Z : Set β} (hZc : IsClosed Z) (hZ : IsNowhereDense Z) :
    IsNowhereDense (g ⁻¹' Z) := by
  rw [(hZc.preimage hc).isNowhereDense_iff]
  rw [hZc.isNowhereDense_iff] at hZ
  rw [Set.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 : g '' interior (g ⁻¹' Z) ⊆ interior Z :=
    interior_maximal (s := Z) (by rintro _ ⟨b, hb, rfl⟩; exact (interior_subset hb : b ∈ g ⁻¹' Z))
      (ho _ isOpen_interior)
  rw [hZ] at h1
  exact h1 ⟨a, ha, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isNowhereDense_monomialZeroLocus {n : ℕ} {S : Type u} [CommRing S] [IsDomain (S ⧸ Ideal.span {((p : ℕ) : S)})] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP (p := p) C ≠ 0) : IsNowhereDense (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialZeroLocus C tb) := by
  have : IsDomain (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)})) := inferInstanceAs (IsDomain (S ⧸ _))
  have hZ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isNowhereDense_zeroLocus_singleton (R := CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)})) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP (p := p) C) hf
  have hZc := PrimeSpectrum.isClosed_zeroLocus
    ({_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP (p := p) C} : Set (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)})))
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isNowhereDense_preimage tb.e.hom.base.hom.continuous tb.e.hom.isOpenEmbedding.isOpenMap hZc hZ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tilt_point_of_closed_point {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (τ0 : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O) (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ0)) (xm : Spec (CommRingCat.of O))
    (hxm : IsClosed ({xm} : Set (Spec (CommRingCat.of O)))) {O₁ : Type u} [CommRing O₁] [CharP O₁ p]
    [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁) (τ : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O₁)
    (hσ : ∀ x : Spec (CommRingCat.of O₁), IsClosed ({x} : Set (Spec (CommRingCat.of O₁))) →
      (tb.point τ).base x = (tb.point τ0).base xm)
    (hZ : ∃ x, (tb.point τ).base x ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialZeroLocus C tb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint at h0 ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomial_eval_residue] at h0 ⊢
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hZ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.mem_monomialZeroLocus, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tilt_iso_point] at hx
    intro h
    apply hx
    show τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP C) ∈ x.asIdeal
    rw [h]
    exact zero_mem _
  · obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.exists_closed_point V₁
    have e := congrArg tb.e.hom.base (hσ m hm)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tilt_iso_point, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.tilt_iso_point] at e
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.monomialModP (p := p) C ∈ ((Spec.map (CommRingCat.ofHom τ0)).base xm).asIdeal :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.mem_closedPoint_iff_valuation_lt_one Vp xm hxm _).2 h0.2
    rw [← e] at h1
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.mem_closedPoint_iff_valuation_lt_one V₁ m hm _).1 h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.TiltMorphisms
