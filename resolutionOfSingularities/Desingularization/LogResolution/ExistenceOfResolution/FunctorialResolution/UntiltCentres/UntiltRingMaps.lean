import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.CenteredValuations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.MapsOfChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ClosedCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.UntiltRingMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]
  {O₁ : Type u} [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁)
  {O₃ : Type u} [CommRing O₃] [CharP O₃ p] [PerfectRing O₃ p] (V₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₃)
  (f : O₁ →+* O₃) (hf : ∀ a, V₃.v (f a) = V₁.v a)

include hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isClosed_singleton_spec_map (x : Spec (CommRingCat.of O₃)) (hx : IsClosed ({x} : Set (Spec (CommRingCat.of O₃)))) :
    IsClosed ({(Spec.map (CommRingCat.ofHom f)).base x} : Set (Spec (CommRingCat.of O₁))) := by
  have hM₃ : (show PrimeSpectrum O₃ from x).asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hx
  have : Nontrivial O₁ := ⟨⟨0, 1, fun h => by
    have := congrArg V₁.v h; rw [map_zero, map_one] at this; exact zero_ne_one this⟩⟩
  obtain ⟨M, hM⟩ := Ideal.exists_maximal O₁
  have hle : M ≤ Ideal.comap f (show PrimeSpectrum O₃ from x).asIdeal := fun a ha =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_maximal_of_valuation_lt_one V₃ _ hM₃ _ (by rw [hf]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.valuation_lt_one_of_mem_ne_top V₁ M hM.ne_top a ha)
  have hP : (Ideal.comap f (show PrimeSpectrum O₃ from x).asIdeal).IsPrime := Ideal.IsPrime.comap f
  have e : Ideal.comap f (show PrimeSpectrum O₃ from x).asIdeal = M := (hM.eq_of_le hP.ne_top hle).symm
  show IsClosed ({PrimeSpectrum.comap f (show PrimeSpectrum O₃ from x)} : Set (PrimeSpectrum O₁))
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  show (Ideal.comap f (show PrimeSpectrum O₃ from x).asIdeal).IsMaximal
  rw [e]; exact hM

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isCentre_spec_map_comp {V Y : Scheme.{u}} (q : Y ⟶ V) (P : Spec (CommRingCat.of O₁) ⟶ V) (y : Y)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift q P y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift q (Spec.map (CommRingCat.ofHom f) ≫ P) y := by
  obtain ⟨P', hP', hcl⟩ := h
  refine ⟨Spec.map (CommRingCat.ofHom f) ≫ P', by rw [Category.assoc, hP'], fun x hx => ?_⟩
  rw [Scheme.Hom.comp_apply]
  exact hcl _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isClosed_singleton_spec_map V₁ V₃ f hf x hx)

omit hf in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.tilt_pt_comp {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O₁) :
    tb.point (f.comp τb) = Spec.map (CommRingCat.ofHom f) ≫ tb.point τb := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltRingMap (ξ : WittVector p O₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V₁ ξ →+* (WittVector p O₃ ⧸ Ideal.span {WittVector.map f ξ}) :=
  Ideal.quotientMap _ (WittVector.map f)
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_comap.2 (Ideal.subset_span rfl)))

omit hf in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltPoint_map {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ ((WittVector.map f).comp j) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltRingMap V₁ f (j (χ.C.equation p)))) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext s
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isClosed_singleton_spec_untiltRingMap (ξ : WittVector p O₁) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V₁ ξ) (hξ₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V₃ (WittVector.map f ξ))
    (x : Spec (CommRingCat.of (WittVector p O₃ ⧸ Ideal.span {WittVector.map f ξ})))
    (hx : IsClosed ({x} : Set (Spec (CommRingCat.of (WittVector p O₃ ⧸ Ideal.span {WittVector.map f ξ}))))) :
    IsClosed ({(Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltRingMap V₁ f ξ))).base x} :
      Set (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V₁ ξ)))) := by
  have hC₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V₁
  have hC₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V₃ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V₃
  have hx3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.closed_point_eq_maximal_ideal V₃ (WittVector.map f ξ) hC₃ hξ₃ x hx
  let Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V₁ ξ) := Ideal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltRingMap V₁ f ξ) (show PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V₃ (WittVector.map f ξ)) from x).asIdeal
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal V₁ ξ hC₁ hξ ≤ Q := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltRingMap V₁ f ξ (Ideal.Quotient.mk _ b) ∈ (show PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V₃ (WittVector.map f ξ)) from x).asIdeal
    rw [hx3, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff] at ha
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltRingMap V₁ f ξ (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (WittVector.map f b) :=
      Ideal.quotientMap_mk
    rw [e, (hC₃ _ hξ₃).1]
    rw [(hC₁ _ hξ).1] at ha
    exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltNorm_map_le V₁ V₃ f hf ξ b) ha
  have hQ : Q.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  have hMe := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.closed_point_eq_maximal_ideal V₁ ξ hC₁ hξ ⟨M, hM.isPrime⟩ ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hM)
  have hQe : Q = M := le_antisymm hQM (by rw [show M = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal V₁ ξ hC₁ hξ from hMe]; exact hle)
  show IsClosed ({PrimeSpectrum.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltRingMap V₁ f ξ) (show PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V₃ (WittVector.map f ξ)) from x)} :
    Set (PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V₁ ξ)))
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  show Q.IsMaximal
  rw [hQe]; exact hM

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.UntiltRingMaps
