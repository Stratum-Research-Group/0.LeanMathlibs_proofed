import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ChartMapBirational
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalRingHomSurjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.OpenImmersionOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAlongEtale
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.CancellationOfDvrs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.RegularLocalRingAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.RegularLocalization
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.exists_fraction_of_isOpenImmersion {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] (f : B →+* A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] (P : PrimeSpectrum A) (x : A) :
    ∃ b c : B, f c ∉ P.asIdeal ∧ f c * x = f b := by
  obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.localRingHom_surjective_of_openImmersion f P (algebraMap A (Localization.AtPrime P.asIdeal) x)
  obtain ⟨⟨b, ⟨c, hc⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (M := (Ideal.comap f P.asIdeal).primeCompl)
    (S := Localization.AtPrime (Ideal.comap f P.asIdeal)) y
  have hy' : Localization.localRingHom (Ideal.comap f P.asIdeal) P.asIdeal f rfl
      (IsLocalization.mk' _ b (⟨c, hc⟩ : (Ideal.comap f P.asIdeal).primeCompl)) =
      algebraMap A (Localization.AtPrime P.asIdeal) x := hy
  rw [Localization.localRingHom_mk'] at hy'
  refine ⟨b, c, hc, ?_⟩
  have h1 := (IsLocalization.mk'_eq_iff_eq_mul).1 hy'
  have h2 : algebraMap A (Localization.AtPrime P.asIdeal) (f c * x) = algebraMap A _ (f b) := by
    rw [map_mul, mul_comm]; exact h1.symm
  exact IsLocalization.injective (Localization.AtPrime P.asIdeal)
    (Ideal.primeCompl_le_nonZeroDivisors P.asIdeal) h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.chart_birational_of_isIso_off_support {p : ℕ} [Fact p.Prime] {s sB : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (XB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p sB) (ρ : X.V ⟶ XB.V)
    (hπ : X.π = XB.π.comap ρ) (U : XB.V.Opens) (hU : (U : Set XB.V) = (XB.π.support : Set XB.V)ᶜ) [IsIso (ρ ∣_ U)]
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart XB.V p) [IsOpenImmersion χ.c] [IsOpenImmersion χB.c]
    [IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p})]
    (hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (f : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* (χ.S ⧸ Ideal.span {χ.C.equation p}))
    (hf2 : Spec.map (CommRingCat.ofHom f) ≫ χB.c = χ.c ≫ ρ)
    (u : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})) [hu : u.IsPrime]
    (hZ : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∉ u) (x : χ.S ⧸ Ideal.span {χ.C.equation p}) :
    ∃ a c, f c ∉ u ∧ f c * x = f a := by
  have hx0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.monomial_ne_zero_of_span_eq X χ hsp
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hx0
  have : IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i))) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have hlinj : Function.Injective (algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))) :=
    IsLocalization.injective _ hle
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom ((algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))).comp f))) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isOpenImmersion_of_off_center ρ X.π XB.π hπ U hU (Spec.map (CommRingCat.ofHom (algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i))))) ≫ χ.c) χB.c _ ?_ ?_
    · rw [show CommRingCat.ofHom ((algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})
          (∏ i, χ.C.coord i ^ χ.C.α i)))).comp f) = CommRingCat.ofHom f ≫ CommRingCat.ofHom (algebraMap _ _) from rfl,
        Spec.map_comp, Category.assoc, hf2, Category.assoc]
    · intro y hy
      have h1 : (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (Ideal.Quotient.mk
          (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))))) y ∈ (X.π.comap χ.c).support := by
        rw [Scheme.IdealSheafData.support_comap]; exact hy
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le] at h1
      have h2 : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) := by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff, hsp]
        exact Ideal.subset_span (Set.mem_singleton _)
      have h3 := h1 h2
      let y' : PrimeSpectrum (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})
        (∏ i, χ.C.coord i ^ χ.C.α i))) := y
      have h4 : algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))
          (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)) ∈ y'.asIdeal := h3
      exact y'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h4 (IsLocalization.Away.algebraMap_isUnit _))
  have hdisj : Disjoint (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)) :
      Set (χ.S ⧸ Ideal.span {χ.C.equation p})) (u : Set _) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hm
    exact hZ (hu.mem_of_pow_mem m hm)
  let P : PrimeSpectrum (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i))) :=
    ⟨u.map (algebraMap _ _), IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) _ u hu hdisj⟩
  have hP : P.asIdeal.comap (algebraMap _ _) = u :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers _) _ hu hdisj
  obtain ⟨a, c, hc, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.exists_fraction_of_isOpenImmersion ((algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)))).comp f) P
      (algebraMap _ _ x)
  refine ⟨a, c, fun hc' => hc ?_, hlinj ?_⟩
  · rw [RingHom.comp_apply, ← Ideal.mem_comap, hP]; exact hc'
  · simp only [RingHom.comp_apply] at h
    rw [map_mul, h]

variable {p : ℕ} [Fact p.Prime] {n nB N : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB 0 C}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.comap_deformationRestriction_eq (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1) (u : Ideal (S ⧸ Ideal.span {C.equation p})) :
    u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G) = (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg)).comap (algebraMap _ _) := by
  rw [Ideal.comap_comap]
  congr 1
  apply Ideal.Quotient.ringHom_ext
  ext z
  simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.isRegularLocalRing_localization_of_deformation (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1)
    (hC1 : ∀ (q : Ideal S) [q.IsPrime], C.equation p ∈ q → algebraMap S (Localization.AtPrime q) (C.equation p) ≠ 0)
    (hC2 : ∀ (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime], IsRegularLocalRing (Localization.AtPrime u))
    (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg))) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.isRegularLocalRing_atPrime_away_of_comap _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.comap_deformationRestriction_eq G g₀ hg u) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.quotientRegular_of_etaleRegular_of_mvPolynomialRegular _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.regularAscendsAlongEtale _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.mvPolynomialIsRegular p C CB B N G hC1 hC2 u)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_eq_zero_of_mem_span_prime {F : Type u} [CommRing F] (T : S →+* F) (hT1 : T (C.equation p) = 0) {z : S}
    (hz : z ∈ Ideal.span {C.equation p}) : T z = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  rw [map_mul, hT1, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_mul_eq_of_quotient_relation {F : Type u} [CommRing F] (T : S →+* F) (hT1 : T (C.equation p) = 0) (a c s : S)
    (h : Ideal.Quotient.mk (Ideal.span {C.equation p}) c * Ideal.Quotient.mk _ s = Ideal.Quotient.mk _ a) :
    T c * T s = T a := by
  have hmem : c * s - a ∈ Ideal.span {C.equation p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, h, sub_self]
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_eq_zero_of_mem_span_prime T hT1 hmem
  rw [map_sub, map_mul, sub_eq_zero] at h2
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.RegularLocalization
