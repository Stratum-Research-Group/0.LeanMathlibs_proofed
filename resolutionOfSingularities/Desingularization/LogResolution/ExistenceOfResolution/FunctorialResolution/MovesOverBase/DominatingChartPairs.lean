import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.AwayDomainPair
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.DropChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.StrictDropChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.QuotientMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.ReductionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.InverseChartIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IsomorphismConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.ChartPairs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.EtaleDeformationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartInvariant.RigidInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.StrictChartExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.DominatingChartPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.dominating_chart_pairs_of_strict_charts (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsChartPairWithDomainFibers.{u} p := by
  intro sB Bs s X ρ hO _ _ z hz
  obtain ⟨χ, L, γ, χB, LB, γB, Ψ, hχ, hoi, hχB, hoiB, ⟨f, hf1, hf2⟩, ⟨w, hw⟩⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.exists_chartPair hS hO.2.1 z hz
  classical
  let w' : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}) := w
  let Q : Ideal χ.S := w'.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hmemQ : ∀ a : χ.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) a ∈ w'.asIdeal ↔ a ∈ Q := fun a => Iff.rfl
  have hFQ : χ.C.equation p ∈ Q := by
    rw [← hmemQ, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))]
    exact zero_mem _
  have hxQ : (∏ i, χ.C.coord i ^ χ.C.α i) ∈ Q := by
    have hw2 : w ∈ (X.π.comap χ.c).support := by
      rw [Scheme.IdealSheafData.support_comap]
      show χ.c.base w ∈ (X.π.support : Set X.V)
      rw [hw]; exact hz
    obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (X.π.comap χ.c)
    have hJ' : J = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ l, χ.C.coord l ^ χ.C.α l)} := by
      have := hχ.2.2.2.2.1
      rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf] at this
      exact SetLike.coe_injective this
    rw [hJ, hJ'] at hw2
    exact (hmemQ _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.mem_of_mem_support_span_singleton _ w hw2)
  have hpQ : ((p : ℕ) : χ.S) ∈ Q := by
    have e : ((p : ℕ) : χ.S) = χ.C.equation p + (∏ i, χ.C.coord i ^ χ.C.α i) * χ.C.g := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]; ring
    rw [e]
    exact Q.add_mem hFQ (Q.mul_mem_right _ hxQ)
  obtain ⟨G, hGQ, hdvd, hprime⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.exists_away_domain_pair (p := p) χ.C Q hpQ
  haveI : Algebra.Etale χ.S (Localization.Away G) := Algebra.Etale.of_isLocalizationAway G
  let K : Finset (Fin χ.n) := χ.C.xs.filter (fun i => χ.C.coord i ∉ Q)
  have hU : ∀ i ∈ K, IsUnit (algebraMap χ.S (Localization.Away G) (χ.C.coord i)) := fun i hi =>
    isUnit_of_dvd_unit (map_dvd _ (hdvd i (Finset.mem_filter.1 hi).2)) (IsLocalization.Away.algebraMap_isUnit G)
  have hd1 : IsDomain (Localization.Away G ⧸ Ideal.span {((p : ℕ) : Localization.Away G)}) := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.isDomain_away_quotient G _ Q hGQ hpQ hχ.1
    rwa [map_natCast] at h
  have hd2 : IsDomain (Localization.Away G ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ (Localization.Away G) K).equation p}) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_definingElement]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.isDomain_away_quotient G _ Q hGQ hFQ hχ.2.1
  have hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Localization.Away G, f.FiniteType := by
    obtain ⟨f0, hf0⟩ := hχ.2.2.1
    exact ⟨(algebraMap χ.S _).comp f0, RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hf0⟩
  have hstr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropSemistableChart_isStrict X χ L γ hχ (Localization.Away G) K hU hd1 hd2 hft
  have hA : @IsLocalization.Away _ _ G (Localization.Away G) _ (algebraMap χ.S (Localization.Away G)).toAlgebra := by
    rw [toAlgebra_algebraMap]
    exact Localization.isLocalization
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isLocalization_away_quotient G (χ.C.equation p) (algebraMap χ.S (Localization.Away G)) hA _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_definingElement χ (Localization.Away G) K) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K) (Ideal.quotientMap_comp_mk _)
  let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K (p := p)).toAlgebra
  have hoi2 : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropSemistableChart χ (Localization.Away G) K).c := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K)) ≫ χ.c)
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K (p := p)))) :=
      IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) G)
    infer_instance
  have hdisj : Disjoint (↑(Submonoid.powers (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) G)) :
      Set (χ.S ⧸ Ideal.span {χ.C.equation p})) ↑w'.asIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hGQ ((hmemQ _).1 (w'.isPrime.mem_of_pow_mem k hk))
  let w₂ : PrimeSpectrum (Localization.Away G ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ (Localization.Away G) K).equation p}) :=
    ⟨w'.asIdeal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) G)) _
        w'.asIdeal inferInstance hdisj⟩
  have hw₂ : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K))).base w₂ = w := by
    apply PrimeSpectrum.ext
    change Ideal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K) (w'.asIdeal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K)) = w'.asIdeal
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) G)) _
      inferInstance hdisj
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropSemistableChart χ (Localization.Away G) K, fun n => L n \ K, fun i : Fin χ.n => if i ∈ K then 0 else γ i, χB, LB, γB,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropLogLift χ (Localization.Away G) K hU Ψ, hstr, hoi2, hχB, hoiB,
    ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K).comp f, ?_, ?_⟩, ⟨w₂, ?_⟩, fun (i : Fin χ.n) (hi : i ∈ χ.C.xs \ K) => ?_⟩
  · change ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K).comp f).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ (Localization.Away G) K).equation p})).comp
        ((algebraMap χ.S (Localization.Away G)).comp Ψ.Φ)
    rw [RingHom.comp_assoc, hf1, ← RingHom.comp_assoc]
    exact RingHom.ext fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap_mk χ (Localization.Away G) K (Ψ.Φ x)
  · change Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K).comp f)) ≫ χB.c =
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K)) ≫ χ.c) ≫ ρ
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hf2, Category.assoc]
  · change χ.c.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ (Localization.Away G) K))).base w₂) = z
    rw [hw₂, hw]
  · have hi' := hi
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_not] at hi'
    have ht : χ.C.coord i ∈ Q := hi'.2 hi'.1
    have h := hprime i ht
    rw [Ideal.map_span, Set.image_pair, map_natCast] at h
    exact (Ideal.Quotient.isDomain_iff_prime _).2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.dominating_chart_pairs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsChartPairWithDomainFibers.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.dominating_chart_pairs_of_strict_charts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.strict_charts_exist p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_natural_chart_with_domain_quotients (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsChartPairWithDomainFibers.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftExists.{u} p) {sB : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) {s : ℕ}
    (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (hMC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V))
    (z : X.V) (hz : z ∈ (X.π.support : Set X.V)) :
    ∃ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ, z ∈ Set.range D.chart.c.base ∧
      ∀ i ∈ D.chart.C.xs, IsDomain (D.chart.S ⧸ Ideal.span {((p : ℕ) : D.chart.S), D.chart.C.coord i}) := by
  obtain ⟨χ, L, γ, χB, LB, γB, Ψ, hχ, hoi, hχB, hoiB, hf, hzr, hdx⟩ := hD sB Bs s X ρ hO hMC hE z hz
  let B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p χB.C 0 χ.C :=
    { L := Ψ, v := Fin.elim0, av := fun a => Fin.elim0 a, uv := Fin.elim0, uv_unit := fun a => Fin.elim0 a,
      hv := fun a => Fin.elim0 a }
  obtain ⟨S₁, _, ⟨G₀⟩⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.exists_etaleDeformationData B Bs.N
  obtain ⟨g, tS, uu, hge, htFF, htΦ, hu, hts, hus⟩ :=
    hL sB Bs s X ρ hO hMC hE χ L γ hχ hoi χB LB γB hχB hoiB B hf S₁ G₀
  obtain ⟨G⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.deformationData_of Bs.one_le_N G₀ g tS uu hge htFF htΦ hu hts hus
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.mk χ L γ hχ hoi χB LB γB hχB hoiB B hf S₁ G, hzr, hdx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.inverse_natural_chart_of_lift_pairs_rigidity (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftExists.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsChartPairWithDomainFibers.{u} p) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NaturalChartsRigidOverBase.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsNaturalChartWithInvolution.{u} p := by
  intro sB Bs s X ρ hO hMC hE z hz
  obtain ⟨D, hzr, hdx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_natural_chart_with_domain_quotients hD hL Bs X ρ hO hMC hE z hz
  exact ⟨D, hzr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartInvariant.invariant_of_rigid D hdx (hR sB Bs s X ρ hO hMC hE D)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.DominatingChartPairs
