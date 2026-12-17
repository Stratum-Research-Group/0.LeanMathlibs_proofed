import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ChartExistenceCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.MonomialRoots
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.StrictChartsFromLocalData
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.isIntegrallyClosed_of_regular_openImmersion {V : Scheme.{u}} (hreg : ∀ x : V, IsRegularLocalRing (V.presheaf.stalk x))
    {R : Type u} [CommRing R] [IsDomain R] (c : Spec (CommRingCat.of R) ⟶ V) [IsOpenImmersion c] :
    IsIntegrallyClosed R := by
  refine IsIntegrallyClosed.of_localization_maximal fun P _ _ => ?_
  let x : Spec (CommRingCat.of R) := ⟨P, inferInstance⟩
  have := hreg (c.base x)
  have : IsIso (c.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 x
  let e1 := (asIso (c.stalkMap x)).commRingCatIsoToRingEquiv
  let k : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of R)).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  let e2 := (IsLocalization.algEquiv x.asIdeal.primeCompl (Localization.AtPrime P)
    ((Spec (CommRingCat.of R)).presheaf.stalk x)).toRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime P) := IsRegularLocalRing.of_ringEquiv (e1.trans e2.symm)
  exact _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.comap_pow_of_bijective {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (hg : Function.Bijective g)
    (I : Ideal S) (r : ℕ) : (I ^ r).comap g = (I.comap g) ^ r := by
  conv_lhs => rw [← Ideal.map_comap_of_surjective g hg.2 I, ← Ideal.map_pow]
  exact Ideal.comap_map_of_bijective g hg

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalSectionsToRing (R : Type u) [CommRing R] : Γ(Spec (CommRingCat.of R), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1) →+* R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) : Ideal R :=
  (I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R)).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalSectionsToRing R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalSectionsToRing_bijective (R : Type u) [CommRing R] : Function.Bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalSectionsToRing R) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.bijective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdealOfSpec_eq {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal I : Set R) := by
  ext y
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal, SetLike.mem_coe]
  rw [Ideal.mem_map_iff_of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalSectionsToRing_bijective R).2]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal_comap_pow {V : Scheme.{u}} {R : Type u} [CommRing R] (c : Spec (CommRingCat.of R) ⟶ V)
    [IsOpenImmersion c] (I J : V.IdealSheafData) (r : ℕ) (h : ∀ U : V.affineOpens, I.ideal U ^ r = J.ideal U) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal (I.comap c) ^ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal (J.comap c) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal]
  rw [← Ideal.map_pow, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ← h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.comap_pow_of_bijective]
  exact ((c.appIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1).symm.commRingCatIsoToRingEquiv).bijective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.strict_charts_of_chart_cores (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.StrictChartCoresExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p := by
  intro V s π ι B hcrs U z hzU hz
  obtain ⟨χ, L, hoi, hz', hU, hd1, hd2, hft, hpi, hcol, hprime, hdiv⟩ := hC V s π B hcrs U z hzU hz
  refine ⟨χ, L, hoi, hz', hU, hd1, hd2, hft, hpi, hcol, ?_⟩
  intro Tm r0 _ hpow
  haveI := hoi
  haveI := hd2
  have hr : 0 < r0 := by
    rcases Nat.eq_zero_or_pos r0 with h0 | h0
    · exfalso
      let W : V.affineOpens := ⟨χ.c ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion χ.c⟩
      have hzW : z ∈ W.1 := by
        show z ∈ χ.c ''ᵁ ⊤
        rw [Scheme.Hom.image_top_eq_opensRange]
        show z ∈ (χ.c.opensRange : Set V)
        rw [Scheme.Hom.coe_opensRange]; exact hz'
      have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem hzW).1 hz
      have htop : π.ideal W = ⊤ := by rw [← hpow W, h0, pow_zero, Ideal.one_eq_top]
      rw [htop] at h1
      exact (Scheme.mem_zeroLocus_iff _ _ _).1 h1 1 Submodule.mem_top (by simpa using hzW)
    · exact h0
  have _hint := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.isIntegrallyClosed_of_regular_openImmersion hcrs.2.2.2.2.1 χ.c
  set A := χ.S ⧸ Ideal.span {χ.C.equation p}
  have hTP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal_comap_pow χ.c Tm π r0 hpow
  have hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdeal (π.comap χ.c) = Ideal.span {∏ i, (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord i)) ^ χ.C.α i} := by
    apply SetLike.ext'
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdealOfSpec_eq, hpi, map_prod]
    simp only [map_pow]
  obtain ⟨γ, hαγ, hTγ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_monomial_root_of_pow_eq (fun i => Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord i)) χ.C.xs χ.C.α
    χ.C.α_zero hprime hdiv r0 hr _ (hTP.trans hP)
  refine ⟨γ, hαγ, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.globalIdealOfSpec_eq, hTγ, map_prod]
  simp only [map_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.StrictChartsFromLocalData
