import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartMembership.GermMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.AlgebraParametrization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.DominationAndRadicals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.DivisibilityOfMonomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresUnderLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImageChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialFactorization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

open Scheme.IdealSheafData

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_monomial_mem_pulled_ideal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartMonomialMemPulledIdeal.{u} p := by
  intro sB Bs s X ρ hOv _hCl UB _ _ Kf _ _ _ MB MV B hP R hR χ L γ hoi hsub hgen hSt hgerm
  obtain ⟨-, hC, hX, hπ, -, -⟩ := hP
  obtain ⟨y, rfl⟩ := hR
  have hyW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartMembership.mem_chart_of_germ MV χ hoi hsub hgen y hgerm
  have := hoi
  show _ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback B.F.X B.F.π (MV.point y)
  rw [hX, hπ]
  obtain ⟨_, ⟨V, hV, rfl⟩, hνV, -⟩ := (UB : Scheme.{u}).isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((ρ ∣_ UB).base y)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUle⟩ := (ρ ⁻¹ᵁ UB : Scheme.{u}).isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ ((ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) ⊓ (ρ ∣_ UB) ⁻¹ᵁ V : (ρ ⁻¹ᵁ UB : Scheme.{u}).Opens) from ⟨hyW, hνV⟩)
    (((ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) ⊓ (ρ ∣_ UB) ⁻¹ᵁ V : (ρ ⁻¹ᵁ UB : Scheme.{u}).Opens)).isOpen
  have e : U ≤ (ρ ∣_ UB) ⁻¹ᵁ V := fun z hz => (hUle hz).2
  have eW : U ≤ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := fun z hz => (hUle hz).1
  set a : Γ((ρ ⁻¹ᵁ UB : Scheme.{u}), (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) :=
    ((ρ ⁻¹ᵁ UB).ι.app (χ.c ''ᵁ ⊤)).hom ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv
      (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i)))) with ha_def
  have ha : a ∈ (X.π.comap (ρ ⁻¹ᵁ UB).ι).ideal ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub⟩ := by
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_globalSectionsIdeal_comap_chart_iff X.π χ hsub _).1 ?_
    rw [hSt.2.2.2.2.1]
    exact Ideal.subset_span rfl
  have hcomap : X.π.comap (ρ ⁻¹ᵁ UB).ι = (Bs.X.π.comap UB.ι).comap (ρ ∣_ UB) := by
    rw [hOv.2.1, ← comap_comp, ← morphismRestrict_ι, comap_comp]
  rw [hcomap] at ha
  have ha' := ((Bs.X.π.comap UB.ι).comap (ρ ∣_ UB)).ideal_le_comap_ideal
    (U := ⟨U, hU⟩) (V := ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub⟩) eW ha
  rw [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le (Bs.X.π.comap UB.ι) (ρ ∣_ UB) ⟨V, hV⟩ ⟨U, hU⟩ e] at ha'
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField MV χ hoi hgen (∏ i, χ.C.coord i ^ χ.C.α i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField MV y
      (((ρ ⁻¹ᵁ UB : Scheme.{u}).presheaf.germ U y hyU).hom
        (((ρ ⁻¹ᵁ UB : Scheme.{u}).presheaf.map (homOfLE eW).op).hom a)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField_germ]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField, RingHom.comp_apply]
    rw [TopCat.Presheaf.germ_res_apply]
    rfl
  rw [key]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.mem_pullback_iff_mem_map_germ MB MV (ρ ∣_ UB) hC y (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.dominates_of_isFunctionFieldCompatible MB MV (ρ ∣_ UB) hC y)
    (Bs.X.π.comap UB.ι) ⟨V, hV⟩ hνV ⟨U, hU⟩ hyU e _).2 (Ideal.mem_map_of_mem _ ha')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_coordinates_unit_or_prime {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartCoordinatesUnitOrPrime.{u} p := by
  intro sB Bs s X ρ _ _ UB _ _ Kf _ _ _ MB MV B _ R hRsp χ L γ hoi hsub hgen _ hR l hl
  obtain ⟨y, rfl⟩ := hRsp
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.preimage_chartImage_isAffineOpen χ hoi hsub
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsImage MV _ hgen ≤ MV.point y := by
    rintro z ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection_surjective χ hoi hsub a
    exact hR x
  have hy := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.mem_of_sheafAlgebra_le MV hU hgen y hA
  obtain ⟨P, hP, hPe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.point_mem_spec_sectionsImage MV hU hy
  let g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField MV χ hoi hgen
  have hgA : ∀ x, g x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsImage MV _ hgen := fun x => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection χ hoi x, rfl⟩
  let gA : χ.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsImage MV _ hgen := g.codRestrict _ hgA
  have hgAs : Function.Surjective gA := by
    rintro ⟨z, a, rfl⟩
    obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection_surjective χ hoi hsub a
    exact ⟨x, rfl⟩
  have hker : ∀ x, g x = 0 → x ∈ Ideal.span {χ.C.equation p} := by
    intro x hx
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chartSection_eq_zero χ hoi hsub
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField_injective MV _ hgen
    rw [map_zero]; exact hx
  have hF0 : g (χ.C.equation p) = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.germ_prime_eq_zero MV χ hoi hgen
  have := hP
  let Q : Ideal χ.S := P.comap gA
  have hFQ : χ.C.equation p ∈ Q := by
    show gA (χ.C.equation p) ∈ P
    have : gA (χ.C.equation p) = 0 := Subtype.ext hF0
    rw [this]; exact P.zero_mem
  have hR2 : ∀ μ, μ ∉ Q → (g μ)⁻¹ ∈ MV.point y := by
    intro μ hμ
    rw [hPe, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff hP]
    exact ⟨1, gA μ, hμ, by simp [gA]⟩
  have hR3 : ∀ r ∈ MV.point y, ∃ s μ, μ ∉ Q ∧ r * g μ = g s := by
    intro r hr
    rw [hPe, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff hP] at hr
    obtain ⟨a, b, hb, rfl⟩ := hr
    obtain ⟨s, rfl⟩ := hgAs a
    obtain ⟨μ, rfl⟩ := hgAs b
    refine ⟨s, μ, hb, ?_⟩
    have hb0 : (gA μ : Kf) ≠ 0 := fun h0 => hb (by
      have : gA μ = 0 := Subtype.ext h0
      rw [this]; exact P.zero_mem)
    exact div_mul_cancel₀ _ hb0
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chart_parametrizes_algebra p χ.C g hker hF0 Q hFQ (MV.point y) hR hR2 hR3 l
    (Nat.one_le_iff_ne_zero.1 (χ.C.α_pos l hl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.monomials_factor_of_mem_and_params (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartMonomialMemPulledIdeal.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartCoordinatesUnitOrPrime.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialsFactorThroughChartCoordinates.{u} p := by
  intro sB Bs s X ρ hO hCl UB _ _ Kf _ _ _ MB MV B hP R hRsp χ L γ hoi hle hgen hS hR m hm
  obtain ⟨hmR, _, hπ⟩ := hm
  have hg := hA sB Bs s X ρ hO hCl UB Kf MB MV B hP R hRsp χ L γ hoi hle hgen hS hR
  obtain ⟨_, n, hn⟩ := hπ hg
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have hprod : ∏ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField MV χ hoi hgen (χ.C.coord l) ^ (χ.C.α l * n) = (r : Kf) * m := by
    have hr' : (r : Kf) * m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField MV χ hoi hgen (∏ i, χ.C.coord i ^ χ.C.α i) ^ n := by
      rw [← hr]; rfl
    rw [hr', map_prod, ← Finset.prod_pow]
    simp only [map_pow, pow_mul]
  classical
  obtain ⟨w, a, hw, ha, hm'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_monomial_of_mul_eq_monomial R (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField MV χ hoi hgen (χ.C.coord l)) (fun l => hR _)
    (fun l => χ.C.α l * n)
    (fun l hl => by
      have hx : l ∈ χ.C.xs := by
        by_contra hx; exact hl (by simp [χ.C.α_zero l hx])
      exact hB sB Bs s X ρ hO hCl UB Kf MB MV B hP R hRsp χ L γ hoi hle hgen hS hR l hx)
    m r hmR r.2 hprod
  refine ⟨w, a, hw, fun l hl => ?_, hm'⟩
  have := ha l
  simp only [χ.C.α_zero l hl, zero_mul] at this
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialFactorization
