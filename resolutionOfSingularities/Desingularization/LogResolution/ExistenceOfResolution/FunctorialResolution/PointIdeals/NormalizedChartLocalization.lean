import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.TowerCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.BlowupLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.ChartLocalizationCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.PrincipalChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesOnBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSectionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.NormalizedChartLocalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.stalk_element_eq_germ_fraction {W : Scheme.{u}} {O : W.Opens} (hO : IsAffineOpen O) (w : W) (hw : w ∈ O) {L : Type u} [CommRing L]
    (Ψ : W.presheaf.stalk w →+* L) (hΨ : Function.Bijective Ψ) (r : L) :
    ∃ n₁ n₂ : Γ(W, O), IsUnit (Ψ (W.presheaf.germ O w hw n₂)) ∧
      r * Ψ (W.presheaf.germ O w hw n₂) = Ψ (W.presheaf.germ O w hw n₁) := by
  obtain ⟨σ, rfl⟩ := hΨ.2 r
  have hloc := hO.isLocalization_stalk ⟨w, hw⟩
  let _ := TopCat.Presheaf.algebra_section_stalk W.presheaf (⟨w, hw⟩ : O)
  obtain ⟨⟨n₁, n₂⟩, rfl⟩ := IsLocalization.mk'_surjective (hO.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl σ
  refine ⟨n₁, n₂, ?_, ?_⟩
  · exact (IsLocalization.map_units (W.presheaf.stalk w) n₂).map Ψ
  · rw [← map_mul]
    congr 1
    exact IsLocalization.mk'_spec (W.presheaf.stalk w) n₁ n₂

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.germ_app_congr_of_eq {X Y : Scheme.{u}} {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (U : Y.Opens) (s : Γ(Y, U)) (x : X)
    (h₁ : x ∈ g₁ ⁻¹ᵁ U) (h₂ : x ∈ g₂ ⁻¹ᵁ U) :
    X.presheaf.germ _ x h₁ (g₁.app U s) = X.presheaf.germ _ x h₂ (g₂.app U s) := by
  subst h; rfl

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.normalized_blowup_chart_localization (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.NormalizedBlowupChartLocalization.{u} p := by
  intro sB Bs s X ρ hO D q _
  obtain ⟨f, hf1, hf2⟩ := D.exists_reduction_comm
  obtain ⟨-, -, -, JJ, Wm, m, ι, hNBl, hJJ, hι, hιm⟩ := hO
  have := hι
  have := D.chart_isOpenImmersion
  have := D.baseChart_isOpenImmersion
  have : IsNoetherian Bs.X.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup Bs.X
  have hIso : IsIso (m ∣_ JJ.support.compl) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.normalizedBlowup_isIso_off_centre Bs.X.V Wm JJ m hNBl (fun x => Bs.X.crs.2.2.2.2.1 x)
  set A := D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}
  set R := D.chart.S ⧸ Ideal.span {D.chart.C.equation p}
  let q' : Spec (CommRingCat.of R) := (⟨q, inferInstance⟩ : PrimeSpectrum R)
  set z := D.chart.c q' with hz
  set w := ι z with hw
  let UB : Bs.X.V.affineOpens := ⟨D.baseChart.c ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion D.baseChart.c⟩
  have hρz : ρ z = D.baseChart.c (Spec.map (CommRingCat.ofHom f) q') := by
    rw [hz, ← Scheme.Hom.comp_apply, ← hf2, Scheme.Hom.comp_apply]
  have hwU : w ∈ m ⁻¹ᵁ UB.1 := by
    show m (ι z) ∈ D.baseChart.c ''ᵁ ⊤
    rw [← Scheme.Hom.comp_apply, hιm, hρz]
    exact ⟨_, trivial, rfl⟩
  obtain ⟨a, O, hOU, haJ, hOaff, hwO, hnzd, hdiv, hbd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.exists_principal_chart m JJ hNBl hIso UB w hwU
  let θ : D.baseChart.S →+* Γ(Bs.X.V, UB.1) := (D.baseChart.c.appIso ⊤).inv.hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp (Ideal.Quotient.mk _))
  have hθs : Function.Surjective θ := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ((D.baseChart.c.appIso ⊤).hom y))
    refine ⟨x, ?_⟩
    simp only [θ, RingHom.comp_apply, hx]
    simp
  obtain ⟨c, hc⟩ := hθs a
  let ψ : D.baseChart.S →+* Γ(Wm, O) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hOU).comp ((m.app UB.1).hom.comp θ)
  let Ψ : Wm.presheaf.stalk w →+* Localization.AtPrime q :=
    (Spec.stalkIso (CommRingCat.of R) q').hom.hom.comp ((D.chart.c.stalkMap q').hom.comp (ι.stalkMap z).hom)
  have hΨ : Function.Bijective Ψ :=
    (ConcreteCategory.bijective_of_isIso (Spec.stalkIso (CommRingCat.of R) q').hom).comp
      ((ConcreteCategory.bijective_of_isIso (D.chart.c.stalkMap q')).comp
        (ConcreteCategory.bijective_of_isIso (ι.stalkMap z)))
  let φ : Γ(Wm, O) →+* Localization.AtPrime q := Ψ.comp (Wm.presheaf.germ O w hwO).hom
  refine ⟨Γ(Wm, O), inferInstance, ψ, φ, c, ?_, ?_, ?_, ?_⟩
  · intro x
    have E0 : φ (ψ x) = Ψ (Wm.presheaf.germ (m ⁻¹ᵁ UB.1) w hwU ((m.app UB.1).hom (θ x))) := by
      simp only [φ, ψ, RingHom.comp_apply]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.germ_restrict]
    have hmem : q' ∈ (D.chart.c ≫ ι ≫ m) ⁻¹ᵁ UB.1 := hwU
    have E1 : Ψ (Wm.presheaf.germ (m ⁻¹ᵁ UB.1) w hwU ((m.app UB.1).hom (θ x))) =
        (Spec.stalkIso (CommRingCat.of R) q').hom ((Spec (CommRingCat.of R)).presheaf.germ _ q' hmem
          ((D.chart.c ≫ ι ≫ m).app UB.1 (θ x))) := by
      simp only [Ψ, RingHom.comp_apply]
      erw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply]
      rfl
    have hcomp : D.chart.c ≫ ι ≫ m = Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c := by rw [hιm, hf2]
    have hmem' : q' ∈ (Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c) ⁻¹ᵁ UB.1 := hcomp ▸ hmem
    have E2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.germ_app_congr_of_eq hcomp UB.1 (θ x) q' hmem hmem'
    have hV : Spec.map (CommRingCat.ofHom f) q' ∈ D.baseChart.c ⁻¹ᵁ UB.1 := hmem'
    have hχ : (D.baseChart.c.app UB.1).hom (θ x) = ((Spec (CommRingCat.of A)).presheaf.map
        (eqToHom (D.baseChart.c.preimage_image_eq ⊤)).op).hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (Ideal.Quotient.mk _ x)) := by
      have := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (Ideal.Quotient.mk _ x)))
        (Scheme.Hom.appIso_inv_app D.baseChart.c ⊤)
      exact this
    have E3 : (Spec (CommRingCat.of R)).presheaf.germ _ q' hmem'
        ((Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c).app UB.1 (θ x)) =
        (Spec (CommRingCat.of R)).presheaf.germ ⊤ q' trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (f (Ideal.Quotient.mk _ x))) := by
      have e1 : (Spec (CommRingCat.of R)).presheaf.germ _ q' hmem'
          ((Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c).app UB.1 (θ x)) =
          (Spec (CommRingCat.of R)).presheaf.germ (Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ (D.baseChart.c ⁻¹ᵁ UB.1)) q' hV
          ((Spec.map (CommRingCat.ofHom f)).app (D.baseChart.c ⁻¹ᵁ UB.1) ((D.baseChart.c.app UB.1).hom (θ x))) := rfl
      rw [e1, hχ, ← Scheme.Hom.germ_stalkMap_apply (Spec.map (CommRingCat.ofHom f)) _ q' hV]
      erw [TopCat.Presheaf.germ_res_apply]
      erw [Scheme.Hom.germ_stalkMap_apply (Spec.map (CommRingCat.ofHom f)) ⊤ q' trivial]
      have e2 := congrArg (fun φ => φ.hom (Ideal.Quotient.mk (Ideal.span {D.baseChart.C.equation p}) x))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e2
      erw [← e2]
      rfl
    have E4 : (Spec.stalkIso (CommRingCat.of R) q').hom ((Spec (CommRingCat.of R)).presheaf.germ ⊤ q' trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (f (Ideal.Quotient.mk _ x)))) =
        algebraMap R _ (f (Ideal.Quotient.mk _ x)) := by
      have := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (f (Ideal.Quotient.mk _ x))))
        (Spec.germ_stalkMapIso_hom (R := CommRingCat.of R) (x := q'))
      simpa using this
    have hf1x : f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (D.baseLift.L.Φ x) := RingHom.congr_fun hf1 x
    rw [E0, E1, E2, E3, E4, hf1x]
  · intro n
    obtain ⟨k, h₀, e⟩ := hbd n
    obtain ⟨h, rfl⟩ := hθs h₀
    refine ⟨k, h, ?_⟩
    simp only [ψ, RingHom.comp_apply, hc]
    exact e
  · have hxπ : θ (∏ i, D.baseChart.C.coord i ^ D.baseChart.C.α i) ∈ Bs.X.π.ideal UB := by
      have h1 : Ideal.Quotient.mk (Ideal.span {D.baseChart.C.equation p}) (∏ i, D.baseChart.C.coord i ^ D.baseChart.C.α i) ∈
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Bs.X.π.comap D.baseChart.c) := by
        rw [D.baseChart_isStrict.2.2.2.2.1]; exact Ideal.subset_span (Set.mem_singleton _)
      obtain ⟨s0, hs0, hs0e⟩ := h1
      have hs0' := (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion Bs.X.π D.baseChart.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A)) ▸ hs0
      have hs0v : s0 = (Scheme.ΓSpecIso (CommRingCat.of A)).inv
          (Ideal.Quotient.mk _ (∏ i, D.baseChart.C.coord i ^ D.baseChart.C.α i)) := by
        rw [← hs0e]
        exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of A)) s0).symm
      rw [hs0v] at hs0'
      exact hs0'
    have hrad : θ (∏ i, D.baseChart.C.coord i ^ D.baseChart.C.α i) ∈ (JJ.ideal UB).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨hJP, hP⟩
      have hyU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem UB ⟨P, hP⟩
      have hyJ : UB.2.fromSpec ⟨P, hP⟩ ∈ JJ.support := by
        refine (Scheme.IdealSheafData.mem_support_iff_of_mem (I := JJ) hyU).2 ?_
        rw [Scheme.mem_zeroLocus_iff]
        intro g hg
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem_basicOpen_iff]
        exact not_not.2 (hJP hg)
      have h2 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := Bs.X.π) hyU).1 (hJJ hyJ)
      rw [Scheme.mem_zeroLocus_iff] at h2
      have h3 := h2 _ hxπ
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem_basicOpen_iff] at h3
      exact not_not.1 h3
    obtain ⟨k, hk⟩ := hrad
    obtain ⟨g, hg⟩ := hdiv _ hk
    refine ⟨k, g, ?_⟩
    simp only [ψ, RingHom.comp_apply]
    rw [← map_pow, ← map_pow, hg, hc, mul_comm]
  · intro x
    obtain ⟨n₁, n₂, hu, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.stalk_element_eq_germ_fraction hOaff w hwO Ψ hΨ (algebraMap R _ (Ideal.Quotient.mk _ x))
    exact ⟨n₁, n₂, hu, he⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.NormalizedChartLocalization
