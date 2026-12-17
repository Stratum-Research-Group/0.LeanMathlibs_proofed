import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresUnderLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IdealNormBounds
universe u

open AlgebraicGeometry CategoryTheory Opposite NNReal

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_le_of_mem_spanIn (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (R : Subalgebra k K) (hR : ∀ r ∈ R, r ∈ P.R ∧ P.seminorm r ≤ 1) (G : Set K)
    (Bd : ℝ) (hBd : 0 ≤ Bd) (hG : ∀ g ∈ G, g ∈ P.R ∧ P.seminorm g ≤ Bd) :
    ∀ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R G, y ∈ P.R ∧ P.seminorm y ≤ Bd := by
  intro y hy
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨P.R.zero_mem, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_zero]; exact hBd⟩
  | add x z _ _ hx hz =>
    exact ⟨P.R.add_mem hx.1 hz.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_add_le_max P hx.1 hz.1).trans (max_le hx.2 hz.2)⟩
  | smul r x _ hx =>
    obtain ⟨hr1, hr2⟩ := hR r r.2
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨P.R.mul_mem hr1 hx.1, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P hr1 hx.1]
    exact (mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_nonneg P _) hr2).trans hx.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_le_of_mem_ideal_span (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {A : Type u} [CommRing A] (θ : A →+* K)
    (hθ : ∀ a, θ a ∈ P.R ∧ P.seminorm (θ a) ≤ 1) (T : Set A) (Bd : ℝ) (hBd : 0 ≤ Bd)
    (hT : ∀ t ∈ T, θ t ∈ P.R ∧ P.seminorm (θ t) ≤ Bd) :
    ∀ z ∈ Ideal.span T, θ z ∈ P.R ∧ P.seminorm (θ z) ≤ Bd := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => rw [map_zero]; exact ⟨P.R.zero_mem, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_zero]; exact hBd⟩
  | add x w _ _ hx hw =>
    rw [map_add]
    exact ⟨P.R.add_mem hx.1 hw.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_add_le_max P hx.1 hw.1).trans (max_le hx.2 hw.2)⟩
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul]
    obtain ⟨hr1, hr2⟩ := hθ r
    refine ⟨P.R.mul_mem hr1 hx.1, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P hr1 hx.1]
    exact (mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_nonneg P _) hr2).trans hx.2

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chart_section_eq' (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc)
    (a : Γ(Uc, Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤))) :
    ∃ s : χ.S, a = (Uc.ι.app (χ.c ''ᵁ ⊤)).hom ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ s))) := by
  have hiso : IsIso (Uc.ι.app (χ.c ''ᵁ ⊤)) :=
    Scheme.Hom.isIso_app _ _ (by rw [Scheme.Opens.opensRange_ι]; exact hsub)
  obtain ⟨f, rfl⟩ : ∃ f, (Uc.ι.app (χ.c ''ᵁ ⊤)).hom f = a :=
    ⟨(inv (Uc.ι.app (χ.c ''ᵁ ⊤))).hom a, by
      rw [← CommRingCat.comp_apply, IsIso.inv_hom_id]; rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r, (χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv r) = f :=
    ⟨(Scheme.ΓSpecIso _).hom ((χ.c.appIso ⊤).hom f), by simp⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨s, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_germ_le_of_chart_bound (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (j : χ.S →+* WittVector p O) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart M P χ j)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})] (K : X.IdealSheafData) (Bd : ℝ) (hBd0 : 0 ≤ Bd)
    (hBd : ∀ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c) → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ) ≤ Bd)
    (U : (Uc : Scheme.{u}).affineOpens) (hxU : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hR.1, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1)⟩ : (Uc : Scheme.{u})) ∈ U.1)
    (a : Γ(Uc, U.1)) (ha : a ∈ (K.comap Uc.ι).ideal U) :
    M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom (((Uc : Scheme.{u}).presheaf.germ U.1 _ hxU).hom a)) ∈ P.R ∧
      P.seminorm (M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom (((Uc : Scheme.{u}).presheaf.germ U.1 _ hxU).hom a))) ≤ Bd := by
  set xu : (Uc : Scheme.{u}) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hR.1, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1)⟩
  have hxA : xu ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_chartCentre M P χ hsub j hR
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := (Uc : Scheme.{u}).isBasis_affineOpens.exists_subset_of_mem_open
    (show xu ∈ ((U.1 ⊓ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) : (Uc : Scheme.{u}).Opens) : Set (Uc : Scheme.{u})) from ⟨hxU, hxA⟩)
    (U.1 ⊓ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)).2
  have hWU1 : W ≤ U.1 := fun z hz => (hWU hz).1
  have hWA : W ≤ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := fun z hz => (hWU hz).2
  let W' : (Uc : Scheme.{u}).affineOpens := ⟨W, hW⟩
  let A' : (Uc : Scheme.{u}).affineOpens := ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub⟩
  have hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.genericPoint_mem hxA
  have ha' := (K.comap Uc.ι).ideal_le_comap_ideal (U := W') (V := U) hWU1 ha
  rw [Ideal.mem_comap] at ha'
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hWU1) xu hxW a]
  set a' := ((Uc : Scheme.{u}).presheaf.map (homOfLE hWU1).op).hom a
  rw [← (K.comap Uc.ι).map_ideal (U := W') (V := A') hWA] at ha'
  let θ : Γ(Uc, W) →+* Kf := M.φ.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField xu).hom.comp ((Uc : Scheme.{u}).presheaf.germ W xu hxW).hom)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_le_of_mem_ideal_span P θ ?_ _ Bd hBd0 ?_ a' ha'
  · intro c
    have hm : θ c ∈ M.point xu := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_point_iff M).2 ⟨_, rfl⟩
    exact ⟨hC.1 hm, (hC.2 _ hm).1⟩
  · rintro t ⟨b, hb, rfl⟩
    have e1 : θ (((Uc : Scheme.{u}).presheaf.map (homOfLE hWA).op).hom b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M _ hgen b := by
      simp only [θ, RingHom.comp_apply]
      rw [TopCat.Presheaf.germ_res_apply]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkToField_germ M _ xu hxA b
    have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M _ hgen b ∈ P.R ∧ P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M _ hgen b) ≤ Bd := by
      obtain ⟨s, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chart_section_eq' χ hsub b
      have hs : Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_globalSectionsIdeal_comap_chart_iff K χ hsub s).2 hb
      obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_chartSectionFraction M P χ hsub hgen j hR s
      exact ⟨h1, h2 ▸ hBd s hs⟩
    exact e1 ▸ key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.idealNorm_eq_chartIdealNorm (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (j : χ.S →+* WittVector p O) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart M P χ j)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})] (K : X.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm M.pointSpace (M.idealOfSheaf (K.comap Uc.ι)) P = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j K := by
  set xu : (Uc : Scheme.{u}) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hR.1, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1)⟩
  have hxA : xu ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1
  have hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.genericPoint_mem hxA
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_chartCentre M P χ hsub j hR
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  set SA := {t | ∃ R ∈ M.pointSpace, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R ∧ ∃ f ∈ M.idealOfSheaf (K.comap Uc.ι) R, t = P.seminorm f}
  set SB := {r | ∃ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c) ∧
    r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ)}
  have hB1 : ∀ r ∈ SB, r ≤ 1 := by
    rintro r ⟨s, -, rfl⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp _ _
  have hSB0 : (0 : ℝ) ∈ SB := ⟨0, by
    rw [map_zero]; exact ⟨0, Ideal.zero_mem _, map_zero _⟩, by
    rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp hR.1,
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).2.2.2.2.1 0).2 (Ideal.zero_mem _)]; simp⟩
  have hBB : BddAbove SB := ⟨1, hB1⟩
  have hSBn : SB.Nonempty := ⟨0, hSB0⟩
  have hBd0 : 0 ≤ sSup SB := le_csSup hBB hSB0
  have hBd : ∀ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c) →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ) ≤ sSup SB := fun s hs => le_csSup hBB ⟨s, hs, rfl⟩
  have hA_le : ∀ t ∈ SA, t ≤ sSup SB := by
    rintro t ⟨R, hRsp, hCR, f, hfR, rfl⟩
    obtain ⟨x', rfl⟩ : ∃ x', M.point x' = R := hRsp
    obtain ⟨x'', hx'', hf⟩ := hfR
    have hC'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point x'') := hx''.symm ▸ hCR
    have hxx : x'' = xu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_unique M P hC'' hC
    subst hxx
    rw [← hx''] at hf
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_le_of_mem_spanIn P (M.point _) (fun r hr => ⟨hC.1 hr, (hC.2 r hr).1⟩) _ _ hBd0 ?_ f hf).2
    intro g hg
    simp only [Set.mem_iUnion, Set.mem_image] at hg
    obtain ⟨U, hU, a, ha, rfl⟩ := hg
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_germ_le_of_chart_bound M P χ hsub j hR K _ hBd0 hBd U hU a ha
  have hSAn : SA.Nonempty := ⟨0, M.point xu, ⟨xu, rfl⟩, hC, 0, ⟨xu, rfl, Submodule.zero_mem _⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_zero P).symm⟩
  have hBA : BddAbove SA := ⟨1, fun t ht => (hA_le t ht).trans (csSup_le hSBn hB1)⟩
  have hB_in_A : ∀ r ∈ SB, r ∈ SA := by
    rintro r ⟨s, hs, rfl⟩
    obtain ⟨-, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_chartSectionFraction M P χ hsub hgen j hR s
    refine ⟨M.point xu, ⟨xu, rfl⟩, hC, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s, ⟨xu, rfl, ?_⟩, h2.symm⟩
    apply Submodule.subset_span
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub⟩, hxA, _, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_globalSectionsIdeal_comap_chart_iff K χ hsub s).1 hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkToField_germ M _ xu hxA _⟩
  exact le_antisymm (csSup_le hSAn hA_le) (csSup_le hSBn (fun r hr => le_csSup hBA (hB_in_A r hr)))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IdealNormBounds
