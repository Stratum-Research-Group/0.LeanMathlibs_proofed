import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresUnderLocalization
universe u

open AlgebraicGeometry CategoryTheory Opposite NNReal

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isUnit_mul_inv_iff {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (a * b⁻¹) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a := by
  obtain ⟨hbR, hb0, hbi⟩ := hb
  constructor
  · rintro ⟨-, hz0, hzi⟩
    refine ⟨ha, fun h => hz0 (by rw [h, zero_mul]), ?_⟩
    have : a⁻¹ = (a * b⁻¹)⁻¹ * b⁻¹ := by
      rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    rw [this]; exact R.mul_mem hzi hbi
  · rintro ⟨-, ha0, hai⟩
    refine ⟨R.mul_mem ha hbi, mul_ne_zero ha0 (inv_ne_zero hb0), ?_⟩
    rw [mul_inv, inv_inv]; exact R.mul_mem hai hbR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_of_isLocalization (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {A R : Subalgebra k K} (hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalizationOf A R)
    (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1 ∧ (P.seminorm a = 1 ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R := by
  have key : ∀ z ∈ R, ∃ a ∈ A, z ∈ P.R ∧ P.seminorm z = P.seminorm a ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R z ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a) := by
    intro z hz
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 z hz
    obtain ⟨haP, -, -⟩ := hA a ha
    obtain ⟨hbP, -, hb1⟩ := hA b hb
    obtain ⟨-, hbi, hvb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.inv_mem_of_valuation_eq_one P hbP (hb1.2 hbu)
    refine ⟨a, ha, ?_, ?_, ?_⟩
    · rw [div_eq_mul_inv]; exact P.R.mul_mem haP hbi
    · rw [div_eq_mul_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P haP hbi, hvb, mul_one]
    · rw [div_eq_mul_inv]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isUnit_mul_inv_iff (hloc.1 ha) hbu
  refine ⟨fun z hz => (key z hz).choose_spec.2.1, fun z hz => ?_⟩
  obtain ⟨a, ha, -, hv, hu⟩ := key z hz
  obtain ⟨-, hle, h1⟩ := hA a ha
  rw [hv, hu, ← h1]
  exact ⟨hle, fun h => ne_of_lt h, fun h => lt_of_le_of_ne hle h⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_chartCentre (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (j : χ.S →+* WittVector p O) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart M P χ j)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hR.1, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1)⟩) := by
  have hxu : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hR.1, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1)⟩ : (Uc : Scheme.{u})) ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1
  have hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.genericPoint_mem hxu
  have hspec := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.point_mem_spec_chartOfOpen M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub) _ hxu
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_of_isLocalization P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hspec).2 ?_
  intro a ha
  obtain ⟨a', rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_chartOfOpen_iff M).1 ha
  obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chart_section_eq M χ hsub hgen a'
  rw [hs]
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_chartSectionFraction M P χ hsub hgen j hR s
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp _ _
  · rw [h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isUnit_chartSectionFraction_iff M P χ hsub j hR hgen s]; exact_mod_cast Iff.rfl

end
end

open AlgebraicGeometry CategoryTheory Opposite NNReal

section

section
variable {p : ℕ} [Fact p.Prime]
variable {X : Scheme.{u}} {Uc : X.Opens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.presheaf_map_self (V : X.Opens) (i : op V ⟶ op V) : X.presheaf.map i = 𝟙 _ := by
  rw [Subsingleton.elim i (𝟙 _), X.presheaf.map_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_ideal_restrict_iff_of_eq (K : X.IdealSheafData) (U V : X.affineOpens) (h : U ≤ V) (h' : V ≤ U) (f : Γ(X, V)) :
    (X.presheaf.map (homOfLE h).op).hom f ∈ K.ideal U ↔ f ∈ K.ideal V := by
  constructor
  · intro hf
    have := K.ideal_le_comap_ideal h' hf
    rw [Ideal.mem_comap, ← CommRingCat.comp_apply, ← Functor.map_comp] at this
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.presheaf_map_self] at this
    exact this
  · intro hf; exact K.ideal_le_comap_ideal h hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_globalSectionsIdeal_iff {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) (r : R) :
    r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I ↔ (Scheme.ΓSpecIso (CommRingCat.of R)).inv r ∈ I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of R)) y
    exact (congrArg (fun z => z ∈ I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R)) e).mpr hy
  · intro h
    exact ⟨_, h, by simp⟩

end

section
variable {p : ℕ} [Fact p.Prime]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ι_appIso_inv_apply (V : (Uc : Scheme.{u}).Opens) (x : Γ(X, Uc.ι ''ᵁ V)) :
    (Uc.ι.appIso V).inv.hom x = x := by
  rw [Scheme.Opens.ι_appIso]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_ideal_comap_ι_iff (K : X.IdealSheafData) (W : (Uc : Scheme.{u}).affineOpens) (x : Γ(Uc, W)) :
    x ∈ (K.comap Uc.ι).ideal W ↔ x ∈ K.ideal ⟨Uc.ι ''ᵁ W, W.2.image_of_isOpenImmersion Uc.ι⟩ := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion K Uc.ι W, Ideal.mem_comap]
  exact Iff.of_eq (congrArg (fun y => y ∈ K.ideal ⟨Uc.ι ''ᵁ W, W.2.image_of_isOpenImmersion Uc.ι⟩)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ι_appIso_inv_apply (W : (Uc : Scheme.{u}).Opens) x))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_globalSectionsIdeal_comap_chart_iff (K : X.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc)
    (s : χ.S) :
    Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c) ↔
      (Uc.ι.app (χ.c ''ᵁ ⊤)).hom ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ s))) ∈
        (K.comap Uc.ι).ideal ⟨Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub⟩ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_globalSectionsIdeal_iff]
  have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion K χ.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_ideal_comap_ι_iff K ⟨Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub⟩, h1]
  refine Iff.trans Ideal.mem_comap ?_
  have hle : Uc.ι ''ᵁ (Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) ≤ χ.c ''ᵁ ⊤ := Scheme.Hom.image_preimage_le _ _
  have hge : χ.c ''ᵁ ⊤ ≤ Uc.ι ''ᵁ (Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]; exact le_inf hsub le_rfl
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_ideal_restrict_iff_of_eq K ⟨_, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub).image_of_isOpenImmersion Uc.ι⟩
    ⟨_, (isAffineOpen_top _).image_of_isOpenImmersion χ.c⟩ hle hge
    ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ s)))).symm

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresUnderLocalization
