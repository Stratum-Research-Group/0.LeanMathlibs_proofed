import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.AffineOpenGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.BasicOpenGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.ModelEquivalence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.Neighborhoods
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatios
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.GoodNeighborhood
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.zloc_ringHom_ext {p : ℕ} [Fact p.Prime] {S : Type*} [Ring S] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S) :
    f = g :=
  IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p).primeCompl (RingHom.ext_int _ _)

section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.toric_good_neighborhood_of_toric_good_at {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [LocallyOfFiniteType g]
    (hN : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (f : Γ(X, ⊤)) (z : X)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsToroidalAt p X f z) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalNear p X f z := by
  obtain ⟨K, _, _, _, A, r, Q, e, α, T, f', hrad, R', hR'A, -, ε, hεf⟩ := hG
  obtain ⟨U1, hU1, hz1, hinj1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_affine_open_germ_injective g z
  let j : X.presheaf.stalk z →+* K := R'.val.toRingHom.comp ε.toRingHom
  have hj : Function.Injective j := Subtype.val_injective.comp ε.injective
  let ι1 : Γ(X, U1) →+* K := j.comp (X.presheaf.germ U1 z hz1).hom
  have hι1 : Function.Injective ι1 := hj.comp hinj1
  letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.structureRingHom g U1).toAlgebra
  have hcomm : ι1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.structureRingHom g U1) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.zloc_ringHom_ext _ _
  let ι1A : Γ(X, U1) →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] K := { ι1 with commutes' := fun a => RingHom.congr_fun hcomm a }
  let B : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K := ι1A.range
  have hmemB : ∀ y, ι1 y ∈ B := fun y => ⟨y, rfl⟩
  have hBfg : B.FG := by
    have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(X, U1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.structureRingHom_finiteType g hU1
    change ι1A.range.FG
    rw [← Algebra.map_top]
    exact this.out.map ι1A
  have hιR : ∀ y, ι1 y ∈ R' := fun y => (ε (X.presheaf.germ U1 z hz1 y)).2
  have hBR : B ≤ R' := by rintro _ ⟨y, rfl⟩; exact hιR y
  let φB : B →+* X.presheaf.stalk z := ε.symm.toRingHom.comp (Subalgebra.inclusion hBR).toRingHom
  let Q' : Ideal B := (IsLocalRing.maximalIdeal (X.presheaf.stalk z)).comap φB
  have hφι : ∀ y, φB ⟨ι1 y, hmemB y⟩ = X.presheaf.germ U1 z hz1 y := fun y => by
    change ε.symm ⟨ι1 y, _⟩ = _
    rw [RingEquiv.symm_apply_eq]; rfl
  have hunit : ∀ b : B, b ∉ Q' → ((b : K))⁻¹ ∈ R' := fun b hb => by
    have hu : IsUnit (φB b) := by
      by_contra h; exact hb ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨w, hw⟩ := (hu.map ε.toRingHom).exists_right_inv
    have hw' : ((b : K)) * (w : K) = 1 := by
      have := congrArg Subtype.val hw
      simpa [φB] using this
    rw [inv_eq_of_mul_eq_one_right hw']; exact w.2
  have hR'B : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B := by
    refine ⟨Q', Ideal.comap_isPrime _ _, le_antisymm ?_ ?_⟩
    · intro y' hy'
      letI : Algebra Γ(X, U1) (X.presheaf.stalk z) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨z, hz1⟩
      have hL := hU1.isLocalization_stalk ⟨z, hz1⟩
      obtain ⟨⟨b, m⟩, hbm⟩ := IsLocalization.surj (hU1.primeIdealOf ⟨z, hz1⟩).asIdeal.primeCompl
        (ε.symm ⟨y', hy'⟩)
      have hmu : IsUnit (X.presheaf.germ U1 z hz1 m) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk z) _ m.1).2 m.2
      have hm0 : ι1 m ≠ 0 := fun h0 => by
        have : (X.presheaf.germ U1 z hz1).hom m = 0 := hj (by rw [map_zero]; exact h0)
        exact hmu.ne_zero this
      have hK : y' * ι1 m = ι1 b := by
        have := congrArg (fun s => ((ε s : R') : K)) hbm
        simp only [map_mul, RingEquiv.apply_symm_apply, MulMemClass.coe_mul] at this
        exact this
      have hmQ : (⟨ι1 m, hmemB m⟩ : B) ∉ Q' := by
        intro hmem
        change φB _ ∈ IsLocalRing.maximalIdeal _ at hmem
        rw [hφι] at hmem
        exact (IsLocalRing.mem_maximalIdeal _).1 hmem hmu
      have : y' = ι1 b * (ι1 m)⁻¹ := by rw [← hK]; field_simp
      rw [this]
      exact mul_mem (Algebra.subset_adjoin (Or.inl (hmemB b)))
        (Algebra.subset_adjoin (Or.inr ⟨⟨ι1 m, hmemB m⟩, hmQ, rfl⟩))
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact hBR hx
      · exact hunit b hb
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime.{u} p
  obtain ⟨t, ⟨h, rfl⟩, htU, ⟨T1⟩, hspec⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_toric_chart_neighborhood T hBfg hR'A hR'B
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (ι1 h) at htU
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B (ι1 h)) Q e α at T1
  change ∀ R₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B (ι1 h)), R₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A at hspec
  have hzh : z ∈ X.basicOpen h := by
    rw [X.mem_basicOpen h z hz1]
    have hεh : ε (X.presheaf.germ U1 z hz1 h) = ⟨ι1 h, hιR h⟩ := Subtype.ext rfl
    have hu : IsUnit (⟨ι1 h, hιR h⟩ : R') :=
      isUnit_iff_exists_inv.2 ⟨⟨_, htU.2.2⟩, Subtype.ext (mul_inv_cancel₀ htU.2.1)⟩
    have := hu.map ε.symm
    rwa [← hεh, RingEquiv.symm_apply_apply] at this
  have hU : IsAffineOpen (X.basicOpen h) := hU1.basicOpen h
  have hinj : Function.Injective (X.presheaf.germ (X.basicOpen h) z hzh).hom :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.germ_basicOpen_injective hU1 h hzh (fun b hb => by
      have : b = 0 := hinj1 (by rw [map_zero]; exact hb)
      rw [this, mul_zero])
  let ι : Γ(X, X.basicOpen h) →+* K := j.comp (X.presheaf.germ (X.basicOpen h) z hzh).hom
  have hι : Function.Injective ι := hj.comp hinj
  have hιres : ∀ b, ι (algebraMap Γ(X, U1) Γ(X, X.basicOpen h) b) = ι1 b := fun b =>
    congrArg j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.germ_basicOpen_algebraMap h hzh b)
  have ht0 : ι1 h ≠ 0 := htU.2.1
  obtain ⟨w, hw⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.isUnit_algebraMap_basicOpen hU1 h).exists_right_inv
  have hιw : ι1 h * ι w = 1 := by rw [← hιres, ← map_mul, hw, map_one]
  have hrange : ∀ x : K, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B (ι1 h) ↔ ∃ y, ι y = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, b, hb⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff (hmemB h) ht0).1 hx
      refine ⟨algebraMap Γ(X, U1) Γ(X, X.basicOpen h) b * w ^ n, ?_⟩
      rw [map_mul, map_pow, hιres]
      change ι1 b * ι w ^ n = x
      rw [show ι1 b = ι1 h ^ n * x from hb, mul_comm (ι1 h ^ n) x, mul_assoc, ← mul_pow, hιw, one_pow,
        mul_one]
    · rintro ⟨y, rfl⟩
      obtain ⟨b, n, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_mul_pow_eq_algebraMap_basicOpen hU1 h y
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff (hmemB h) ht0).2 ⟨n, ?_⟩
      have := congrArg ι hb
      rw [map_mul, hιres, hιres, map_pow] at this
      rw [mul_comm, this]; exact hmemB b
  let C : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B (ι1 h)
  let E : Γ(X, X.basicOpen h) ≃+* C := RingEquiv.ofBijective
    (ι.codRestrict C (fun y => (hrange _).2 ⟨y, rfl⟩))
    ⟨fun a b hab => by have := congrArg Subtype.val hab; exact hι this,
     fun c => by obtain ⟨y, hy⟩ := (hrange c).1 c.2; exact ⟨y, Subtype.ext hy⟩⟩
  have hdom : IsDomain Γ(X, X.basicOpen h) := Function.Injective.isDomain ι hι
  have hIC : IsIntegrallyClosed C := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.isIntegrallyClosed_sections_of_normal_stalks hU hN
    exact IsIntegrallyClosed.of_equiv E
  have hιf : ι (X.presheaf.map (homOfLE (le_top : X.basicOpen h ≤ ⊤)).op f) = f' := by
    change j (X.presheaf.germ (X.basicOpen h) z hzh (X.presheaf.map (homOfLE le_top).op f)) = f'
    rw [X.presheaf.germ_res_apply]; exact hεf
  have hfC : f' ∈ C := (hrange f').2 ⟨_, hιf⟩
  obtain ⟨K₀, i1, i2, i3, A₀, e₀, T₀, ε₀, hchart, hrad₀⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_toric_chart_model_equiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.localizationAway_fg hBfg _) hIC T1 f' hfC (fun R₁ hR₁ => hrad R₁ (hspec R₁ hR₁))
  refine ⟨K₀, i1, i2, i3, A₀, r, Q, e₀, α, T₀, ((ε₀ ⟨f', hfC⟩ : A₀) : K₀), hchart, hrad₀, ⟨_, hU⟩, hzh,
    E.trans ε₀, ?_⟩
  change ((ε₀ (E (X.presheaf.map (homOfLE le_top).op f)) : A₀) : K₀) = _
  congr 2
  exact Subtype.ext hιf

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.GoodNeighborhood
