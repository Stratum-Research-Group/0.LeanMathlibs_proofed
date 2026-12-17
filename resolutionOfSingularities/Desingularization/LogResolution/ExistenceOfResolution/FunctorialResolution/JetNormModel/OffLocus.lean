import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.JetNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftsOfRestrictionIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.comap_map_of_isOpenImmersion {X Y : Scheme.{u}} (ι : X ⟶ Y) [IsOpenImmersion ι] [QuasiCompact ι]
    (K : X.IdealSheafData) : (K.map ι).comap ι = K := by
  refine Scheme.IdealSheafData.ext (funext fun W => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have H : IsPullback K.subschemeι (𝟙 _) ι (K.subschemeι ≫ ι) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have e := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (K.subschemeι ≫ ι) K.subschemeι (𝟙 _) ι H W
  rw [Scheme.IdealSheafData.ker_subschemeι] at e
  rw [e]
  rfl

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.valuationRing_untiltRing (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    [IsDomain (WittVector p O ⧸ Ideal.span {ξ})] : ValuationRing (WittVector p O ⧸ Ideal.span {ξ}) := by
  rw [ValuationRing.iff_dvd_total]
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD
  rcases le_total (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ y) with h | h
  · obtain ⟨z, hz⟩ := hN.2.2.2.2.2.2.2.1 x y h
    exact Or.inr ⟨Ideal.Quotient.mk _ z, by rw [← map_mul, Ideal.Quotient.eq]; exact hz⟩
  · obtain ⟨z, hz⟩ := hN.2.2.2.2.2.2.2.1 y x h
    exact Or.inl ⟨Ideal.Quotient.mk _ z, by rw [← map_mul, Ideal.Quotient.eq]; exact hz⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.mem_support_specIdealSheaf_span_iff {R : Type u} [CommRing R] (r : R) (x : Spec (CommRingCat.of R)) :
    x ∈ (_root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {r})).support ↔ r ∈ (show PrimeSpectrum R from x).asIdeal := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff, Ideal.map_span, Set.image_singleton, Scheme.zeroLocus_span,
    ← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.genericPoint_mem_offLocus (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V) (hs : χ.IsStrict π B) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (x : Spec (CommRingCat.of (FractionRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})))) :
    haveI : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hj.2).2.1
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j (Spec.map (CommRingCat.ofHom (algebraMap (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})
      (FractionRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})))) x) ∉ π.support := by
  haveI : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hj.2).2.1
  set y := Spec.map (CommRingCat.ofHom (algebraMap (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})
      (FractionRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})))) x with hy
  have hy0 : (show PrimeSpectrum (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) from y).asIdeal = ⊥ := by
    have hx : (x.asIdeal : Ideal (FractionRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))) = ⊥ :=
      @Ideal.eq_bot_of_prime _ _ x.asIdeal x.isPrime
    change Ideal.comap (algebraMap _ (FractionRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))) x.asIdeal = ⊥
    rw [hx, Ideal.comap_bot_of_injective _ (IsFractionRing.injective _ _)]
  intro hmem
  obtain ⟨τ₀, hτ, hne, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (π.comap χ.c)
  have hI' : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} = I := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I
    rw [← hI, hs.1] at h
    exact SetLike.coe_injective h
  have h2 : y ∈ ((π.comap χ.c).comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)))).support := by
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact hmem
  rw [hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, ← hI', Ideal.map_span, Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.mem_support_specIdealSheaf_span_iff, hy0,
    Ideal.mem_bot, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, Ideal.Quotient.eq_zero_iff_mem] at h2
  have h3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hj.2).2.2.2.2.1 _ |>.2 h2
  rw [hτ] at h3
  exact hne (Vp.eq_zero _ h3)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.exists_lift_of_universallyClosed (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {W V : Scheme.{u}} (ρ : W ⟶ V)
    [UniversallyClosed ρ] (G : V.Opens) [IsIso (ρ ∣_ G)]
    (ψ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ V)
    (hgen : ∀ x, ψ (Spec.map (CommRingCat.ofHom (algebraMap (WittVector p O ⧸ Ideal.span {ξ})
      (FractionRing (WittVector p O ⧸ Ideal.span {ξ})))) x) ∈ G) :
    ∃ σ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ W, σ ≫ ρ = ψ := by
  haveI : IsDomain (WittVector p O ⧸ Ideal.span {ξ}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hD).2.1
  haveI : ValuationRing (WittVector p O ⧸ Ideal.span {ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.valuationRing_untiltRing Vp ξ hD
  obtain ⟨a, ha, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.exists_lift_of_isIso_restrict ρ G
    (Spec.map (CommRingCat.ofHom (algebraMap (WittVector p O ⧸ Ideal.span {ξ})
      (FractionRing (WittVector p O ⧸ Ideal.span {ξ})))) ≫ ψ)
    (fun x => by rw [Scheme.Hom.comp_apply]; exact hgen x)
  have hex : ValuativeCriterion.Existence ρ := by
    have h : UniversallyClosed ρ := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let S : ValuativeCommSq ρ :=
    { R := WittVector p O ⧸ Ideal.span {ξ}, K := FractionRing (WittVector p O ⧸ Ideal.span {ξ}), i₁ := a, i₂ := ψ,
      commSq := ⟨ha⟩ }
  obtain ⟨l⟩ := (hex S).exists_lift
  exact ⟨l.l, l.fac_right⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltIdealNorm_sup_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (A B : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (A ⊔ B) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j A) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j B) := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hj.2
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le Vp χ j _ (s₀ := 0) (by rw [map_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.zero_mem_idealOfSpec _) ?_
  intro s hs
  obtain ⟨y, hy, hys⟩ := hs
  rw [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply] at hy
  obtain ⟨ya, hya, yb, hyb, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective ((Scheme.ΓSpecIso (CommRingCat.of _)).hom.hom ya)
  obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective ((Scheme.ΓSpecIso (CommRingCat.of _)).hom.hom yb)
  have hma : Ideal.Quotient.mk _ sa ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (A.comap χ.c) := ⟨ya, hya, hsa.symm⟩
  have hmb : Ideal.Quotient.mk _ sb ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (B.comap χ.c) := ⟨yb, hyb, hsb.symm⟩
  have hsum : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s = Ideal.Quotient.mk _ (sa + sb) := by
    rw [← hys, map_add, hsa, hsb]
    exact map_add ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom) ya yb
  rw [Ideal.Quotient.eq] at hsum
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hsum
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j sa + j sb) := by
    apply hN.2.2.2.2.2.2.1
    rw [← map_add, ← map_sub, ← hc, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  rw [e]
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j A hma
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j B hmb
  have h3 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j sa + j sb) : ℝ) ≤
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j sa) : ℝ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j sb) : ℝ) := by
    exact_mod_cast hN.2.2.1 _ _
  exact h3.trans (max_le_max h1 h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltIdealNorm_sup_of_eq_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (A B : V.IdealSheafData) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j A = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (A ⊔ B) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j B := by
  refine le_antisymm ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltIdealNorm_sup_le Vp χ j hj A B).trans ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltIdealNorm_mono Vp χ j le_sup_right)
  rw [hA]
  exact max_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_nonneg Vp χ j B) le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.isIso_towerMap_restrict_offLocus {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {s0 : ℕ}
    {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {J K : ∀ j, (T.level j).2.V.IdealSheafData} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ j ≤ L, IsIso ((T.toBase j) ∣_ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement X0.π)
  | 0, _ => by show IsIso ((𝟙 X0.V) ∣_ _); infer_instance
  | j + 1, hj => by
    have h1 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerStepProperIsoOffBoundary p Tr hR s0 X0 I L Θ D T J K hT) j (by omega)).2
    have h2 := isIso_towerMap_restrict_offLocus hR hT j (by omega)
    have hπ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.stage_eq_comap_of_isBlowupTower Tr hT j (by omega)).1
    show IsIso ((T.ν j ≫ T.toBase j) ∣_ _)
    rw [morphismRestrict_comp]
    have e : T.toBase j ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement X0.π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (T.level j).2.π := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.preimage_boundaryComplement, hπ]
    have h3 : IsIso (T.ν j ∣_ (T.toBase j ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement X0.π)) := by rw [e]; exact h1
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
