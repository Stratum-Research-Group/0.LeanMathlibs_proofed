import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.SupremaOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.PointHoms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.JetGeneration
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.JetNormBounds
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_globalIdeal_comap_map {X Y : Scheme.{u}} (U : X.affineOpens) (ρ : X ⟶ Y) {T A : Type u} [CommRing T]
    [CommRing A] (c : Spec (CommRingCat.of T) ⟶ Y) (η : T →+* A) (ψ : Γ(X, U) →+* A)
    (h : Spec.map (CommRingCat.ofHom η) ≫ c = Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec ≫ ρ)
    (J : Y.IdealSheafData) :
    ∃ I1 : Ideal T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap c) = (I1 : Set T) ∧ I1.map η = ((J.comap ρ).ideal U).map ψ := by
  obtain ⟨I1, hI1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap c)
  refine ⟨I1, by rw [hI1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal], ?_⟩
  have e1 : J.comap (Spec.map (CommRingCat.ofHom η) ≫ c) = _root_.Desingularization.Blowup.specIdealSheaf (I1.map η) := by
    rw [Scheme.IdealSheafData.comap_comp, hI1, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have e2 : J.comap (Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec ≫ ρ) =
      _root_.Desingularization.Blowup.specIdealSheaf (((J.comap ρ).ideal U).map ψ) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf (J.comap ρ) U.2]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap (R := Γ(X, U)) ψ ((J.comap ρ).ideal U)
  rw [h] at e1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective (e1.symm.trans e2)

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.pointHom_eq_zero_of_pointNorm_eq_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)))
    {a : Γ(V, U.1)} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU a = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU a = 0 := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU a)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm at ha
  rw [← hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk] at ha
  rw [← hb, Ideal.Quotient.eq_zero_iff_mem]
  exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ).2.2.2.2.1 b).1 (by exact_mod_cast ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.onFiber_of_image_point {X Y : Scheme.{u}} (ρ : X ⟶ Y) (I : Y.IdealSheafData) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (U : X.affineOpens)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (j' : χ'.S →+* WittVector p O) (hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j') (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U.1)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (j : χ.S →+* WittVector p O) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j)
    (hkill : ∀ a ∈ (I.comap ρ).ideal U, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ' j' hU a = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j I := by
  obtain ⟨hs, hpt⟩ := hI
  let e := (Ideal.quotEquivOfEq hs).toRingHom
  let ηq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))
  have huPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j = Spec.map (CommRingCat.ofHom ηq) ≫ χ.c := rfl
  have hfac : Spec.map (CommRingCat.ofHom ηq) ≫ χ.c =
      Spec.map (CommRingCat.ofHom (e.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ' j' hU))) ≫ U.2.fromSpec ≫ ρ := by
    rw [← huPt, ← hpt, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.spec_map_pointHom_comp_fromSpec U χ' j' hU, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      Category.assoc]
  obtain ⟨I1, hI1s, hI1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_globalIdeal_comap_map U ρ χ.c ηq _ hfac I
  have hbot : I1.map ηq = ⊥ := by
    rw [hI1, Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.pointHom_eq_zero_of_pointNorm_eq_zero Vp U χ' j' hU hc'.2 (hkill a ha), map_zero]
  have hz : ∀ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) = 0 := by
    intro s hs'
    rw [hI1s] at hs'
    have hm : ηq (Ideal.Quotient.mk _ s) ∈ I1.map ηq := Ideal.mem_map_of_mem ηq hs'
    rw [hbot, Ideal.mem_bot, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hc.2).2.2.2.2.1 (j s)).2 hm
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  apply le_antisymm
  · apply Real.sSup_nonpos
    rintro _ ⟨s, hs', rfl⟩
    rw [hz s hs']; rfl
  · apply Real.sSup_nonneg
    rintro _ ⟨s, -, rfl⟩
    exact NNReal.coe_nonneg _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.residualJetNorm_le_firstJetNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N h m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j I T m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j I T N h m := by
  refine le_trans ?_ (le_max_left _ _)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm
  by_cases hne : {r | ∃ (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (Tl : χ.S) (g : Fin (m + 1) → χ.S)
    (ss : Fin (m + 1) → WittVector p O) (f : Fin (m + 1) → Fin χ.n), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ j I T 1 m Jg Tl g 0 ss ∧
      StrictMono f ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix id f).det}.Nonempty
  · apply csSup_le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨_, _, _, _, _, _, -, -, rfl⟩
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _
    · exact hne
    · rintro _ ⟨Jg, Tl, g, ss, f, ⟨hGG, hTl, had, hg, hdec⟩, hf, rfl⟩
      refine ⟨Jg, Tl, g, 0, ss, f, ⟨hGG, hTl, had, hg, fun a => ?_⟩, hf, rfl⟩
      rw [hdec a]
      simp
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    exact bot_le

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.JetNormBounds
