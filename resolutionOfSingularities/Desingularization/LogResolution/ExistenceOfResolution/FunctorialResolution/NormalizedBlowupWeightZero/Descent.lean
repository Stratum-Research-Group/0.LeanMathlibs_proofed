import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.FinitenessOfSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.SectionsOverSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Generators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.IntegralWeightZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.NormalizationToSubscheme
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.PresheafMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.TwistedRingMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Descent
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.weightZeroSectionsDescend : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.WeightZeroSectionsDescend.{u} p := by
  intro Tr κ δ E X hX V hVs U h s hs0
  obtain ⟨hUp, -, -, -, -, hN, -, hgN, -, hHom, -, -, -⟩ := hX.2.2.1.1
  obtain ⟨h1, h2⟩ := hgN.2.2.1 V hVs
  let _ : GradedRing (X.D.gN.wt V) := { h1.chooseDecomposition, h2 with }
  have hV' : V.1 = (X.D.ν ≫ X.D.Er.I.subschemeι) ⁻¹ᵁ (X.D.q ⁻¹ᵁ U.1) := h
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isAffineHom_and_surjective hUp).1
  have hU : IsAffineOpen (X.D.q ⁻¹ᵁ U.1) := U.2.preimage X.D.q
  let F := X.D.ν ≫ X.D.Er.I.subschemeι
  let ρ := (X.D.Nu.presheaf.map (homOfLE hV'.le).op).hom
  let Fr : Γ(X.D.Er.EE, X.D.q ⁻¹ᵁ U.1) →+* Γ(X.D.Nu, V.1) := ρ.comp (F.app (X.D.q ⁻¹ᵁ U.1)).hom
  let f : Γ(E.EE, U.1) →+* Γ(X.D.Nu, V.1) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 V.1 h.le).hom
  let globR : Γ(X.D.Er.EE, ⊤) →+* Γ(X.D.Nu, V.1) :=
    (X.D.Nu.presheaf.map (homOfLE le_top).op).hom.comp F.appTop.hom
  have hF : ∀ a, (DirectSum.decompose (X.D.gN.wt V) (Fr a) 0 : Γ(X.D.Nu, V.1)) ∈ f.range :=
    fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.weight_zero_mem_range X.D hUp hHom U V hV' hVs a
  have hs' : ρ (X.D.Nu.presheaf.map (homOfLE hV'.ge).op s) = s := by
    simp only [ρ]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_self_apply]
  have hint : Fr.IsIntegralElem s := by
    obtain ⟨P, hPm, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_isIntegral hUp.1 hN U (X.D.Nu.presheaf.map (homOfLE hV'.ge).op s)
    refine ⟨P, hPm, ?_⟩
    rw [← hs', ← Polynomial.hom_eval₂, hP, map_zero]
  have hintB : f.IsIntegralElem s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.isIntegralElem_of_weight_zero _ Fr f hF s hs0 hint
  obtain ⟨n, a, hna⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_tSection_pow_mul_eq_app hUp.1 hN U (X.D.Nu.presheaf.map (homOfLE hV'.ge).op s)
  have hglob : ∀ y, Fr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage X.D.Er X.D.q U y) = globR y := fun y =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.app_restrict_top F hV'.le y
  have hna' : globR X.D.Er.T' ^ n * s = Fr a := by
    have e := congrArg ρ hna
    rw [map_mul, map_pow, hs'] at e
    have ht : ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection X.D.Er F (F ⁻¹ᵁ (X.D.q ⁻¹ᵁ U.1))) = globR X.D.Er.T' := by
      simp only [ρ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply]
      rfl
    rw [ht] at e
    exact e
  have hqT : X.D.q.appTop E.T = X.D.Er.T' ^ X.D.Er.r0 * X.D.Er.w := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation E X.D.Er X.D.q X.D.t hUp.1]; rfl
  let resT : Γ(E.EE, U.1) := E.EE.presheaf.map (homOfLE le_top).op E.T
  have hfq : ∀ y, f y = Fr (X.D.q.app U.1 y) := fun y => rfl
  have hT : f resT = globR X.D.Er.T' ^ X.D.Er.r0 * globR X.D.Er.w := by
    rw [hfq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.app_restrict_top, hglob, hqT, map_mul, map_pow]
  have hT0 : f resT ∈ X.D.gN.wt V 0 := by
    have := hHom.2 ⟨X.D.q ⁻¹ᵁ U.1, hU⟩ ⟨U, rfl⟩ V hVs hV'.le 0 _
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.pullbackGrading_map_mem_weight_zero X.D.Er X.D.q E.T _ ⟨U, rfl⟩)
    rw [hfq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.app_restrict_top]
    exact this
  obtain ⟨m, hm⟩ : ∃ m, X.D.Er.r0 * n = m + n :=
    ⟨_, (Nat.sub_add_cancel (Nat.le_mul_of_pos_left n X.D.Er.r0_pos)).symm⟩
  let x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage X.D.Er X.D.q U X.D.Er.T' ^ m *
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage X.D.Er X.D.q U X.D.Er.w ^ n * a
  have hx : Fr x = f resT ^ n * s := by
    simp only [x]
    rw [map_mul, map_mul, map_pow, map_pow, hglob, hglob, ← hna', hT, mul_pow, ← pow_mul, hm,
      pow_add]
    ring
  have hx0 : f resT ^ n * s ∈ X.D.gN.wt V 0 := by
    have := SetLike.mul_mem_graded (SetLike.pow_mem_graded n hT0) hs0
    simpa using this
  obtain ⟨c, hc⟩ := hF x
  rw [hx, DirectSum.decompose_of_mem_same _ hx0] at hc
  have H : E.I ≤ X.D.Er.I.map X.D.q :=
    Scheme.IdealSheafData.le_map_iff_comap_le.2 hUp.1.2.2.2.1.ge
  have hpre : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme X.D H ⁻¹ᵁ (E.I.subschemeι ⁻¹ᵁ U.1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1 := by
    rw [← Scheme.Hom.comp_preimage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme_comp_ι]
  have hle' : V.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme X.D H ⁻¹ᵁ (E.I.subschemeι ⁻¹ᵁ U.1) := h.le.trans hpre.ge
  let g : Γ(E.I.subscheme, E.I.subschemeι ⁻¹ᵁ U.1) →+* Γ(X.D.Nu, V.1) :=
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme X.D H).appLE (E.I.subschemeι ⁻¹ᵁ U.1) V.1 hle').hom
  have hginj : Function.Injective g := fun y z hyz =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme_app_injective X.D H hUp hN _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.presheaf_map_injective_of_eq hle' (h.trans hpre.symm) hyz)
  have hfg : ∀ y, f y = g (E.I.subschemeι.app U.1 y) := by
    intro y
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.appLE_congr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme_comp_ι X.D H).symm U.1 V.1 h.le hle' y
    exact e.trans rfl
  have hgτ : g (E.I.subschemeι.app U.1 resT) ∈ nonZeroDivisors Γ(X.D.Nu, V.1) := by
    rw [← hfg, hT]
    refine Submonoid.mul_mem _ (pow_mem ?_ _) ?_
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_nonZeroDivisor X.D.Er hN V.1
    · exact (X.D.Er.w_unit.map globR).mem_nonZeroDivisors
  have hτC := comap_nonZeroDivisors_le_of_injective hginj hgτ
  have hnorm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.mem_range_of_isIntegral_away_of_normal E.normal (U.2.preimage E.I.subschemeι) _ hτC
  have hsg : g.IsIntegralElem s := by
    obtain ⟨Q, hQm, hQ⟩ := hintB
    refine ⟨Q.map (E.I.subschemeι.app U.1).hom, hQm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : g.comp (E.I.subschemeι.app U.1).hom = f := RingHom.ext fun y => (hfg y).symm
    rw [hcomp]
    exact hQ
  have hcg : g (E.I.subschemeι.app U.1 resT) ^ n * s = g (E.I.subschemeι.app U.1 c) := by
    rw [← hfg, ← hfg, hc]
  obtain ⟨c0, hc0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.mem_range_of_isIntegralElem_normal g hginj _ hgτ hnorm s hsg n _ hcg
  obtain ⟨t, ht⟩ := E.I.subschemeι_app_surjective U c0
  refine ⟨t, ?_⟩
  change f t = s
  rw [hfg, ht, hc0]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Descent
