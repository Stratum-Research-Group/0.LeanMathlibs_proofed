import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.UniquenessOfCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnStandardOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {X0 : Scheme.{u}} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {Nu : Scheme.{u}} {F : Nu ⟶ Er.EE}
  {q : Er.EE ⟶ X0}

variable (Er F q) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage (U : X0.affineOpens) :
    Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) →+* LaurentPolynomial Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) := by
  classical
  exact if h : ∃ ρ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U (F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) le_rfl ρ then h.choose else LaurentPolynomial.C

variable (Er F q) in
def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.standardOpens : Set Nu.affineOpens :=
  {V | ∃ (U : X0.affineOpens) (s : Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1))) (l : ℤ),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U s = AddMonoidAlgebra.single l s ∧ V.1 = Nu.basicOpen s}

variable (Er F q) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn (V : Nu.affineOpens) : Γ(Nu, V.1) →+* LaurentPolynomial Γ(Nu, V.1) := by
  classical
  exact if h : ∃ (U : X0.affineOpens) (hh : V.1 ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1))
    (ρ : Γ(Nu, V.1) →+* LaurentPolynomial Γ(Nu, V.1)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V.1 hh ρ
  then h.choose_spec.choose_spec.choose else LaurentPolynomial.C

variable (Er F q) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.standardOpens Er F q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q⟩

variable (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LocalCoactionHypotheses Er F q)
include hL

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_hasStandardWeights (U : X0.affineOpens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U (F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) le_rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U) := by
  have h := hL.exists_coaction U
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage
  rw [dif_pos h]
  exact h.choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn_hasStandardWeights (V : Nu.affineOpens) (h : ∃ (U : X0.affineOpens) (hh : V.1 ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1))
    (ρ : Γ(Nu, V.1) →+* LaurentPolynomial Γ(Nu, V.1)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V.1 hh ρ)
    (U : X0.affineOpens) (hU : V.1 ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V.1 hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q V) := by
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q V = h.choose_spec.choose_spec.choose := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn
    rw [dif_pos h]
  rw [e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.hasStandardWeights_congr_base hL _ _ _ h.choose_spec.choose_spec.choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_restrict_eq {U : X0.affineOpens} {V V' : Nu.Opens} (hV : IsAffineOpen V) (hle : V' ≤ V)
    (h : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) (ρ : Γ(Nu, V) →+* LaurentPolynomial Γ(Nu, V))
    (ρ' : Γ(Nu, V') →+* LaurentPolynomial Γ(Nu, V')) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V h ρ)
    (hG' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V' (hle.trans h) ρ') :
    ρ'.comp (Nu.presheaf.map (homOfLE hle).op).hom =
      (AddMonoidAlgebra.mapRingHom ℤ (Nu.presheaf.map (homOfLE hle).op).hom).comp ρ := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_generators hL U hV h _ _ (fun x => ?_) ?_ ?_ ?_
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_restrict, hG'.1 x, hG.1 x, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_restrict]
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_restrict, hG'.2.1, hG.2.1, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_restrict]
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection_restrict, hG'.2.2, hG.2.2, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection_restrict]
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_restrict, hG'.2.1]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.single_mem_nonZeroDivisors (hL.tSection_mem_nonZeroDivisors V') 1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_hasStandardWeights_of_mem_standardOpens (V : Nu.affineOpens) (hV : V ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.standardOpens Er F q) :
    ∃ (U : X0.affineOpens) (hh : V.1 ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) (ρ : Γ(Nu, V.1) →+* LaurentPolynomial Γ(Nu, V.1)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V.1 hh ρ := by
  obtain ⟨U, s, l, hs, hVs⟩ := hV
  obtain ⟨V, hVa⟩ := V
  simp only at hVs ⊢
  subst hVs
  have hW := (hL.affine U).2
  have := hW.isLocalization_basicOpen s
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_hasStandardWeights hL U
  let g : Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) →+* LaurentPolynomial Γ(Nu, Nu.basicOpen s) :=
    (AddMonoidAlgebra.mapRingHom ℤ (algebraMap Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) Γ(Nu, Nu.basicOpen s))).comp
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U)
  have hgs : IsUnit (g s) := by
    simp only [g, RingHom.coe_comp, Function.comp_apply, hs, AddMonoidAlgebra.mapRingHom_single]
    rw [LaurentPolynomial.single_eq_C_mul_T]
    exact ((IsLocalization.Away.algebraMap_isUnit s).map LaurentPolynomial.C).mul
      (LaurentPolynomial.isUnit_T l)
  refine ⟨U, Nu.basicOpen_le s, IsLocalization.Away.lift s hgs, ?_⟩
  have key : ∀ x, IsLocalization.Away.lift s hgs (algebraMap _ Γ(Nu, Nu.basicOpen s) x) = g x :=
    fun x => IsLocalization.lift_eq _ _
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have e : algebraMap _ Γ(Nu, Nu.basicOpen s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U _ le_rfl x) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U (Nu.basicOpen s) (Nu.basicOpen_le s) x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_restrict U le_rfl (Nu.basicOpen_le s) x
    rw [← e, key]
    simp only [g, RingHom.coe_comp, Function.comp_apply]
    rw [hG.1 x, AddMonoidAlgebra.mapRingHom_single]
  · have e : algebraMap _ Γ(Nu, Nu.basicOpen s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U.1))) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F (Nu.basicOpen s) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_restrict (Nu.basicOpen_le s)
    rw [← e, key]
    simp only [g, RingHom.coe_comp, Function.comp_apply]
    rw [hG.2.1, AddMonoidAlgebra.mapRingHom_single]
  · have e : algebraMap _ Γ(Nu, Nu.basicOpen s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U.1))) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F (Nu.basicOpen s) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection_restrict (Nu.basicOpen_le s)
    rw [← e, key]
    simp only [g, RingHom.coe_comp, Function.comp_apply]
    rw [hG.2.2, AddMonoidAlgebra.mapRingHom_single]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnStandardOpens
