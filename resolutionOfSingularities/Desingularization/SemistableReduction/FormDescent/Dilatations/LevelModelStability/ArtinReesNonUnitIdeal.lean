import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealsArtinRees
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UniformizerFormDivisibility
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PowerMultiplesInSpans
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationCoherence
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.MonomialIdealGenerators
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem nonUnitIdealFG_of_closureIsGoodIdeal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g) (hCl : ClosureIsGoodIdeal g) : NonUnitIdealFG g := by
  intro X D _ hX R hR
  obtain ⟨H, hHf, hH⟩ := exists_finite_generators_of_isCoherentIdealSheaf (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.isSeparatedVariety_of_verticalSetting hV hN hX.set) (hCl X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set).idl
  have e : Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) = Submodule.span R (H ∩ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) :=
    le_antisymm (Submodule.span_le.2 (hH R hR).1) (Submodule.span_mono Set.inter_subset_right)
  rw [e]
  exact Submodule.fg_span (hHf.subset Set.inter_subset_left)

theorem artinReesNonUnitIdeal_of_coherent [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hNo : IsNoetherianRingChartsAtLevels.{u}) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g)
    (hR : PreimageIntegralClosureGood g) (hAu : StableBoundaryPowMulIntegralClosure kk) (hH : MonomialIdealsCoherentStable g) (hCl : ClosureIsGoodIdeal g) (hC : PhiEqTopOfJZeroEqTop g) (hIC : NonUnitIdealLeSpanHIdealsOfPhiEqTop g) : ArtinReesNonUnitIdeal g := by
  intro X D hD hX s d hs
  have hY := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.isSeparatedVariety_of_verticalSetting hV hN hX.set
  have hJ := isCoherentIdealSheaf_baseIdeal hR hAu hX s d
  have hI := (hCl X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set).idl
  have hh : ∀ k, IsCoherentIdealSheaf X.Y (monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k)) := fun k => (hH X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set _ (hD.mono _ (hD.mem k))).1
  have kill : ∀ R ∈ X.Y, (1 : X.L.FormField) ∈ X.baseIdeal s d R → ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R,
      f ∈ Submodule.span R (⋃ k, monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R) ⊔ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) ^ 2 := by
    intro R hR h1 f hf
    by_cases hRξ : R ≤ X.ξ
    · exact Submodule.mem_sup_left (hIC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set D hD R hR hRξ (hC X D hD hX s d hs R hR hRξ h1) hf)
    · have h1I : (1 : X.L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R := ⟨one_mem _, fun h => absurd h hRξ⟩
      refine Submodule.mem_sup_right ?_
      have := Submodule.mul_mem_mul (subset_span (s := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) (R := R) h1I) (subset_span (s := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) (R := R) hf)
      rwa [one_mul, ← pow_two] at this
  obtain ⟨c, hc⟩ := exists_pow_mul_mem_span_iUnion_sup_sq (isNoetherianRing_of_isAffineChart (X := X) hNo) hY (𝔥 := fun k => monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k)) hJ hI hh kill
  exact ⟨c, fun R hR _ a ha f hf => hc R hR a ha f hf⟩

theorem artinReesHIdealProducts_of_coherent [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hNo : IsNoetherianRingChartsAtLevels.{u}) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g)
    (hR : PreimageIntegralClosureGood g) (hAu : StableBoundaryPowMulIntegralClosure kk) (hH : MonomialIdealsCoherentStable g) (hCl : ClosureIsGoodIdeal g) (hC : PhiEqTopOfJZeroEqTop g) (hHIdealEqSpan : HIdealEqSpanUnitMultipleOfPhiEqTop g) : ArtinReesHIdealProducts g := by
  intro X D hD hX s d hs
  have hY := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.isSeparatedVariety_of_verticalSetting hV hN hX.set
  have hJ := isCoherentIdealSheaf_baseIdeal hR hAu hX s d
  have hI := (hCl X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set).idl
  have hOK := fun x hx => hH X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set x hx
  have hxm : ∀ k, D.generatorMonomial k ∈ monomialsAtPoint X.L X.ξ := fun k => hD.mono _ (hD.mem k)
  have hsm : ∀ k, D.monomial (D.dominatingGenerator k) ∈ monomialsAtPoint X.L X.ξ := fun k => hD.mono _ (hD.memS k)
  have kill : ∀ k, ∀ R ∈ X.Y, (1 : X.L.FormField) ∈ X.baseIdeal s d R → ∀ f ∈ monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R,
      f ∈ hPlusIdeal D R k ⊔ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) * Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R) ∧
      f ∈ hMinusIdeal D R k ⊔ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) * Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R) := by
    intro k R hR h1 f hf
    by_cases hRξ : R ≤ X.ξ
    · have hφ := hC X D hD hX s d hs R hR hRξ h1
      have hcut := (hX.set.mem_good_and_cut_of_one_mem_boundary R hR hRξ hφ).2
      have ex : ∀ x : X.L.FormField, ∃ m : X.L.FormField, x ∈ monomialsAtPoint X.L X.ξ → (monomialMultipleIdeal X.L X.ξ x R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {m} ∧ IsUnitIn X.ξ (m / x)) := by
        intro x
        by_cases hx : x ∈ monomialsAtPoint X.L X.ξ
        · obtain ⟨m, hm⟩ := hHIdealEqSpan X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set x hx R hR hRξ hφ
          exact ⟨m, fun _ => hm⟩
        · exact ⟨0, fun h => absurd h hx⟩
      choose mf hmf using ex
      have hh : ∀ k', mf (D.generatorMonomial k') ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k') R := fun k' => by rw [(hmf _ (hxm k')).1]; exact subset_span rfl
      have hu : ∀ k', IsUnitIn X.ξ (mf (D.generatorMonomial k') / D.generatorMonomial k') := fun k' => (hmf _ (hxm k')).2
      have hdv : ∀ k', ∃ n : ℕ, ∃ c ∈ R, X.L.uniformizerForm ^ n = c * mf (D.generatorMonomial k') := by
        intro k'
        obtain ⟨n, hn⟩ := (hOK _ (hxm k')).2.1
        have := hn R hR
        rw [(hmf _ (hxm k')).1] at this
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
        exact ⟨n, c, c.2, by rw [← hc, Subalgebra.smul_def, smul_eq_mul]⟩
      obtain ⟨hs1, hs2⟩ := hmf _ (hsm k)
      exact ⟨Submodule.mem_sup_left (forall_mem_of_generator_mem_of_isCut hcut (by intro y hy; exact hy.1) hs1 hs2 (hPlus_mem_monomialMultipleIdeal hD hh k) (isUnitIn_hPlus_div_monomial hD hu k) (hPlus_dvd_pow_uniformizerForm hdv k) _ (hPlus_mem_hPlusIdeal hh k) f hf),
        Submodule.mem_sup_left (forall_mem_of_generator_mem_of_isCut hcut (by intro y hy; exact hy.1) hs1 hs2 (hMinus_mem_monomialMultipleIdeal hD hh k) (isUnitIn_hMinus_div_monomial hD hu k) (hMinus_dvd_pow_uniformizerForm hdv k) _ (hMinus_mem_hMinusIdeal hh k) f hf)⟩
    · have h1I : (1 : X.L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R := ⟨one_mem _, fun h => absurd h hRξ⟩
      have := Submodule.mul_mem_mul (subset_span (s := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) (R := R) h1I) (subset_span (s := monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R) (R := R) hf)
      rw [one_mul] at this
      exact ⟨Submodule.mem_sup_right this, Submodule.mem_sup_right this⟩
  have exp : ∀ k, ∃ c : ℕ, ∀ R ∈ X.Y, ∀ a ∈ X.baseIdeal s d R, ∀ f ∈ monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R,
      a ^ c * f ∈ hPlusIdeal D R k ⊔ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) * Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R) := by
    intro k
    exact exists_pow_mul_mem_ideal_mul_span_mul_prod_sup (isNoetherianRing_of_isAffineChart (X := X) hNo) hY (𝔥 := fun k' => monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k')) hJ hI (hOK _ (hsm k)).1 (hOK _ (hxm k)).1 (fun k' => (hOK _ (hxm k')).1) _ _
      (fun R hR h1 f hf => (kill k R hR h1 f hf).1)
  have exm : ∀ k, ∃ c : ℕ, ∀ R ∈ X.Y, ∀ a ∈ X.baseIdeal s d R, ∀ f ∈ monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R,
      a ^ c * f ∈ hMinusIdeal D R k ⊔ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) * Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R) := by
    intro k
    exact exists_pow_mul_mem_span_mul_prod_sup (isNoetherianRing_of_isAffineChart (X := X) hNo) hY (𝔥 := fun k' => monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k')) hJ hI (hOK _ (hsm k)).1 (fun k' => (hOK _ (hxm k')).1) _ _
      (fun R hR h1 f hf => (kill k R hR h1 f hf).2)
  choose cp hcp using exp
  choose cm hcm using exm
  refine ⟨∑ k, (cp k + cm k), fun k R hR _ a ha f hf => ?_⟩
  have hle : cp k + cm k ≤ ∑ k, (cp k + cm k) := Finset.single_le_sum (f := fun k => cp k + cm k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  exact ⟨pow_mul_mem_of_le_of_mem ha.1 (by omega) (hcp k R hR a ha f hf), pow_mul_mem_of_le_of_mem ha.1 (by omega) (hcm k R hR a ha f hf)⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
