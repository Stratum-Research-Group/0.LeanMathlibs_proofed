import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeComponentsNormal
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.StalkSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
open AlgebraicGeometry CategoryTheory Limits
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents

section
variable {O' Eb : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Eb] (j : O' →+* Eb)
  {X' Y : Scheme.{u}} {p' : X' ⟶ Spec (CommRingCat.of O')} {β : Y ⟶ X'} {iY : Y ⟶ Spec (CommRingCat.of Eb)}
  (H : IsPullback β iY p' (Spec.map (CommRingCat.ofHom j)))
  {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra Eb (K i)]
  {G : Fin h → Scheme.{u}} [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) Eb (K i)) (γ : ∀ i, G i ⟶ Y)
  [IsIso (Sigma.desc γ)]

include H γ in
theorem isIntegrallyClosed_stalkSubalgebra_of_iInf_eq_bot (hj : Function.Injective j) (hn : ∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x))
    (q : Fin h → X'.IdealSheafData) (hq : (⨅ l, q l) = ⊥)
    (hM : ∀ i l, i ≠ l → ∀ y : X', y ∈ (q i).support → y ∈ (q l).support → p' y = IsLocalRing.closedPoint O')
    (i : Fin h) [IsIntegral (q i).subscheme] {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks]
    (M : Desingularization.SemistableReduction.LevelIdeals.ValuedFunctionFieldModel (q i).subscheme vk Ks) (x : (q i).subscheme)
    (hx : p' ((q i).subschemeι x) ≠ IsLocalRing.closedPoint O') : IsIntegrallyClosed (M.stalkSubalgebra x) := by
  have h1 := isIntegrallyClosed_stalk_of_ne_closedPoint j H Mg γ hj hn _ hx
  have hxi : (q i).subschemeι x ∈ (q i).support := by
    have hr : (q i).subschemeι x ∈ Set.range (q i).subschemeι := Set.mem_range_self x
    rwa [(q i).range_subschemeι] at hr
  have h2 := stalkMap_bijective_of_forall_ne_notMem_support q hq i x fun l hl hxl => hx (hM i l (Ne.symm hl) _ hxi hxl)
  exact IsIntegrallyClosed.of_equiv ((RingEquiv.ofBijective _ h2).trans (Desingularization.SemistableReduction.NormalizedBlowups.StalkSubalgebra.stalkEquivStalkSubalgebra M x))

attribute [local instance] isIntegral_image in
include H in
theorem isIntegrallyClosed_stalkSubalgebra_image [Flat p'] [∀ i, QuasiCompact (γ i ≫ β)] (hj : Function.Injective j) (hn : ∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x))
    (hM : ∀ i l, i ≠ l → ∀ y : X', y ∈ (γ i ≫ β).ker.support → y ∈ (γ l ≫ β).ker.support → p' y = IsLocalRing.closedPoint O')
    (i : Fin h) {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks]
    (M : Desingularization.SemistableReduction.LevelIdeals.ValuedFunctionFieldModel (γ i ≫ β).image vk Ks) (x : (γ i ≫ β).image)
    (hx : p' ((γ i ≫ β).imageι x) ≠ IsLocalRing.closedPoint O') : IsIntegrallyClosed (M.stalkSubalgebra x) := by
  have hqβ : QuasiCompact β := MorphismProperty.of_isPullback (P := @QuasiCompact) H.flip inferInstance
  have hq : (⨅ l, (γ l ≫ β).ker) = ⊥ := by
    rw [iInf_ker_comp_eq_ker G γ β]
    exact ker_eq_bot_of_isPullback_of_flat (CommRingCat.ofHom j) hj p' β iY H
  exact isIntegrallyClosed_stalkSubalgebra_of_iInf_eq_bot j H Mg γ hj hn (fun l => (γ l ≫ β).ker) hq hM i M x hx

end

end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
