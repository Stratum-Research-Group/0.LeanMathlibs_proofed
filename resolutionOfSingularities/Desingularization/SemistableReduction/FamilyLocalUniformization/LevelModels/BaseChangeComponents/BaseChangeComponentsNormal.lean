import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.FaithfullyFlatIntegrallyClosed
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.SchemeImage
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.SemistableStalks
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents

section
variable {O' Eb : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Eb] (j : O' →+* Eb)

theorem flat_of_injective (hj : Function.Injective j) : j.Flat := by
  algebraize [j]
  have : FaithfulSMul O' Eb := (faithfulSMul_iff_algebraMap_injective O' Eb).2 hj
  show Module.Flat O' Eb
  infer_instance

variable {X' Y : Scheme.{u}} {p' : X' ⟶ Spec (CommRingCat.of O')} {β : Y ⟶ X'} {iY : Y ⟶ Spec (CommRingCat.of Eb)}
  (H : IsPullback β iY p' (Spec.map (CommRingCat.ofHom j)))

include H in
theorem flat_baseChangeMap (hj : Function.Injective j) : Flat β :=
  have : Flat (Spec.map (CommRingCat.ofHom j)) := Flat.SpecMap_iff.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.flat_of_injective j hj)
  MorphismProperty.of_isPullback (P := @Flat) H.flip inferInstance

include H in
theorem exists_apply_eq_of_ne_closedPoint (hj : Function.Injective j) (y : X') (hy : p' y ≠ IsLocalRing.closedPoint O') : ∃ y' : Y, β y' = y := by
  have h0 : (p' y).asIdeal = ⊥ := by
    by_contra hne
    have hmax : (p' y).asIdeal.IsMaximal := (p' y).2.isMaximal hne
    exact hy (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax))
  let e : Spec (CommRingCat.of Eb) := (⊥ : PrimeSpectrum Eb)
  have h1 : p' y = Spec.map (CommRingCat.ofHom j) e := by
    refine PrimeSpectrum.ext ?_
    rw [h0]
    exact ((RingHom.injective_iff_ker_eq_bot j).1 hj).symm
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback y e h1
  refine ⟨H.isoPullback.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst, hz]

end

section
variable {Eb : Type u} [Field Eb] {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra Eb (K i)]
  {G : Fin h → Scheme.{u}} [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) Eb (K i)) {Y : Scheme.{u}} (γ : ∀ i, G i ⟶ Y)
  [IsIso (Sigma.desc γ)]

theorem isOpenImmersion_component (l : Fin h) : IsOpenImmersion (γ l) := by
  rw [← Sigma.ι_desc γ l]
  infer_instance

theorem exists_component_apply_eq (y : Y) : ∃ (l : Fin h) (g : G l), γ l g = y := by
  have h0 : ∃ (l : Fin h) (g : G l), (Sigma.ι G l) g = inv (Sigma.desc γ) y :=
    (sigmaOpenCover G).exists_eq (inv (Sigma.desc γ) y)
  obtain ⟨l, g, h2⟩ := h0
  refine ⟨l, g, ?_⟩
  have h1 : γ l g = (Sigma.desc γ) ((Sigma.ι G l) g) := by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  rw [h1, h2, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

include γ in
theorem isDomain_and_isIntegrallyClosed_stalk (hn : ∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) (y : Y) :
    IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y) := by
  obtain ⟨l, g, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.exists_component_apply_eq γ y
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.isOpenImmersion_component γ l
  let e1 : Y.presheaf.stalk (γ l g) ≃+* (G l).presheaf.stalk g := (asIso ((γ l).stalkMap g)).commRingCatIsoToRingEquiv
  let e2 : (G l).presheaf.stalk g ≃+* (Mg l).stalkSubalgebra g := Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra (Mg l) g
  have := hn l g
  exact ⟨(e1.trans e2).injective.isDomain (e1.trans e2).toRingHom, IsIntegrallyClosed.of_equiv (e1.trans e2).symm⟩

end

section
variable {O' Eb : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Eb] (j : O' →+* Eb)
  {X' Y : Scheme.{u}} {p' : X' ⟶ Spec (CommRingCat.of O')} {β : Y ⟶ X'} {iY : Y ⟶ Spec (CommRingCat.of Eb)}
  (H : IsPullback β iY p' (Spec.map (CommRingCat.ofHom j)))
  {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra Eb (K i)]
  {G : Fin h → Scheme.{u}} [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) Eb (K i)) (γ : ∀ i, G i ⟶ Y)
  [IsIso (Sigma.desc γ)]

include H γ in
theorem isIntegrallyClosed_stalk_of_ne_closedPoint (hj : Function.Injective j) (hn : ∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x))
    (y : X') (hy : p' y ≠ IsLocalRing.closedPoint O') : IsIntegrallyClosed (X'.presheaf.stalk y) := by
  obtain ⟨y', rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.exists_apply_eq_of_ne_closedPoint j H hj y hy
  obtain ⟨hd, hc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.isDomain_and_isIntegrallyClosed_stalk Mg γ hn y'
  have hfl : Flat β := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.flat_baseChangeMap j H hj
  have hf : (β.stalkMap y').hom.Flat := Flat.stalkMap β y'
  algebraize [(β.stalkMap y').hom]
  have hloc : IsLocalHom (algebraMap (X'.presheaf.stalk (β y')) (Y.presheaf.stalk y')) :=
    inferInstanceAs (IsLocalHom (β.stalkMap y').hom)
  have hff : Module.FaithfullyFlat (X'.presheaf.stalk (β y')) (Y.presheaf.stalk y') := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hdA : IsDomain (X'.presheaf.stalk (β y')) :=
    (FaithfulSMul.algebraMap_injective (X'.presheaf.stalk (β y')) (Y.presheaf.stalk y')).isDomain _
  exact Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isIntegrallyClosed_of_faithfullyFlat (B := Y.presheaf.stalk y')

include H γ in
theorem isIntegrallyClosed_stalkSubalgebra_of_iInf_eq_bot (hj : Function.Injective j) (hn : ∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x))
    (q : Fin h → X'.IdealSheafData) (hq : (⨅ l, q l) = ⊥)
    (hM : ∀ i l, i ≠ l → ∀ y : X', y ∈ (q i).support → y ∈ (q l).support → p' y = IsLocalRing.closedPoint O')
    (i : Fin h) [IsIntegral (q i).subscheme] {k Ks : Type u} [Field k] [Field Ks] [Algebra k Ks]
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField (q i).subscheme k Ks) (x : (q i).subscheme)
    (hx : p' ((q i).subschemeι x) ≠ IsLocalRing.closedPoint O') : IsIntegrallyClosed (M.stalkSubalgebra x) := by
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.isIntegrallyClosed_stalk_of_ne_closedPoint j H Mg γ hj hn _ hx
  have hxi : (q i).subschemeι x ∈ (q i).support := by
    have : (q i).subschemeι x ∈ Set.range (q i).subschemeι := Set.mem_range_self x
    rwa [(q i).range_subschemeι] at this
  have h2 := Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.stalkMap_bijective_of_forall_ne_notMem_support q hq i x fun l hl hxl => hx (hM i l (Ne.symm hl) _ hxi hxl)
  exact IsIntegrallyClosed.of_equiv ((RingEquiv.ofBijective _ h2).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkEquivStalkSubalgebra M x))

attribute [local instance] Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isIntegral_image in
include H in
theorem isIntegrallyClosed_stalkSubalgebra_image_of_ne_closedPoint [Flat p'] [∀ i, QuasiCompact (γ i ≫ β)] (hj : Function.Injective j) (hn : ∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x))
    (hM : ∀ i l, i ≠ l → ∀ y : X', y ∈ (γ i ≫ β).ker.support → y ∈ (γ l ≫ β).ker.support → p' y = IsLocalRing.closedPoint O')
    (i : Fin h) {k Ks : Type u} [Field k] [Field Ks] [Algebra k Ks]
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField (γ i ≫ β).image k Ks) (x : (γ i ≫ β).image)
    (hx : p' ((γ i ≫ β).imageι x) ≠ IsLocalRing.closedPoint O') : IsIntegrallyClosed (M.stalkSubalgebra x) := by
  have hqβ : QuasiCompact β := MorphismProperty.of_isPullback (P := @QuasiCompact) H.flip inferInstance
  have hq : (⨅ l, (γ l ≫ β).ker) = ⊥ := by
    rw [Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.iInf_ker_comp_eq_ker G γ β]
    exact Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.ker_eq_bot_of_isPullback_of_flat (CommRingCat.ofHom j) hj p' β iY H
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.isIntegrallyClosed_stalkSubalgebra_of_iInf_eq_bot j H Mg γ hj hn (fun l => (γ l ≫ β).ker) hq hM i M x hx

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
