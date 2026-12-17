import Desingularization.SemistableReduction.GoodModels.LevelFormInclusion
import Desingularization.SemistableReduction.GoodModels.ModelOfScheme
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.StalkSubalgebra
import Desingularization.SemistableReduction.GoodModels.ChartSectionsCorrespondence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.FiniteNormalization

open AlgebraicGeometry CategoryTheory Limits
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.PullbackSections

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

section
variable {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] {X₀ : Scheme.{u}}
  (f : X₀ ⟶ Spec (CommRingCat.of O))

noncomputable abbrev qm (O O' : Type u) [CommRing O] [CommRing O'] [Algebra O O'] :
    Spec (CommRingCat.of O') ⟶ Spec (CommRingCat.of O) :=
  Spec.map (CommRingCat.ofHom (algebraMap O O'))

noncomputable def σU (U : X₀.Opens) : CommRingCat.of O ⟶ Γ(X₀, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ f.appLE ⊤ U le_top

noncomputable def τU (U : X₀.Opens) : CommRingCat.of O' ⟶ Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) :=
  (Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ (pullback.snd f (qm O O')).appLE ⊤ _ le_top

theorem isPushout_sections (U : X₀.Opens) (hU : IsAffineOpen U) :
    IsPushout (σU f U) (CommRingCat.ofHom (algebraMap O O'))
      ((pullback.fst f (qm O O')).appLE U (pullback.fst f (qm O O') ⁻¹ᵁ U) le_rfl) (τU f U) := by
  have H := IsPullback.of_hasPullback f (qm O O')
  have hUY : pullback.fst f (qm O O') ⁻¹ᵁ U = pullback.fst f (qm O O') ⁻¹ᵁ U ⊓ pullback.snd f (qm O O') ⁻¹ᵁ ⊤ := by
    simp
  have hiso := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U) (by simp) le_top hUY
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  have h1 := (isIso_pushoutSection_iff H (by simp) le_top hUY).1 hiso
  refine h1.of_iso (Scheme.ΓSpecIso (CommRingCat.of O)) (Iso.refl _) (Scheme.ΓSpecIso (CommRingCat.of O')) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp [σU]
  · have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap O O'))
    simpa [Scheme.Hom.appLE] using this
  · simp
  · simp [τU]

theorem sections_pullback_tensor (U : X₀.Opens) (hU : IsAffineOpen U) :
    letI : Algebra O Γ(X₀, U) := (σU f U).hom.toAlgebra
    ∃ e : Γ(X₀, U) ⊗[O] O' ≃+* Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U),
      ∀ (a : Γ(X₀, U)) (y : O'), e (a ⊗ₜ y) =
        ((pullback.fst f (qm O O')).appLE U (pullback.fst f (qm O O') ⁻¹ᵁ U) le_rfl).hom a * (τU f U).hom y := by
  letI : Algebra O Γ(X₀, U) := (σU f U).hom.toAlgebra
  letI : Algebra Γ(X₀, U) Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) :=
    ((pullback.fst f (qm O O')).appLE U (pullback.fst f (qm O O') ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  letI : Algebra O' Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) := (τU f U).hom.toAlgebra
  letI : Algebra O Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) :=
    (σU f U ≫ (pullback.fst f (qm O O')).appLE U (pullback.fst f (qm O O') ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  have h := isPushout_sections (O' := O') f U hU
  haveI : IsScalarTower O Γ(X₀, U) Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower O O' Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      have := congrArg (fun φ => φ.hom a) h.w
      simp at this
      exact this
  have hP : Algebra.IsPushout O Γ(X₀, U) O' Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.1 h
  exact ⟨(Algebra.IsPushout.equiv O Γ(X₀, U) O' _).toRingEquiv, fun a y =>
    Algebra.IsPushout.equiv_tmul O Γ(X₀, U) O' _ a y⟩

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem fieldInclusion_algebraMap {L L' : FunctionFieldForm g K} (h : L ≤ L') (c : L.E) (c' : L'.E) (hc : (c : g.Eb) = (c' : g.Eb)) :
    inclusionOfLE h (algebraMap L.E L.FormField c) = algebraMap L'.E L'.FormField c' := by
  apply L'.incl.injective
  rw [incl_inclusionOfLE, L.compat, L'.compat, hc]

end

theorem exists_injective_sections_pullback_to_field (hT : TensorExtensionEmbedding.{u}) {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K]
    {L L' : FunctionFieldForm g K} (hLL : L ≤ L')
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (κ : O ≃+* L.valuation.integer)
    {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (κ' : O' ≃+* L'.valuation.integer)
    (hκ : ∀ a : O, ((κ' (algebraMap O O' a) : L'.E) : g.Eb) = ((κ a : L.E) : g.Eb)) (hfin : Module.Finite O O')
    {X₀ : Scheme.{u}} [IsIntegral X₀] (f : X₀ ⟶ Spec (CommRingCat.of O)) (MF : Desingularization.SemistableReduction.BlowupModels.SeparatedModel X₀ L.valuation L.FormField)
    (hfn : ∀ y : O, MF.baseFunction f y = algebraMap L.E L.FormField (κ y : L.E))
    (U : X₀.Opens) (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U) :
    ∃ Θ : Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) →+* L'.FormField, Function.Injective Θ ∧
      (∀ z : L'.FormField, ∃ a b, Θ b ≠ 0 ∧ z = Θ a / Θ b) ∧
      (∀ a : Γ(X₀, U), Θ (((pullback.fst f (qm O O')).appLE U (pullback.fst f (qm O O') ⁻¹ᵁ U) le_rfl).hom a) =
        inclusionOfLE hLL (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη a)) ∧
      (∀ y : O', Θ ((τU f U).hom y) = algebraMap L'.E L'.FormField (κ' y : L'.E)) ∧
      (∀ z : L'.FormField, z ∈ Set.range Θ ↔
        z ∈ Algebra.adjoin L'.valuation.integer (inclusionOfLE hLL '' Set.range (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη))) := by
  letI : Algebra O Γ(X₀, U) := (σU f U).hom.toAlgebra
  obtain ⟨e, he⟩ := sections_pullback_tensor (O' := O') f U hU
  letI : Algebra O L'.FormField :=
    ((algebraMap L'.E L'.FormField).comp (L'.valuation.integer.subtype.comp (κ'.toRingHom.comp (algebraMap O O')))).toAlgebra
  have hθ : ∀ a : O, SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη (algebraMap O Γ(X₀, U) a) = algebraMap L.E L.FormField (κ a : L.E) :=
    fun a => SectionsAndPoints.sectionMap_appLE MF.toValuedFunctionFieldModel f κ hfn U hη a
  let θ' : Γ(X₀, U) →ₐ[O] L'.FormField :=
    { (inclusionOfLE hLL).comp (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη) with
      commutes' := fun a => by
        show inclusionOfLE hLL (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη (algebraMap O Γ(X₀, U) a)) = _
        rw [hθ]
        exact fieldInclusion_algebraMap hLL _ _ (hκ a).symm }
  let κ'' : O' →ₐ[O] L'.FormField :=
    { (algebraMap L'.E L'.FormField).comp (L'.valuation.integer.subtype.comp κ'.toRingHom) with
      commutes' := fun a => rfl }
  let ΘT : Γ(X₀, U) ⊗[O] O' →+* L'.FormField := (Algebra.TensorProduct.lift θ' κ'' (fun _ _ => Commute.all _ _)).toRingHom
  have h1 : ∀ a, ΘT (a ⊗ₜ 1) = inclusionOfLE hLL (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη a) := fun a => by
    simp [ΘT, θ']
  have h2 : ∀ y, ΘT (1 ⊗ₜ y) = algebraMap L'.E L'.FormField (κ' y : L'.E) := fun y => by
    simp [ΘT, κ'']
  obtain ⟨hinj, hfr⟩ := hT kk g K L L' hLL O κ O' κ' hκ hfin Γ(X₀, U) (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη)
    (SectionsAndPoints.sectionMap_injective MF.toValuedFunctionFieldModel U hη) hθ ΘT h1 h2
  refine ⟨ΘT.comp e.symm.toRingHom, hinj.comp e.symm.injective, fun z => ?_, fun a => ?_, fun y => ?_, fun z => ?_⟩
  · obtain ⟨a, b, hb, hz⟩ := hfr (fun z => Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.exists_sectionsToField_div_eq MF.toValuedFunctionFieldModel hη hU z) z
    refine ⟨e a, e b, ?_, ?_⟩
    · simpa using hb
    · simpa using hz
  · have : e.symm ((pullback.fst f (qm O O')).appLE U (pullback.fst f (qm O O') ⁻¹ᵁ U) le_rfl |>.hom a) = a ⊗ₜ 1 := by
      rw [e.symm_apply_eq, he, map_one, mul_one]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this, h1]
  · have : e.symm ((τU f U).hom y) = 1 ⊗ₜ y := by
      rw [e.symm_apply_eq, he, map_one, one_mul]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this, h2]
  · have hr : Set.range (ΘT.comp e.symm.toRingHom) = Set.range ΘT := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨e x, by simp⟩
    rw [hr]
    constructor
    · rintro ⟨x, rfl⟩
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul a y =>
        have hxy : a ⊗ₜ[O] y = (a ⊗ₜ[O] (1 : O')) * ((1 : Γ(X₀, U)) ⊗ₜ[O] y) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hxy, map_mul, h1, h2]
        refine mul_mem (Algebra.subset_adjoin ⟨_, ⟨a, rfl⟩, rfl⟩) ?_
        exact Subalgebra.algebraMap_mem _ (κ' y)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · intro hz
      let S : Subalgebra L'.valuation.integer L'.FormField :=
        { ΘT.rangeS with
          algebraMap_mem' := fun c => ⟨1 ⊗ₜ κ'.symm c, by rw [h2, RingEquiv.apply_symm_apply]; rfl⟩ }
      have hle : Algebra.adjoin L'.valuation.integer (inclusionOfLE hLL '' Set.range (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη)) ≤ S := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a ⊗ₜ 1, h1 a⟩
      obtain ⟨x, hx⟩ := hle hz
      exact ⟨x, hx⟩

def integerMapOfLE {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L L' : FunctionFieldForm g K} (h : L ≤ L')
    (c : L.valuation.integer) : L'.valuation.integer :=
  ⟨⟨((c : L.E) : g.Eb), h.1 (c : L.E).2⟩, by
    have := c.2
    simp only [Valuation.mem_integer_iff, DiscreteSubfieldOver.valuation, Valuation.comap_apply] at this ⊢
    exact this⟩

theorem fieldInclusion_algebraMap_integer {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L L' : FunctionFieldForm g K}
    (h : L ≤ L') (c : L.valuation.integer) :
    inclusionOfLE h (algebraMap L.valuation.integer L.FormField c) = algebraMap L'.valuation.integer L'.FormField (integerMapOfLE h c) :=
  fieldInclusion_algebraMap h _ _ rfl

theorem coe_descend_ascend_eq_adjoin {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L L' : FunctionFieldForm g K}
    (h : L ≤ L') (A : Subalgebra L.valuation.integer L.FormField) (hA : A.FG) :
    (L'.restrictSubalgebra (L.baseChangeSubalgebra A) : Set L'.FormField) = Algebra.adjoin L'.valuation.integer (inclusionOfLE h '' A) := by
  classical
  obtain ⟨s, rfl⟩ := hA
  set s' : Finset L'.FormField := s.image (inclusionOfLE h)
  have hs' : L'.incl '' (s' : Set L'.FormField) = L.incl '' (s : Set L.FormField) := by
    ext x; simp [s', incl_inclusionOfLE]
  have hup : L.baseChangeSubalgebra (Algebra.adjoin L.valuation.integer (s : Set L.FormField)) =
      Algebra.adjoin g.vE.integer (L'.incl '' (s' : Set L'.FormField)) := by
    rw [hs']
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ha, rfl⟩
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
      | algebraMap c =>
        have : L.incl (algebraMap L.valuation.integer L.FormField c) = algebraMap g.vE.integer K ⟨((c : L.E) : g.Eb), by
            have := c.2
            simp only [Valuation.mem_integer_iff, DiscreteSubfieldOver.valuation, Valuation.comap_apply] at this
            exact (Valuation.mem_integer_iff _ _).2 this⟩ := L.compat _
        rw [this]; exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    · exact Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)
  rw [hup, (FormsOverSubfield.adjoinHasFormOverSubfield kk g g.E₀ K L' s').2]
  apply le_antisymm
  · exact Algebra.adjoin_mono (by
      intro x hx
      simp only [s', Finset.coe_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, Algebra.subset_adjoin hy, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by simp [s']; exact ⟨x, hx, rfl⟩)
    | algebraMap c => rw [fieldInclusion_algebraMap_integer]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem isIntegral_of_isDomain_sections_preimage {Z X : Scheme.{u}} [IsIntegral X] (p : Z ⟶ X) [IsAffineHom p]
    (hdom : ∀ U : X.Opens, IsAffineOpen U → genericPoint X ∈ U → IsDomain Γ(Z, p ⁻¹ᵁ U)) : IsIntegral Z := by
  have hgen : ∀ (U : X.Opens) (hU : IsAffineOpen U) (hη : genericPoint X ∈ U),
      ∃ ξ : Z, ξ ∈ p ⁻¹ᵁ U ∧ ∀ z ∈ p ⁻¹ᵁ U, ξ ⤳ z := by
    intro U hU hη
    have hZU : IsAffineOpen (p ⁻¹ᵁ U) := hU.preimage p
    haveI := hdom U hU hη
    let y0 : PrimeSpectrum Γ(Z, p ⁻¹ᵁ U) := ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨hZU.fromSpec y0, ?_, fun z hz => ?_⟩
    · have : hZU.fromSpec y0 ∈ Set.range hZU.fromSpec := ⟨y0, rfl⟩
      rwa [hZU.range_fromSpec] at this
    · have : z ∈ Set.range hZU.fromSpec := by rw [hZU.range_fromSpec]; exact hz
      obtain ⟨y, rfl⟩ := this
      have hsp : y0 ⤳ y := (PrimeSpectrum.le_iff_specializes y0 y).1 bot_le
      exact hsp.map hZU.fromSpec.continuous
  have hX : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := fun x => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  have gmem : ∀ {U : X.Opens} {x : X}, x ∈ U → genericPoint X ∈ U := fun {U} {x} hx =>
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  obtain ⟨U0, hU0, hx0⟩ := hX (genericPoint X)
  obtain ⟨ξ, hξU0, hξ⟩ := hgen U0 hU0 hx0
  have hall : ∀ z : Z, ξ ⤳ z := by
    intro z
    obtain ⟨U, hU, hzU⟩ := hX (p z)
    have hηU := gmem hzU
    obtain ⟨_, ⟨U3, hU3, rfl⟩, hη3, h3⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show genericPoint X ∈ ((U ⊓ U0 : X.Opens) : Set X) from ⟨hηU, hx0⟩) (U ⊓ U0).isOpen
    obtain ⟨ξU, hξU, hξU'⟩ := hgen U hU hηU
    obtain ⟨ξ3, hξ3, -⟩ := hgen U3 hU3 hη3
    have h3U : ξ3 ∈ p ⁻¹ᵁ U := (h3 hξ3).1
    have h3U0 : ξ3 ∈ p ⁻¹ᵁ U0 := (h3 hξ3).2
    have hU3mem : ξU ∈ p ⁻¹ᵁ U3 := (hξU' ξ3 h3U).mem_open (p ⁻¹ᵁ U3).isOpen hξ3
    obtain ⟨ξ3', hξ3', hξ3''⟩ := hgen U3 hU3 hη3
    have e1 : ξ ⤳ ξ3' := hξ ξ3' (h3 hξ3').2
    exact e1.trans ((hξ3'' ξU hU3mem).trans (hξU' z hzU))
  have hcl : closure ({ξ} : Set Z) = Set.univ :=
    Set.eq_univ_of_forall fun z => specializes_iff_mem_closure.1 (hall z)
  haveI : IrreducibleSpace Z := (irreducibleSpace_def Z).2 (by
    show IsIrreducible (Set.univ : Set Z)
    rw [← hcl]; exact isIrreducible_singleton.closure)
  haveI : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := fun z => by
    obtain ⟨U, hU, hzU⟩ := hX (p z)
    have hZU : IsAffineOpen (p ⁻¹ᵁ U) := hU.preimage p
    haveI := hdom U hU (gmem hzU)
    letI : Algebra Γ(Z, p ⁻¹ᵁ U) (Z.presheaf.stalk z) :=
      TopCat.Presheaf.algebra_section_stalk Z.presheaf ⟨z, hzU⟩
    have hloc := hZU.isLocalization_stalk ⟨z, hzU⟩
    haveI : IsLocalization (hZU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl (Z.presheaf.stalk z) := hloc
    haveI : IsDomain (Z.presheaf.stalk z) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (S := Z.presheaf.stalk z)
        (M := (hZU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl)
        (fun m hm => mem_nonZeroDivisors_of_ne_zero (fun h => hm (h ▸ Ideal.zero_mem _)))
    infer_instance
  haveI : IsReduced Z := isReduced_of_isReduced_stalk Z
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

theorem fg_of_eq_range_sectionMap {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : ValuedFunctionFieldModel S vk K) {U : S.Opens} (hη : genericPoint S ∈ U) {O : Type u} [CommRing O] (κ : O ≃+* vk.integer)
    (σ : O →+* Γ(S, U)) (hσ : ∀ y, SectionsAndPoints.ψ M U hη (σ y) = algebraMap k K (κ y : k)) (hft : σ.FiniteType)
    (A : Subalgebra vk.integer K) (hA : (A : Set K) = Set.range (SectionsAndPoints.ψ M U hη)) : A.FG := by
  algebraize [σ]
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra O Γ(S, U)).FG)
  classical
  refine ⟨s.image (SectionsAndPoints.ψ M U hη), le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨b, -, rfl⟩ := hx
    show _ ∈ (A : Set K)
    rw [hA]; exact ⟨b, rfl⟩
  · intro y hy
    have hy' : y ∈ (A : Set K) := hy
    rw [hA] at hy'
    obtain ⟨b, rfl⟩ := hy'
    clear hy
    have hb : b ∈ Algebra.adjoin O (s : Set Γ(S, U)) := by rw [hs]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by simp; exact ⟨x, hx, rfl⟩)
    | algebraMap y =>
      have : SectionsAndPoints.ψ M U hη (algebraMap O Γ(S, U) y) = algebraMap vk.integer K (κ y) := hσ y
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem germ_appLE_map {Z X : Scheme.{u}} (p : Z ⟶ X) {U W : X.Opens} (h : W ≤ U) (z : Z) (hz : z ∈ p ⁻¹ᵁ W)
    (x : Γ(X, U)) :
    Z.presheaf.germ (p ⁻¹ᵁ W) z hz ((p.appLE W (p ⁻¹ᵁ W) le_rfl).hom (X.presheaf.map (homOfLE h).op x)) =
      Z.presheaf.germ (p ⁻¹ᵁ U) z (show p z ∈ U from h hz) ((p.appLE U (p ⁻¹ᵁ U) le_rfl).hom x) := by
  have e1 : (p.appLE W (p ⁻¹ᵁ W) le_rfl).hom (X.presheaf.map (homOfLE h).op x) =
      (p.appLE U (p ⁻¹ᵁ W) (fun y hy => h hy)).hom x := by
    have := Scheme.Hom.map_appLE p (U := W) (V := p ⁻¹ᵁ W) (U' := U) le_rfl (homOfLE h).op
    exact congrArg (fun m => m.hom x) this
  have e2 : (p.appLE U (p ⁻¹ᵁ W) (fun y hy => h hy)).hom x =
      Z.presheaf.map (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun y hy => h hy)).op
        ((p.appLE U (p ⁻¹ᵁ U) le_rfl).hom x) := by
    have := Scheme.Hom.appLE_map p (U := U) (V := p ⁻¹ᵁ U) (V' := p ⁻¹ᵁ W) le_rfl
      (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun y hy => h hy)).op
    exact (congrArg (fun m => m.hom x) this).symm
  rw [e1, e2, TopCat.Presheaf.germ_res_apply]

theorem germ_pullbackSnd_eq {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] {X₀ : Scheme.{u}}
    (f : X₀ ⟶ Spec (CommRingCat.of O)) (U : X₀.Opens) (z : ↥(pullback f (qm O O')))
    (hz : z ∈ pullback.fst f (qm O O') ⁻¹ᵁ U) (y : O') :
    (pullback f (qm O O')).presheaf.germ _ z hz ((τU f U).hom y) =
      (pullback f (qm O O')).presheaf.germ ⊤ z trivial
        ((pullback.snd f (qm O O')).appTop ((Scheme.ΓSpecIso (CommRingCat.of O')).inv y)) := by
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE le_top) z hz]
  rfl

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.PullbackSections

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
open Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.PullbackSections
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

theorem pullbackModel_of_tensorExtension (hT : TensorExtensionEmbedding.{u}) : ExistsPullbackModel.{u} := by
  intro kk _ g K _ _ L L' hLL O _ _ _ κ O' _ _ _ _ κ' hκ hfin X₀ _ f MF hfn hin
  obtain ⟨hsep, hlft, hqc, hfl, -⟩ := id hin
  have hTh := fun U hU hη => exists_injective_sections_pullback_to_field hT g hLL κ κ' hκ hfin f MF hfn U hU hη
  have h1 : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap O O'))) := inferInstance
  haveI hpa : IsAffineHom (pullback.fst f (qm O O')) := MorphismProperty.pullback_fst _ _ h1
  have hdom : ∀ U : X₀.Opens, IsAffineOpen U → genericPoint X₀ ∈ U →
      IsDomain Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) := fun U hU hη => by
    obtain ⟨Θ, hinj, -⟩ := hTh U hU hη
    exact hinj.isDomain Θ
  haveI hZ : IsIntegral (pullback f (qm O O')) := isIntegral_of_isDomain_sections_preimage (pullback.fst f (qm O O')) hdom
  have hηZ : ∀ U : X₀.Opens, IsAffineOpen U → genericPoint X₀ ∈ U →
      genericPoint ↥(pullback f (qm O O')) ∈ pullback.fst f (qm O O') ⁻¹ᵁ U := fun U hU hη => by
    haveI := hdom U hU hη
    by_contra hn
    have hbot : pullback.fst f (qm O O') ⁻¹ᵁ U = ⊥ :=
      eq_bot_iff.2 fun (z : ↥(pullback f (qm O O'))) hz => (hn (SectionsAndPoints.genericPoint_mem hz)).elim
    have hsub : Subsingleton Γ(pullback f (qm O O'), ⊥) := inferInstance
    have : Subsingleton Γ(pullback f (qm O O'), pullback.fst f (qm O O') ⁻¹ᵁ U) :=
      Eq.mpr (congrArg (fun W => Subsingleton Γ(pullback f (qm O O'), W)) hbot) hsub
    exact not_subsingleton _ this
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hη0, -⟩ :=
    X₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X₀)) isOpen_univ
  obtain ⟨Θ0, hinj0, hfr0, hfst0, hsnd0, -⟩ := hTh U0 hU0 hη0
  have hV0 : IsAffineOpen (pullback.fst f (qm O O') ⁻¹ᵁ U0) := hU0.preimage _
  haveI : Nonempty (pullback.fst f (qm O O') ⁻¹ᵁ U0) := ⟨⟨_, hηZ U0 hU0 hη0⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (pullback f (qm O O')) _ hV0
  let φ : (pullback f (qm O O')).functionField →+* L'.FormField := IsFractionRing.lift hinj0
  have hφ0 : ∀ t, φ ((pullback f (qm O O')).presheaf.germ (pullback.fst f (qm O O') ⁻¹ᵁ U0) _ (hηZ U0 hU0 hη0) t) = Θ0 t :=
    fun t => IsFractionRing.lift_algebraMap hinj0 t
  have hconst : ∀ y : O', φ ((pullback f (qm O O')).presheaf.germ ⊤ (genericPoint ↥(pullback f (qm O O'))) trivial
      ((pullback.snd f (qm O O')).appTop ((Scheme.ΓSpecIso (CommRingCat.of O')).inv y))) =
      algebraMap L'.E L'.FormField (κ' y : L'.E) := fun y => by
    rw [← germ_pullbackSnd_eq f U0 _ (hηZ U0 hU0 hη0) y, hφ0, hsnd0]
  have hφfst : ∀ (U : X₀.Opens) (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U) (a : Γ(X₀, U)),
      φ ((pullback f (qm O O')).presheaf.germ (pullback.fst f (qm O O') ⁻¹ᵁ U) _ (hηZ U hU hη)
        (((pullback.fst f (qm O O')).appLE U (pullback.fst f (qm O O') ⁻¹ᵁ U) le_rfl).hom a)) =
      inclusionOfLE hLL (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη a) := by
    intro U hU hη a
    obtain ⟨_, ⟨W, hW, rfl⟩, hηW, hWUU⟩ := X₀.isBasis_affineOpens.exists_subset_of_mem_open
      (show genericPoint X₀ ∈ ((U ⊓ U0 : X₀.Opens) : Set X₀) from ⟨hη, hη0⟩) (U ⊓ U0).isOpen
    have hWU : W ≤ U := fun x hx => (hWUU hx).1
    have hWU0 : W ≤ U0 := fun x hx => (hWUU hx).2
    obtain ⟨b, c, hc0, hbc0⟩ := Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.exists_sectionsToField_div_eq MF.toValuedFunctionFieldModel hη0 hU0 (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη a)
    have hc : SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U0 hη0 c ≠ 0 := hc0
    have hbc : SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη a = SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U0 hη0 b / SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U0 hη0 c := hbc0
    have key : X₀.presheaf.map (homOfLE hWU).op a * X₀.presheaf.map (homOfLE hWU0).op c =
        X₀.presheaf.map (homOfLE hWU0).op b := by
      apply SectionsAndPoints.sectionMap_injective MF.toValuedFunctionFieldModel W hηW
      rw [map_mul, SectionsAndPoints.sectionMap_restrict, SectionsAndPoints.sectionMap_restrict, SectionsAndPoints.sectionMap_restrict, hbc, div_mul_cancel₀ _ hc]
    have e := congrArg (fun x => φ ((pullback f (qm O O')).presheaf.germ (pullback.fst f (qm O O') ⁻¹ᵁ W) _ (hηZ W hW hηW)
      (((pullback.fst f (qm O O')).appLE W (pullback.fst f (qm O O') ⁻¹ᵁ W) le_rfl).hom x))) key
    simp only [map_mul] at e
    rw [germ_appLE_map _ hWU, germ_appLE_map _ hWU0, germ_appLE_map _ hWU0, hφ0, hφ0, hfst0, hfst0] at e
    have hc' : inclusionOfLE hLL (SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U0 hη0 c) ≠ 0 := (map_ne_zero _).2 hc
    rw [eq_div_of_mul_eq hc' e, hbc, map_div₀]
  have hbij : Function.Bijective φ := ⟨φ.injective, fun z => by
    obtain ⟨a, b, hb, rfl⟩ := hfr0 z
    refine ⟨algebraMap _ (pullback f (qm O O')).functionField a / algebraMap _ _ b, ?_⟩
    rw [map_div₀]
    exact congrArg₂ (· / ·) (IsFractionRing.lift_algebraMap hinj0 a) (IsFractionRing.lift_algebraMap hinj0 b)⟩
  let M0 : ValuedFunctionFieldModel (pullback f (qm O O')) L'.valuation L'.FormField :=
    { φ := φ
      bij := hbij
      kin := fun z c => ⟨(pullback f (qm O O')).presheaf.germ ⊤ z trivial
          ((pullback.snd f (qm O O')).appTop ((Scheme.ΓSpecIso (CommRingCat.of O')).inv (κ'.symm c))), by
        rw [Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.stalkToFunctionField_germ, hconst, RingEquiv.apply_symm_apply]⟩ }
  have hfn' : ∀ y : O', M0.baseFunction (pullback.snd f (qm O O')) y = algebraMap L'.E L'.FormField (κ' y : L'.E) := hconst
  haveI : IsSeparated (pullback.snd f (qm O O')) := inferInstance
  obtain ⟨M', hM'⟩ := modelOfScheme L'.E L'.valuation O' κ' L'.FormField _ (pullback.snd f (qm O O')) M0 inferInstance hfn'
  refine ⟨hZ, M', ?_, fun U hU hη => ⟨hηZ U hU hη, ?_⟩⟩
  · intro y; rw [hM']; exact hfn' y
  · obtain ⟨Θ, hinj, -, hfstU, hsndU, hrange⟩ := hTh U hU hη
    have hext : ∀ t, φ ((pullback f (qm O O')).presheaf.germ _ _ (hηZ U hU hη) t) = Θ t := by
      have := (isPushout_sections (O' := O') f U hU).hom_ext (W := CommRingCat.of L'.FormField)
        (k := CommRingCat.ofHom (φ.comp ((pullback f (qm O O')).presheaf.germ _ _ (hηZ U hU hη)).hom))
        (l := CommRingCat.ofHom Θ) ?_ ?_
      · intro t; exact congrArg (fun m => m.hom t) this
      · ext a
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
        exact (hφfst U hU hη a).trans (hfstU a).symm
      · ext y
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
        rw [germ_pullbackSnd_eq, hconst, hsndU]
    have hFG : (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη).FG := by
      have hft : (((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ f.appLE ⊤ U le_top).hom).FiniteType := by
        have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
          HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f hlft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
        rw [CommRingCat.hom_comp]
        exact h1.comp (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (CommRingCat.of O)).commRingCatIsoToRingEquiv.symm.surjective)
      exact fg_of_eq_range_sectionMap MF.toValuedFunctionFieldModel hη κ _ (SectionsAndPoints.sectionMap_appLE MF.toValuedFunctionFieldModel f κ hfn U hη) hft _ rfl
    have hd := coe_descend_ascend_eq_adjoin hLL _ hFG
    ext y
    have e2 : y ∈ L'.restrictSubalgebra (L.baseChangeSubalgebra (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη)) ↔
        y ∈ Algebra.adjoin L'.valuation.integer (inclusionOfLE hLL '' (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη : Set L.FormField)) := by
      rw [← SetLike.mem_coe, hd, SetLike.mem_coe]
    rw [e2]
    change (∃ t, M'.φ _ = y) ↔ _
    rw [hM']
    change (∃ t, φ _ = y) ↔ _
    simp_rw [hext]
    exact hrange y

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
