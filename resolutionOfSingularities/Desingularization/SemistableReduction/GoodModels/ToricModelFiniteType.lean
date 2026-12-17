import Desingularization.SemistableReduction.GoodModels.KummerBaseChange
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.StalkSubalgebra
import Desingularization.SemistableReduction.GoodModels.ChartSectionsCorrespondence
import Desingularization.SemistableReduction.GoodModels.ModelOfScheme
import Desingularization.SemistableReduction.GoodModels.SpreadModel
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheafPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.UniqueDominatingPoint

open AlgebraicGeometry CategoryTheory Limits
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

section
variable {O O' : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']

theorem algebraMap_injective_of_finite [Module.Finite O O'] : Function.Injective (algebraMap O O') := by
  rw [injective_iff_map_eq_zero]
  by_contra hne
  push Not at hne
  obtain ⟨a, ha, ha0⟩ := hne
  have hI : RingHom.ker (algebraMap O O') ≠ ⊥ := fun h => ha0 (by
    have : a ∈ RingHom.ker (algebraMap O O') := ha
    rw [h] at this
    exact this)
  have hmax : (RingHom.ker (algebraMap O O')).IsMaximal := (RingHom.ker_isPrime _).isMaximal hI
  let ψ : O ⧸ RingHom.ker (algebraMap O O') →+* O' :=
    Ideal.Quotient.lift _ (algebraMap O O') fun x hx => hx
  let _ : Algebra (O ⧸ RingHom.ker (algebraMap O O')) O' := ψ.toAlgebra
  have : IsScalarTower O (O ⧸ RingHom.ker (algebraMap O O')) O' :=
    IsScalarTower.of_algebraMap_eq fun x => (Ideal.Quotient.lift_mk _ _ _).symm
  have : Algebra.IsIntegral O O' := Algebra.IsIntegral.of_finite O O'
  have : Algebra.IsIntegral (O ⧸ RingHom.ker (algebraMap O O')) O' :=
    Algebra.IsIntegral.tower_top O
  have hF : IsField (O ⧸ RingHom.ker (algebraMap O O')) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax
  have hF' : IsField O' := isField_of_isIntegral_of_isField' hF
  exact IsDiscreteValuationRing.not_a_field O' ((IsLocalRing.isField_iff_maximalIdeal_eq).mp hF')

end

theorem extension_of_dvr : ExistsFormOfFiniteExtension.{u} := by
  intro kk _ _ _ g _ K _ _ L O _ _ _ κ O' _ _ _ _ ϖ' hfin hϖ' hF
  let ι : O →+* g.Eb := L.E.subtype.comp (L.valuation.integer.subtype.comp κ.toRingHom)
  have hιv : ∀ a, g.vE (ι a) ≤ 1 := fun a => (κ a).2
  have hιinj : Function.Injective ι :=
    Subtype.val_injective.comp (Subtype.val_injective.comp κ.injective)
  have hinj : Function.Injective (algebraMap O O') := algebraMap_injective_of_finite
  let _ : Algebra O g.Eb := ι.toAlgebra
  have : IsAlgClosed g.Eb := g.ground.1
  have : Module.IsTorsionFree O O' := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.IsTorsionFree O g.Eb := Module.isTorsionFree_iff_algebraMap_injective.mpr hιinj
  have : Algebra.IsIntegral O O' := Algebra.IsIntegral.of_finite O O'
  let σa : O' →ₐ[O] g.Eb := IsAlgClosed.lift
  let σ : O' →+* g.Eb := σa.toRingHom
  have hσι : ∀ a, σ (algebraMap O O' a) = ι a := fun a => σa.commutes a

  let ιo : O →+* g.vE.integer := ι.codRestrict g.vE.integer hιv
  have V1 : ∀ y, g.vE (σ y) ≤ 1 := by
    intro y
    have hint : IsIntegral g.vE.integer (σ y) :=
      IsIntegral.map_of_comp_eq ιo σ (by ext a; exact (hσι a).symm) (Algebra.IsIntegral.isIntegral y)
    exact (Valuation.integer.integers g.vE).mem_of_integral hint

  have V2 : ∀ y : O', IsUnit y → g.vE (σ y) = 1 := by
    intro y hy
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hy
    have h1 : g.vE (σ y) * g.vE (σ w) = 1 := by rw [← map_mul, ← map_mul, hw, map_one, map_one]
    refine le_antisymm (V1 y) ?_
    by_contra hlt
    push Not at hlt
    have : g.vE (σ y) * g.vE (σ w) < 1 := mul_lt_one_of_lt_of_le hlt (V1 w)
    exact this.ne h1

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hιϖ : g.vE (ι ϖ) < 1 := by
    have hnu : ¬ IsUnit (κ ϖ) := fun h => hϖ.not_isUnit ((isUnit_map_iff κ ϖ).mp h)
    exact lt_of_le_of_ne (κ ϖ).2 fun h =>
      hnu (((Valuation.integer.integers L.valuation).isUnit_iff_valuation_eq_one).mpr h)
  have hιϖ0 : ι ϖ ≠ 0 := by rw [← map_zero ι]; exact fun h => hϖ.ne_zero (hιinj h)

  have hnu : ¬ IsUnit (algebraMap O O' ϖ) := fun h => by
    have := V2 _ h
    rw [hσι] at this
    exact hιϖ.ne this
  have hne0 : algebraMap O O' ϖ ≠ 0 := fun h => hϖ.ne_zero (hinj (by rw [h, map_zero]))
  obtain ⟨e, v, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne0 hϖ'
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hnu (by rw [he, pow_zero, mul_one]; exact v.isUnit)
  have V4 : g.vE (σ ϖ') < 1 := by
    have h1 : g.vE (σ (algebraMap O O' ϖ)) = g.vE (σ ϖ') ^ e := by
      rw [he, map_mul, map_mul, V2 _ v.isUnit, one_mul, map_pow, map_pow]
    rw [hσι] at h1
    by_contra hge
    have hv1 : g.vE (σ ϖ') = 1 := le_antisymm (V1 _) (not_lt.mp hge)
    rw [hv1, one_pow] at h1
    exact hιϖ.ne h1
  have V4' : σ ϖ' ≠ 0 := by
    intro h0
    have : σ (algebraMap O O' ϖ) = 0 := by
      rw [he, map_mul, map_pow, h0, zero_pow he0, mul_zero]
    rw [hσι] at this
    exact hιϖ0 this
  have V6 : ∀ y : O', ¬ IsUnit y → g.vE (σ y) < 1 := by
    intro y hy
    by_cases y0 : y = 0
    · rw [y0, map_zero, map_zero]; exact zero_lt_one
    obtain ⟨n, w, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible y0 hϖ'
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hy (by rw [hn, pow_zero, mul_one]; exact w.isUnit)
    rw [hn, map_mul, map_mul, V2 _ w.isUnit, one_mul, map_pow, map_pow]
    exact pow_lt_one₀ zero_le V4 hn0
  have V5 : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra y0
    obtain ⟨n, w, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible y0 hϖ'
    have hw : σ w ≠ 0 := fun h => by
      have := V2 _ w.isUnit
      rw [h, map_zero] at this
      exact zero_ne_one this
    rw [hn, map_mul, map_pow] at hy
    exact mul_ne_zero hw (pow_ne_zero _ V4') hy
  let E' : Subfield g.Eb := Subfield.closure (Set.range σ)
  have hrE : ∀ y, σ y ∈ E' := fun y => Subfield.subset_closure ⟨y, rfl⟩
  have W1 : ∀ x ∈ E', g.vE x ≤ 1 → ∃ y, σ y = x := by
    intro x hx hv
    rw [Subfield.mem_closure_iff] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [← RingHom.coe_range, Subring.closure_eq] at ha hb
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    by_cases b0 : b' = 0
    · exact ⟨0, by simp [b0]⟩
    by_cases a0 : a' = 0
    · exact ⟨0, by simp [a0]⟩
    obtain ⟨k, u, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible a0 hϖ'
    obtain ⟨m, w, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible b0 hϖ'
    have hw0 : σ w ≠ 0 := fun h => by
      have := V2 _ w.isUnit
      rw [h, map_zero] at this
      exact zero_ne_one this
    by_cases hkm : m ≤ k
    · refine ⟨u * ↑w⁻¹ * ϖ' ^ (k - m), ?_⟩
      have hwi : σ ↑w⁻¹ = (σ w)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, Units.inv_mul, map_one]
      rw [hk, hm]
      simp only [map_mul, map_pow]
      rw [pow_sub₀ _ V4' hkm, hwi]
      field_simp
    · exfalso
      push Not at hkm
      rw [hk, hm, map_mul, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul, V2 _ u.isUnit,
        V2 _ w.isUnit, one_mul, one_mul, map_pow, map_pow] at hv
      have hpos : 0 < g.vE (σ ϖ') := (Valuation.pos_iff _).mpr V4'
      have hlt : g.vE (σ ϖ') ^ m < g.vE (σ ϖ') ^ k := pow_lt_pow_right_of_lt_one₀ hpos V4 hkm
      have := (div_le_one (pow_pos hpos m)).mp hv
      exact absurd this (not_le.mpr hlt)
  have hsub : ∀ x ∈ L.E, g.vE x ≤ 1 → x ∈ E' := by
    intro x hx hv
    have : σ (algebraMap O O' (κ.symm ⟨⟨x, hx⟩, hv⟩)) = x := by
      rw [hσι]
      simp [ι]
    rw [← this]
    exact hrE _
  have W2 : L.E ≤ E' := by
    intro x hx
    by_cases hv : g.vE x ≤ 1
    · exact hsub x hx hv
    · push Not at hv
      have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hv; exact absurd hv (not_lt.mpr zero_le)
      have hvi : g.vE x⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ hv.le
      have := hsub x⁻¹ (L.E.inv_mem hx) hvi
      simpa using E'.inv_mem this
  classical
  have hfinE : ∃ s : Finset g.Eb, E' = Subfield.closure (↑g.E₀ ∪ ↑s) := by
    obtain ⟨s0, hs0⟩ := L.fin
    obtain ⟨t, ht⟩ := hfin.fg_top
    refine ⟨s0 ∪ t.image σ, le_antisymm ?_ ?_⟩
    · have hLC : L.E ≤ Subfield.closure (↑g.E₀ ∪ ↑(s0 ∪ t.image σ)) := by
        rw [hs0]
        exact Subfield.closure_mono (Set.union_subset_union_right _ (by simp))
      refine Subfield.closure_le.mpr ?_
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ Submodule.span O (t : Set O') := by rw [ht]; trivial
      induction hy using Submodule.span_induction with
      | mem x hx => exact Subfield.subset_closure (Or.inr (by simp; exact Or.inr ⟨x, hx, rfl⟩))
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul, hσι]
        exact mul_mem (hLC (κ a).1.2) hx
    · refine Subfield.closure_le.mpr (Set.union_subset (fun x hx => W2 (L.le hx)) ?_)
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact W2 (by rw [hs0]; exact Subfield.subset_closure (Or.inr h))
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h
        exact hrE y
  have hmax : IsLocalRing.maximalIdeal O' = Ideal.span {ϖ'} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ').mp hϖ'
  let L' : DiscreteSubfield g :=
    { E := E'
      le := L.le.trans W2
      fin := hfinE
      pim := W2 L.pim
      ϖ := σ ϖ'
      mem := hrE ϖ'
      ne := V4'
      lt := V4
      unif := by
        intro x hx hlt
        obtain ⟨y, rfl⟩ := W1 x hx hlt.le
        have hy : ¬ IsUnit y := fun h => hlt.ne (V2 y h)
        have hym : y ∈ IsLocalRing.maximalIdeal O' := (IsLocalRing.mem_maximalIdeal y).mpr hy
        rw [hmax, Ideal.mem_span_singleton'] at hym
        obtain ⟨z, rfl⟩ := hym
        exact ⟨σ z, hrE z, V1 z, by rw [map_mul, mul_comm]⟩ }
  have hLE : L.E ≤ L'.E := W2
  let _ := (L.toCompositum L').toAlgebra
  let L'' : FunctionFieldForm g K :=
    { toDiscreteSubfieldOver := L'
      FormField := L.compositum L'
      incl := (L.compositum L').subtype
      compat := fun c => rfl
      fg := L.exists_finset_adjoin_eq_top_compositum L' hLE
      ld := by
        intro n f c hs hc
        obtain ⟨D, _, hD0, hfD⟩ := L.exists_forall_mul_mem_subringClosure_compositum L' f
        obtain ⟨N, hh, a, ha, hx⟩ :=
          L.exists_eq_sum_inclusion_of_forall_mem_closure L' n (fun i => (f i : K) * D) (fun i => L.mem_closure_compositumGenerators_of_mem_subringClosure L' (hfD i))
        have hs' : ∑ i, algebraMap g.Eb K (c i) * ((f i : K) * D) = 0 := by
          rw [show (∑ i, algebraMap g.Eb K (c i) * ((f i : K) * D)) =
              (∑ i, algebraMap g.Eb K (c i) * (L.compositum L').subtype (f i)) * D by
                simp [Finset.sum_mul, mul_assoc], hs, zero_mul]
        obtain ⟨e, he, he0, hes⟩ := L.exists_subfield_dependence_of_eq_sum_inclusion L' hLE N hh _ a ha hx c hc hs'
        refine ⟨e, he, he0, ?_⟩
        have : (∑ i, algebraMap g.Eb K (e i) * (L.compositum L').subtype (f i)) * D = 0 := by
          rw [← hes]; simp [Finset.sum_mul, mul_assoc]
        exact (mul_eq_zero.mp this).resolve_right hD0
      gen := L.exists_eq_sum_algebraMap_mul_compositum L' }
  have hLL : L ≤ L'' := L.prod_fieldRange_le_of_le L' hLE _ (by rintro _ ⟨y, rfl⟩; exact L.inclusion_mem_compositum L' y)
  let θ : O' →+* L''.valuation.integer := (σ.codRestrict E' hrE).codRestrict L''.valuation.integer V1
  have hθ : Function.Bijective θ := by
    refine ⟨fun y z h => V5 (congrArg (fun w : L''.valuation.integer => ((w : L''.E) : g.Eb)) h), ?_⟩
    rintro ⟨⟨x, hx⟩, hv⟩
    obtain ⟨y, hy⟩ := W1 x hx hv
    exact ⟨y, Subtype.ext (Subtype.ext hy)⟩
  let κ' : O' ≃+* L''.valuation.integer := RingEquiv.ofBijective θ hθ
  have hker : ∀ y ∈ IsLocalRing.maximalIdeal O', (g.ρ.comp (σ.codRestrict g.vE.integer V1)) y = 0 := by
    intro y hy
    exact (g.ρ_ker _).mpr (V6 y ((IsLocalRing.mem_maximalIdeal y).mp hy))
  let χ : IsLocalRing.ResidueField O' →+* kk :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal O') (g.ρ.comp (σ.codRestrict g.vE.integer V1)) hker
  exact ⟨L'', κ', hLL, fun a => hσι a, rfl, χ.charZero⟩

theorem isRadical_span_of_isReduced_fiber {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    {V : Scheme.{u}} (pv : V ⟶ Spec (CommRingCat.of O')) {ϖ : O'} (hϖ : Irreducible ϖ)
    (hred : IsReduced (pullback pv (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O')))))
    {U : V.Opens} (hU : IsAffineOpen U) :
    (Ideal.span {((Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ pv.appLE ⊤ U le_top).hom ϖ}).IsRadical := by
  let φ : CommRingCat.of O' ⟶ Γ(V, U) := (Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ pv.appLE ⊤ U le_top
  have hφ : hU.fromSpec ≫ pv = Spec.map φ := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec pv (isAffineOpen_top _) hU le_top, IsAffineOpen.fromSpec_top,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have h1 : IsReduced (pullback hU.fromSpec
      (pullback.fst pv (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O'))))) :=
    isReduced_of_isOpenImmersion (pullback.snd _ _)
  have h2 : IsReduced (pullback (hU.fromSpec ≫ pv) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O')))) :=
    isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso pv _ hU.fromSpec).inv
  algebraize [φ.hom]
  have h3 : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap O' Γ(V, U))))
      (Spec.map (CommRingCat.ofHom (algebraMap O' (IsLocalRing.ResidueField O'))))) :=
    have e1 : hU.fromSpec ≫ pv = Spec.map (CommRingCat.ofHom (algebraMap O' Γ(V, U))) := hφ
    have e2 : Spec.map (CommRingCat.ofHom (IsLocalRing.residue O')) =
        Spec.map (CommRingCat.ofHom (algebraMap O' (IsLocalRing.ResidueField O'))) := rfl
    isReduced_of_isOpenImmersion (pullback.congrHom e1 e2).inv
  have h4 : IsReduced (Spec (CommRingCat.of (Γ(V, U) ⊗[O'] IsLocalRing.ResidueField O'))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso O' Γ(V, U) (IsLocalRing.ResidueField O')).inv
  have h5 : _root_.IsReduced (Γ(V, U) ⊗[O'] IsLocalRing.ResidueField O') :=
    (affine_isReduced_iff (CommRingCat.of _)).mp h4
  have h5' : _root_.IsReduced (Γ(V, U) ⊗[O'] (O' ⧸ IsLocalRing.maximalIdeal O')) := h5
  have h6 : _root_.IsReduced (Γ(V, U) ⧸ (IsLocalRing.maximalIdeal O').map (algebraMap O' Γ(V, U))) :=
    isReduced_of_injective (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(V, U) (IsLocalRing.maximalIdeal O'))
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(V, U) (IsLocalRing.maximalIdeal O')).injective
  have h7 := (Ideal.isRadical_iff_quotient_reduced _).mpr h6
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span, Set.image_singleton] at h7
  exact h7

theorem radical_of_reduced : UniformizerIdealRadicalOfReduced.{u} := by
  intro k _ vk O' _ _ _ κ' Ks _ _ V _ pv M ϖ hfn hϖ hred S hS y n hy hyn hn
  obtain ⟨v, rfl⟩ := hS
  obtain ⟨_, ⟨U, hU, rfl⟩, hvU, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
  have hrad := isRadical_span_of_isReduced_fiber pv hϖ hred hU
  set φ : CommRingCat.of O' ⟶ Γ(V, U) := (Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ pv.appLE ⊤ U le_top
  let x : (U : Set V) := ⟨v, hvU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk V.presheaf x
  have hloc := hU.isLocalization_stalk x
  have hrad' : (Ideal.span {algebraMap Γ(V, U) (V.presheaf.stalk (x : V)) (φ.hom ϖ)}).IsRadical := by
    have h := IsLocalization.map_radical (hU.primeIdealOf x).asIdeal.primeCompl (V.presheaf.stalk (x : V))
      (Ideal.span {φ.hom ϖ})
    rw [hrad.radical, Ideal.map_span, Set.image_singleton] at h
    intro a ha
    rw [← h] at ha
    exact ha
  let ρ := Desingularization.SemistableReduction.NormalizedBlowups.StalkSubalgebra.stalkEquivStalkSubalgebra M v
  have hg : ((ρ (algebraMap Γ(V, U) (V.presheaf.stalk (x : V)) (φ.hom ϖ)) : M.stalkSubalgebra v) : Ks) =
      algebraMap k Ks (κ' ϖ : k) := by
    rw [← hfn ϖ]
    show M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField v).hom ((V.presheaf.germ U v hvU).hom (φ.hom ϖ))) = _
    rw [Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ]
    simp only [Desingularization.SemistableReduction.LevelIdeals.ValuedFunctionFieldModel.baseFunction, φ, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.appLE]
    rw [TopCat.Presheaf.germ_res_apply]
    rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hyn
  let a : V.presheaf.stalk (x : V) := ρ.symm ⟨y, hy⟩
  have ha : a ^ n ∈ Ideal.span {algebraMap Γ(V, U) (V.presheaf.stalk (x : V)) (φ.hom ϖ)} := by
    refine Ideal.mem_span_singleton'.mpr ⟨ρ.symm c, ?_⟩
    apply ρ.injective
    apply Subtype.ext
    rw [map_mul, map_pow, ρ.apply_symm_apply, ρ.apply_symm_apply]
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [hg, ← hc]
    rfl
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hrad' ⟨n, ha⟩)
  refine Submodule.mem_span_singleton.mpr ⟨ρ d, ?_⟩
  have : (⟨y, hy⟩ : M.stalkSubalgebra v) = ρ d * ρ (algebraMap Γ(V, U) (V.presheaf.stalk (x : V)) (φ.hom ϖ)) := by
    rw [← map_mul, hd, ρ.apply_symm_apply]
  have h2 := congrArg Subtype.val this
  simp only [MulMemClass.coe_mul] at h2
  rw [hg] at h2
  rw [h2]
  rfl

theorem monomialCone_fg {n k : ℕ} (nr : Fin k → (Fin n → ℤ) →+ ℤ) : (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr).FG := by
  classical
  have hlin : ∀ (j : Fin k) (a : Fin n → ℤ), nr j a = ∑ i, nr j (Pi.single i 1) * a i := by
    intro j a
    conv_lhs => rw [show a = ∑ i, a i • Pi.single i (1 : ℤ) by
      funext t; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, smul_eq_mul, mul_comm]
  obtain ⟨G, hG, hgen⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.gordan_cone_lattice_points_fg (fun j i => nr j (Pi.single i 1))
  refine (AddSubmonoid.fg_iff _).2 ⟨↑G, le_antisymm ?_ ?_, G.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro g hg j
    rw [hlin]
    exact hG g hg j
  · intro a ha
    obtain ⟨m, hm⟩ := hgen a fun j => by rw [← hlin]; exact ha j
    rw [← hm]
    exact AddSubmonoid.sum_mem _ fun g hg => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure hg) _

theorem toricModel_finiteType (O' : Type u) [CommRing O'] {n k : ℕ} (nr : Fin k → (Fin n → ℤ) →+ ℤ)
    (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1) (s : ℕ) (ϖ : O') :
    Algebra.FiniteType O' (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) := by
  have : AddMonoid.FG (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) := (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (monomialCone_fg nr)
  have : Algebra.FiniteType O' (AddMonoidAlgebra O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr)) := AddMonoidAlgebra.finiteType_of_fg _ _
  exact Algebra.FiniteType.trans (S := AddMonoidAlgebra O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⧸
    Ideal.span {AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) (1 : O') -
      algebraMap O' (AddMonoidAlgebra O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr)) ϖ}) inferInstance inferInstance

theorem chart_of_toric : ExistsToricChartOfLocallyToric.{u} := by
  intro k _ vk O' _ _ _ κ' Ks _ _ V _ pv M hfn hnor htor v
  obtain ⟨U, n, k', s, nr, q₀, hq, ϖ, h, hvU, hsh, hϖ, heth, hcomm⟩ := htor v
  obtain ⟨_, ⟨W, hW, rfl⟩, hvW, hWU⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open hvU U.isOpen
  have hWU' : W ≤ U := hWU
  have : IsAffine W := hW
  have : Etale h := heth
  have : Etale (V.homOfLE hWU' ≫ h) := inferInstance
  have hE : RingHom.Etale (V.homOfLE hWU' ≫ h).appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp this
  set hWh := V.homOfLE hWU' ≫ h with hWh_def
  let ψT := (Scheme.ΓSpecIso _).inv ≫ hWh.appTop ≫ (Scheme.Opens.topIso W).hom
  have hψα : CommRingCat.ofHom (algebraMap O' (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ)) ≫ ψT =
      (Scheme.ΓSpecIso _).inv ≫ pv.appLE ⊤ W le_top := by
    have h1 : hWh ≫ Spec.map (CommRingCat.ofHom (algebraMap O' _)) = Scheme.Opens.ι W ≫ pv := by
      rw [hWh_def, Category.assoc, hcomm, ← Category.assoc, Scheme.homOfLE_ι]
    have h2 := congrArg Scheme.Hom.appTop h1
    simp only [Scheme.Hom.comp_appTop] at h2
    simp only [ψT, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
    simp only [Category.assoc, reassoc_of% h2]
    congr 1
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    erw [← Functor.map_comp]
    rfl
  have hψE : RingHom.Etale ψT.hom := by
    simp only [ψT, CommRingCat.hom_comp]
    refine RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv)) ?_
    exact RingHom.Etale.stableUnderComposition _ _ hE
      (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.Opens.topIso W).hom))
  have hkG := SectionsAndPoints.exists_globalSection_map_eq_algebraMap M pv κ' hfn
  have hη : genericPoint V ∈ W := SectionsAndPoints.genericPoint_mem hvW
  let σ : O' →+* Γ(V, W) := ((Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ pv.appLE ⊤ W le_top).hom
  have hσ : ∀ y, SectionsAndPoints.ψ M W hη (σ y) = algebraMap k Ks (κ' y : k) := SectionsAndPoints.sectionMap_appLE M pv κ' hfn W hη
  have hσT : σ = ψT.hom.comp (algebraMap O' (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ)) := by
    have h3 := congrArg CommRingCat.Hom.hom hψα
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h3
    exact h3.symm
  have hft : σ.FiniteType := by
    rw [hσT]
    refine RingHom.FiniteType.comp ?_ ?_
    · let _ := ψT.hom.toAlgebra
      have : Algebra.FinitePresentation (CommRingCat.of (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ))
          Γ(V, W) :=
        ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp hψE).2.finitePresentation
      exact (inferInstance : Algebra.FiniteType (CommRingCat.of (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ))
        Γ(V, W))
    · have := toricModel_finiteType O' nr q₀ hq s ϖ
      exact RingHom.finiteType_algebraMap.mpr this
  let e := SectionsAndPoints.eU M hkG W hη
  let φ := e.toRingHom.comp ψT.hom
  refine ⟨SectionsAndPoints.A M hkG W hη, n, k', s, nr, q₀, hq, ϖ, φ,
    SectionsAndPoints.isAffineChart_sectionSubalgebra M hkG hW hη κ' σ hσ hft (fun x _ => hnor x), SectionsAndPoints.point_mem_spec M hkG hW hvW, hsh, hϖ,
    RingHom.Etale.stableUnderComposition _ _ hψE (RingHom.Etale.of_bijective e.bijective), fun y => ?_⟩
  have hy := hσ y
  rw [hσT] at hy
  exact hy

@[instance_reducible]
noncomputable def discretelyValuedBaseSubfieldOfUniformizer {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer) (ϖ : O') (hϖ : Irreducible ϖ) : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk where
  E₀ := ⊤
  alg := fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subfield k))
  ϖ₀ := (κ' ϖ : k)
  mem := trivial
  ne := fun h => hϖ.ne_zero (κ'.injective (by rw [map_zero]; exact Subtype.ext h))
  lt := by
    have hnu : ¬ IsUnit (κ' ϖ) := fun h => hϖ.not_isUnit ((isUnit_map_iff κ' ϖ).mp h)
    exact lt_of_le_of_ne (κ' ϖ).2 fun h =>
      hnu (((Valuation.integer.integers vk).isUnit_iff_valuation_eq_one).mpr h)
  unif := by
    intro x _ hx
    let y : vk.integer := ⟨x, hx.le⟩
    have hy : ¬ IsUnit (κ'.symm y) := fun h => by
      have h2 := (isUnit_map_iff κ'.symm y).mp h
      exact hx.ne (((Valuation.integer.integers vk).isUnit_iff_valuation_eq_one).mp h2)
    have hm : κ'.symm y ∈ IsLocalRing.maximalIdeal O' := (IsLocalRing.mem_maximalIdeal _).mpr hy
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton'] at hm
    obtain ⟨z, hz⟩ := hm
    refine ⟨(κ' z : k), trivial, (κ' z).2, ?_⟩
    have : y = κ' ϖ * κ' z := by rw [← map_mul, mul_comm, hz, RingEquiv.apply_symm_apply]
    exact congrArg Subtype.val this

theorem ideal_of_idealSheaf : CoherentIdealOfIdealSheaf.{u} := by
  intro k _ vk _ O' _ _ _ κ' Ks _ _ Z _ pz MZ I ϖ hsep hlft hqc hfn hvar hϖ hsupp
  let LB : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk := discretelyValuedBaseSubfieldOfUniformizer κ' ϖ hϖ
  have hD : @Desingularization.SemistableReduction.LevelIdeals.IsDiscreteBase k _ vk LB := rfl
  have hB := @Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints k _ vk LB (@Desingularization.SemistableReduction.LevelIdeals.isCoherentAtChartsAndPoints_of_isDiscreteBase k _ vk LB hD)
  have hG := @Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties k _ vk LB hB
  have hV := @Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties k _ vk LB hB hG
  obtain ⟨MF, hMF⟩ := modelOfScheme k vk O' κ' Ks Z pz MZ hsep hfn
  subst hMF
  have hinj : ∀ x y : Z, MF.stalkSubalgebra x = MF.stalkSubalgebra y → x = y := by
    intro x y hxy
    have hloc := Desingularization.SemistableReduction.BlowupModels.localRingMemSpecSelf k Ks Z MF x
    refine Desingularization.SemistableReduction.BlowupModels.dominatingPointUnique k Ks Z MF (MF.stalkSubalgebra x) x y hloc ⟨le_rfl, subset_rfl⟩ ?_
    rw [hxy]
    exact ⟨le_rfl, subset_rfl⟩
  have hkG := SectionsAndPoints.exists_globalSection_map_eq_algebraMap MF.toValuedFunctionFieldModel pz κ' hfn

  let σ : ∀ U : Z.Opens, O' →+* Γ(Z, U) := fun U =>
    ((Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ pz.appLE ⊤ U le_top).hom

  have hrad : ∀ U : Z.affineOpens, σ U.1 ϖ ∈ (I.ideal U).radical := by
    intro U
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hIp, hp⟩
    let y : PrimeSpectrum Γ(Z, U.1) := ⟨p, hp⟩
    have hU' : IsAffineOpen U.1 := U.2
    have hyU := SectionsAndPoints.fromSpec_mem hU' y
    have hmem : ∀ a : Γ(Z, U.1), hU'.fromSpec y ∈ Z.basicOpen a ↔ a ∉ p := by
      intro a
      show y ∈ hU'.fromSpec ⁻¹ᵁ Z.basicOpen a ↔ _
      rw [hU'.fromSpec_preimage_basicOpen]
      rfl
    have hsy : hU'.fromSpec y ∈ I.support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU, Scheme.mem_zeroLocus_iff]
      intro a ha
      rw [hmem]
      exact not_not.mpr (hIp ha)
    have hc := hsupp _ hsy
    by_contra hϖp
    have h0 : hU'.fromSpec y ∈ Z.basicOpen (σ U.1 ϖ) := (hmem _).mpr hϖp
    have h1 : Z.basicOpen (σ U.1 ϖ) ≤
        pz ⁻¹ᵁ (Spec (CommRingCat.of O')).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom ϖ) := by
      rw [Scheme.preimage_basicOpen]
      simp only [σ, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.appLE]
      rw [Scheme.basicOpen_res]
      exact inf_le_right
    have h2 := h1 h0
    rw [Scheme.Hom.mem_preimage, hc, basicOpen_eq_of_affine] at h2
    exact h2 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
  refine ⟨?_, ?_⟩
  · refine @Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isCoherentIdealSheaf_of_locally_finitely_generated k _ vk LB hB hG hV Ks _ _ _ _ ?_
    rintro R ⟨x, rfl⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hη := SectionsAndPoints.genericPoint_mem hxU
    have hft : (σ U).FiniteType := by
      have h1 := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) pz hlft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
      exact RingHom.FiniteType.comp h1
        (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2)
    have hnor : ∀ x' ∈ U, IsIntegrallyClosed (Z.presheaf.stalk x') := fun x' _ =>
      have := isIntegrallyClosed_of_mem_of_isVariety hvar (⟨x', rfl⟩ : MF.stalkSubalgebra x' ∈ MF.stalkSpace)
      IsIntegrallyClosed.of_equiv (Desingularization.SemistableReduction.NormalizedBlowups.StalkSubalgebra.stalkEquivStalkSubalgebra MF.toValuedFunctionFieldModel x').symm
    have hσ := SectionsAndPoints.sectionMap_appLE MF.toValuedFunctionFieldModel pz κ' hfn U hη
    have hnoeth : IsNoetherianRing Γ(Z, U) := by
      algebraize [σ U]
      exact Algebra.FiniteType.isNoetherianRing O' _
    obtain ⟨G, hGspan⟩ := (I.ideal ⟨U, hU⟩).fg_of_isNoetherianRing
    refine ⟨SectionsAndPoints.A MF.toValuedFunctionFieldModel hkG U hη, SectionsAndPoints.ψ MF.toValuedFunctionFieldModel U hη '' G,
      SectionsAndPoints.isAffineChart_sectionSubalgebra MF.toValuedFunctionFieldModel hkG hU hη κ' (σ U) hσ hft hnor, SectionsAndPoints.point_mem_spec MF.toValuedFunctionFieldModel hkG hU hxU,
      G.finite_toSet.image _, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨g, -, rfl⟩
      exact ⟨g, rfl⟩
    · intro R' hR'
      obtain ⟨y, hyU, rfl⟩ := SectionsAndPoints.exists_point_eq_of_mem_spec MF.toValuedFunctionFieldModel hkG hU hη hR'
      rw [SectionsAndPoints.idealOfIdealSheaf_point_eq_span MF.toValuedFunctionFieldModel hinj I ⟨U, hU⟩ y hyU]
      simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span]
      congr 1
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        rw [← hGspan] at ha
        induction ha using Submodule.span_induction with
        | mem g hg => exact Submodule.subset_span ⟨g, hg, rfl⟩
        | zero => dsimp only; rw [map_zero]; exact zero_mem _
        | add a b _ _ ha hb => dsimp only at ha hb ⊢; rw [map_add]; exact add_mem ha hb
        | smul c a _ ha =>
          dsimp only at ha ⊢
          rw [smul_eq_mul, map_mul]
          exact Submodule.smul_mem _ (⟨_, SectionsAndPoints.sectionMap_mem_point MF.toValuedFunctionFieldModel hyU c⟩ : MF.stalkSubalgebra y) ha
      · refine Submodule.span_mono (Set.image_mono ?_)
        rw [← hGspan]
        exact Submodule.subset_span
    · by_contra hall
      push Not at hall
      have hbot : I.ideal ⟨U, hU⟩ = ⊥ := by
        rw [← hGspan, Ideal.span_eq_bot]
        intro g hg
        exact SectionsAndPoints.sectionMap_injective MF.toValuedFunctionFieldModel U hη ((hall _ ⟨g, hg, rfl⟩).trans (map_zero _).symm)
      have hgs : genericPoint Z ∈ I.support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hη, hbot, Scheme.mem_zeroLocus_iff]
        intro f hf
        rw [SetLike.mem_coe, Submodule.mem_bot] at hf
        rw [hf, Scheme.basicOpen_zero]
        exact id
      exact genericPoint_model k vk O' κ' Ks Z pz MF.toValuedFunctionFieldModel hfn (hsupp _ hgs)
  · rintro R ⟨x, rfl⟩ f hf
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hη := SectionsAndPoints.genericPoint_mem hxU
    have hσ := SectionsAndPoints.sectionMap_appLE MF.toValuedFunctionFieldModel pz κ' hfn U hη
    obtain ⟨n, hn⟩ := hrad ⟨U, hU⟩
    have hϖR : algebraMap k Ks (κ' ϖ : k) ∈ MF.stalkSubalgebra x := (MF.stalkSubalgebra x).algebraMap_mem (κ' ϖ)
    have hpow : (algebraMap k Ks (κ' ϖ : k)) ^ n ∈ MF.toValuedFunctionFieldModel.idealOfIdealSheaf I (MF.stalkSubalgebra x) := by
      rw [SectionsAndPoints.idealOfIdealSheaf_point_eq_span MF.toValuedFunctionFieldModel hinj I ⟨U, hU⟩ x hxU, ← hσ ϖ, ← map_pow]
      exact Submodule.subset_span ⟨_, hn, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    refine ⟨by rw [Subalgebra.smul_def]; exact (MF.stalkSubalgebra x).mul_mem c.2 hϖR, n, ?_⟩
    have h3 := Submodule.smul_mem (Submodule.span (MF.stalkSubalgebra x) (MF.toValuedFunctionFieldModel.idealOfIdealSheaf I (MF.stalkSubalgebra x))) (c ^ n)
      (Submodule.subset_span hpow)
    rw [Subalgebra.smul_def, smul_eq_mul] at h3
    rw [Subalgebra.smul_def, smul_eq_mul, mul_pow]
    simp only [SubmonoidClass.coe_pow] at h3
    exact h3

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
