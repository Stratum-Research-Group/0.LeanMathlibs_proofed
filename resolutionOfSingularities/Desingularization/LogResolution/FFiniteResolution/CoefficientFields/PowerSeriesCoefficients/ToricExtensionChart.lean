import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricExtensionChartCondition
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricChartWithBoundary
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDataOfZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LaurentMonomialsPerronTransform
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ToricKrullDimension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.CenterLocalization

theorem ringKrullDim_centerSubalgebra_eq_of_trdeg_eq {k L₁ L₂ : Type u} [Field k] [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
    (v₁ : Valuation L₁ ℝ≥0) (v₂ : Valuation L₂ ℝ≥0) (f : L₁ →ₐ[k] L₂) (hvf : ∀ a, v₂ (f a) = v₁ a)
    (A : Subalgebra k L₁) (B : Subalgebra k L₂) (hAB : ∀ a ∈ A, f a ∈ B) (hA1 : ∀ a ∈ A, v₁ a ≤ 1)
    (hB1 : ∀ b ∈ B, v₂ b ≤ 1) (hAfg : A.FG) (hBfg : B.FG)
    (hfA : IsFractionRing A L₁) (hfB : IsFractionRing B L₂) (htr : Algebra.trdeg k L₁ = Algebra.trdeg k L₂)
    (hsurj : ∀ g ∈ B, ∃ g₀ ∈ A, v₂ (g - f g₀) < 1) :
    ringKrullDim (centerSubalgebra v₂ B) = ringKrullDim (centerSubalgebra v₁ A) := by
  have key : ∀ {L : Type u} [Field L] [Algebra k L] (v : Valuation L ℝ≥0) (C : Subalgebra k L)
      (hC : ∀ f ∈ C, v f ≤ 1), ringKrullDim (centerSubalgebra v C) = ((centerIdeal (w := v) C hC).height : WithBot ℕ∞) := by
    intro L _ _ v C hC
    let f : Localization.AtPrime (centerIdeal (w := v) C hC) →+* centerSubalgebra v C :=
      (liftLocalizationAtCenterIdeal (w := v) C hC).codRestrict (centerSubalgebra v C) (fun y => centerLocalizationLift_mem_centerSubalgebra y)
    have hbij : Function.Bijective f := by
      refine ⟨fun a b hab => centerLocalizationLift_injective (congrArg Subtype.val hab), fun y => ?_⟩
      obtain ⟨z, hz⟩ := exists_centerLocalizationLift_eq (hA := hC) y.2
      exact ⟨z, Subtype.ext hz⟩
    rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective f hbij),
      IsLocalization.AtPrime.ringKrullDim_eq_height (centerIdeal (w := v) C hC) (Localization.AtPrime (centerIdeal (w := v) C hC))]
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hBfg
  obtain ⟨s, -, hs⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  have hnA : Algebra.trdeg k (FractionRing A) = s := by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hs]
  have hnB : Algebra.trdeg k (FractionRing B) = s := by
    rw [← hnA, ((FractionRing.algEquiv B L₂).restrictScalars k).trdeg_eq,
      ((FractionRing.algEquiv A L₁).restrictScalars k).trdeg_eq, htr]
  obtain ⟨hA', dA, hhA, hdA, hsA⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dimensionFormula k A s hnA (centerIdeal (w := v₁) A hA1) inferInstance
  obtain ⟨hB', dB, hhB, hdB, hsB⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dimensionFormula k B s hnB (centerIdeal (w := v₂) B hB1) inferInstance
  let fA : A →ₐ[k] B := (f.comp A.val).codRestrict B (fun a => hAB a a.2)
  have hfA' : ∀ a : A, ((fA a : B) : L₂) = f a := fun _ => rfl
  let ι : (A ⧸ centerIdeal (w := v₁) A hA1) →ₐ[k] (B ⧸ centerIdeal (w := v₂) B hB1) :=
    Ideal.quotientMapₐ (centerIdeal (w := v₂) B hB1) fA (fun a ha => by
      show v₂ ((fA a : B) : L₂) < 1
      rw [hfA', hvf]; exact ha)
  have hinj : Function.Injective ι := by
    intro a b hab
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : Ideal.Quotient.mk (centerIdeal (w := v₂) B hB1) (fA a') = Ideal.Quotient.mk (centerIdeal (w := v₂) B hB1) (fA b') := hab
    have h2 := Ideal.Quotient.eq.1 h1
    refine Ideal.Quotient.eq.2 ?_
    have h3 : v₂ ((fA (a' - b') : B) : L₂) < 1 := by rw [map_sub]; exact h2
    rw [hfA', hvf] at h3; exact h3
  have hsur : Function.Surjective ι := by
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨g₀, hg₀, hw⟩ := hsurj g g.2
    refine ⟨Ideal.Quotient.mk _ ⟨g₀, hg₀⟩, ?_⟩
    show Ideal.Quotient.mk (centerIdeal (w := v₂) B hB1) (fA ⟨g₀, hg₀⟩) = _
    refine Ideal.Quotient.eq.2 ?_
    show v₂ (f g₀ - (g : L₂)) < 1
    rw [Valuation.map_sub_swap]; exact hw
  have hd : dA = dB := by
    have e := (AlgEquiv.ofBijective ι ⟨hinj, hsur⟩).trdeg_eq
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing] at hdA hdB
    have : (dA : Cardinal) = dB := by rw [← hdA, ← hdB, e]
    exact_mod_cast this
  rw [key v₂ B hB1, key v₁ A hA1, hhA, hhB]
  have : hA' = hB' := by omega
  rw [this]

theorem multiplicativelyIndependentValues_comp_equiv {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {n m : ℕ} (e : Fin n ≃ Fin m)
    {x : Fin m → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) : Desingularization.MultiplicativelyIndependentValues w (x ∘ e) := by
  refine ⟨fun i => hx.1 (e i), fun a ha => ?_⟩
  have h2 : ∏ j, w (x j) ^ (a ∘ e.symm) j = 1 := by
    rw [← ha]
    exact (Equiv.prod_comp e (fun j => w (x j) ^ (a ∘ e.symm) j)).symm.trans
      (Finset.prod_congr rfl fun i _ => by simp)
  have h3 := hx.2 _ h2
  funext i
  have := congrFun h3 (e i)
  simpa using this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ToricKrullDimension

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ToricKrullDimension Desingularization.LogResolution.LocalMonomialization

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 2000000 in
theorem existsToricExtensionChart : ExistsToricExtensionChart.{u} p := by
  intro Ω _ _ w κ l L C₁ xn htriv hlL hL halg hVI hlt hbd hr hd
  classical
  obtain ⟨hreg1, hEss1, hfr1, hle1, hmax1, hspan1, hdim1⟩ := C₁.regm
  haveI : IsLocalRing C₁.S := hreg1.toIsLocalRing
  set xL : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → Ω := fun j => xn (Fin.cast hr j) with hxLdef
  have hrange : Set.range xL = Set.range xn := by
    ext f; constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hr.symm k, by simp [xL]⟩
  have hVIL : Desingularization.MultiplicativelyIndependentValues w xL := multiplicativelyIndependentValues_comp_equiv (finCongr hr) hVI
  have hltL : ∀ j, w (xL j) < 1 := fun j => hlt _
  have hxnL : ∀ k, xn k ∈ L := fun k => by
    have h : xn k ∈ l ⊔ IntermediateField.adjoin κ (Set.range xn) :=
      (le_sup_right : IntermediateField.adjoin κ (Set.range xn) ≤ _)
        (IntermediateField.subset_adjoin κ _ ⟨k, rfl⟩)
    rwa [← hL] at h
  obtain ⟨s0, hs0⟩ := C₁.fg
  set G₀ : Finset Ω := s0.image (fun g : l => (g : Ω)) with hG₀
  have hBmap : C₁.B.map l.val = Algebra.adjoin κ (G₀ : Set Ω) := by
    rw [← hs0, AlgHom.map_adjoin, hG₀, Finset.coe_image]; rfl
  have hA0 : ∀ g : l, g ∈ C₁.B ↔ (g : Ω) ∈ Algebra.adjoin κ (G₀ : Set Ω) := by
    intro g; rw [← hBmap]; constructor
    · intro hg; exact ⟨g, hg, rfl⟩
    · rintro ⟨g', hg', he⟩
      have : g' = g := Subtype.ext he
      rwa [← this]
  have hA0l : ∀ f ∈ Algebra.adjoin κ (G₀ : Set Ω), f ∈ l := by
    intro f hf; rw [← hBmap] at hf; obtain ⟨g, -, rfl⟩ := hf; exact g.2
  have hBS : ∀ g ∈ C₁.B, g ∈ C₁.S := fun g hg =>
    (C₁.loc g).2 ⟨g, hg, 1, one_mem _, by simp, by simp⟩
  have hring1 : ∀ f : Ω, f ∈ C₁.ambientSubring ↔ f ∈ centerSubalgebra w (Algebra.adjoin κ (G₀ : Set Ω)) := by
    intro f; constructor
    · intro hf
      obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hf
      obtain ⟨g, hg, h, hh, h1, e⟩ := (C₁.loc s).1 hs
      refine ⟨g, (hA0 g).1 hg, h, (hA0 h).1 hh, h1, ?_⟩
      show ((s : l) : Ω) = (g : Ω) / h
      rw [e, IntermediateField.coe_div]
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      refine Subalgebra.mem_map.2 ⟨⟨g, hA0l g hg⟩ / ⟨h, hA0l h hh⟩,
        (C₁.loc _).2 ⟨_, (hA0 _).2 hg, _, (hA0 _).2 hh, h1, rfl⟩, ?_⟩
      show (((⟨g, hA0l g hg⟩ : l) / ⟨h, hA0l h hh⟩ : l) : Ω) = g / h
      rw [IntermediateField.coe_div]
  have hG1 : ∀ g ∈ (G₀ : Set Ω), w g ≤ 1 := by
    intro g hg
    rw [hG₀, Finset.coe_image] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have hB : g' ∈ C₁.B := by rw [← hs0]; exact Algebra.subset_adjoin hg'
    exact hle1 ⟨g', hBS g' hB⟩
  have hG0l : ∀ g ∈ (G₀ : Set Ω), g ∈ l := fun g hg => hA0l g (Algebra.subset_adjoin hg)
  set Bx : Subalgebra κ Ω := Algebra.adjoin κ ((G₀ : Set Ω) ∪ Set.range xL) with hBx
  set R2 := centerSubalgebra w Bx with hR2
  have h1B : ∀ f ∈ Bx, w f ≤ 1 := valuation_le_one_of_mem_adjoin w κ htriv _ (by
    rintro s (hs | ⟨j, rfl⟩)
    · exact hG1 s hs
    · exact (hltL j).le)
  have h1 : ∀ f ∈ R2, w f ≤ 1 := by
    rintro _ ⟨g, hg, h, hh, hw, rfl⟩; rw [map_div₀, hw, div_one]; exact h1B g hg
  have h2 : ∀ f ∈ R2, w f = 1 → f⁻¹ ∈ R2 := fun f hf hw => inv_mem_centerSubalgebra (w := w) hf hw
  have hsubG : Algebra.adjoin κ (G₀ : Set Ω) ≤ Bx := Algebra.adjoin_mono Set.subset_union_left
  have hc0 : ∀ f ∈ centerSubalgebra w (Algebra.adjoin κ (G₀ : Set Ω)), f ∈ R2 := by
    rintro _ ⟨g, hg, h, hh, hw, rfl⟩; exact ⟨g, hsubG hg, h, hsubG hh, hw, rfl⟩
  have hR0 : ∀ f ∈ C₁.ambientSubring, f ∈ R2 := fun f hf => hc0 f ((hring1 f).1 hf)
  have hx'R : ∀ j, xL j ∈ R2 := fun j => le_centerSubalgebra (w := w) _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  have hBl : Bx ≤ L.toSubalgebra := by
    rw [hBx, Algebra.adjoin_le_iff]
    rintro f (hf | ⟨j, rfl⟩)
    · exact hlL (hG0l f hf)
    · exact hxnL _
  have hR2l : ∀ f ∈ R2, f ∈ L := fun f hf => centerSubalgebra_le_toSubalgebra (w := w) hBl hf
  set Gz : Finset Ω := G₀ ∪ Finset.univ.image xL with hGz
  have hGzc : ((Gz : Set Ω)) = (G₀ : Set Ω) ∪ Set.range xL := by
    rw [hGz, Finset.coe_union, Finset.coe_image (f := xL), Finset.coe_univ, Set.image_univ]
  have hBfg : Bx.FG := ⟨Gz, by rw [hGzc]⟩
  set R' : Subalgebra κ L := R2.comap L.val with hR'
  let e2 : R' ≃ₐ[κ] R2 :=
    { toFun := fun x => ⟨((x : L) : Ω), x.2⟩
      invFun := fun f => ⟨⟨f, hR2l _ f.2⟩, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hEss2 : Algebra.EssFiniteType κ R2 := Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials.essFiniteType_centerSubalgebra hBfg
  have hEss : Algebra.EssFiniteType κ R' := (Algebra.EssFiniteType.iff_of_algEquiv e2).2 hEss2
  have hle' : ∀ f : R', Desingularization.restrict w L (f : L) ≤ 1 := fun f => h1 _ f.2
  have h2' : ∀ f ∈ R', Desingularization.restrict w L f = 1 → f⁻¹ ∈ R' := fun f hf hw => by
    show ((f⁻¹ : L) : Ω) ∈ R2
    rw [IntermediateField.coe_inv]; exact h2 _ hf hw
  haveI : IsLocalRing R' := Desingularization.LogResolution.LocalUniformizationCharts.LocalRingOfValuation.isLocalRing_of_valuation_le_one (w := Desingularization.restrict w L) R' (fun f hf => h1 _ hf) h2'
  have hmax' : ∀ f : R', f ∈ IsLocalRing.maximalIdeal R' ↔ Desingularization.restrict w L (f : L) < 1 :=
    Desingularization.LogResolution.LocalUniformizationCharts.LocalRingOfValuation.mem_maximalIdeal_iff_valuation_lt_one (w := Desingularization.restrict w L) R' (fun f hf => h1 _ hf) h2'
  haveI : Algebra.EssFiniteType κ R' := hEss
  haveI : IsNoetherianRing R' := Algebra.EssFiniteType.isNoetherianRing κ R'
  set B' : Subalgebra κ L := Bx.comap L.val with hB'
  have hB'fg : B'.FG := by
    refine ⟨Gz.subtype (· ∈ L), ?_⟩
    apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
    rw [AlgHom.map_adjoin]
    have h9 : (L.val '' ((Gz.subtype (· ∈ L) : Finset L) : Set L)) = (Gz : Set Ω) := by
      ext f; constructor
      · rintro ⟨g, hg, rfl⟩; exact (Finset.mem_subtype.1 hg)
      · intro hf
        refine ⟨⟨f, hBl (Algebra.subset_adjoin (by rw [← hGzc]; exact hf))⟩, Finset.mem_subtype.2 hf, rfl⟩
    rw [h9, hGzc]
    ext f; constructor
    · intro hf; exact ⟨⟨f, hBl hf⟩, hf, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact hg
  have hloc : ∀ f : L, f ∈ R' ↔ ∃ g ∈ B', ∃ h ∈ B', Desingularization.restrict w L h = 1 ∧ f = g / h := by
    intro f
    constructor
    · rintro ⟨g, hg, h, hh, h1, hf⟩
      refine ⟨⟨g, hBl hg⟩, hg, ⟨h, hBl hh⟩, hh, h1, Subtype.ext ?_⟩
      rw [IntermediateField.coe_div]; exact hf
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, h1, by show ((g / h : L) : Ω) = (g : Ω) / h; rw [IntermediateField.coe_div]⟩
  have hRB : centerSubalgebra (Desingularization.restrict w L) B' = R' := by
    ext f; exact (hloc f).symm
  have hfA : IsFractionRing C₁.B l := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨a, b, hbn, hab⟩ := IsFractionRing.div_surjective (A := C₁.S) f
    obtain ⟨g, hg, h, hh, hw, e1⟩ := (C₁.loc (a : l)).1 a.2
    obtain ⟨g', hg', h', hh', hw', e2⟩ := (C₁.loc (b : l)).1 b.2
    have hb0 : ((b : C₁.S) : l) ≠ 0 := by
      intro h0; exact nonZeroDivisors.ne_zero hbn (Subtype.ext h0)
    have hh0 : h ≠ 0 := by rintro rfl; simp at hw
    have hh0' : h' ≠ 0 := by rintro rfl; simp at hw'
    have hg0' : g' ≠ 0 := by rintro rfl; rw [zero_div] at e2; exact hb0 e2
    refine ⟨g * h', mul_mem hg hh', h * g', mul_mem hh hg', mul_ne_zero hh0 hg0', ?_⟩
    rw [← hab]
    show ((a : C₁.S) : l) / ((b : C₁.S) : l) = _
    rw [e1, e2]; field_simp
  have hfracl : ∀ f ∈ l, ∃ g ∈ Algebra.adjoin κ (G₀ : Set Ω), ∃ h ∈ Algebra.adjoin κ (G₀ : Set Ω),
      h ≠ 0 ∧ f = g / h := by
    intro f hf
    obtain ⟨a, b, hbn, hab⟩ := IsFractionRing.div_surjective (A := C₁.B) (⟨f, hf⟩ : l)
    have hb0 : ((b : C₁.B) : l) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hbn (Subtype.ext h0)
    refine ⟨((a : C₁.B) : l), (hA0 _).1 a.2, ((b : C₁.B) : l), (hA0 _).1 b.2,
      fun h0 => hb0 (Subtype.ext h0), ?_⟩
    have := congrArg (fun z : l => (z : Ω)) hab
    simp only [IntermediateField.coe_div] at this
    exact this.symm
  have hLcl : ∀ f ∈ L, f ∈ Subfield.closure (Bx : Set Ω) := by
    let F : IntermediateField κ Ω := (Subfield.closure (Bx : Set Ω)).toIntermediateField
      (fun c => Subfield.subset_closure (Bx.algebraMap_mem c))
    have hlF : l ≤ F := by
      intro f hf
      obtain ⟨g, hg, h, hh, -, rfl⟩ := hfracl f hf
      exact div_mem (Subfield.subset_closure (hsubG hg)) (Subfield.subset_closure (hsubG hh))
    have hxF : IntermediateField.adjoin κ (Set.range xn) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      refine Subfield.subset_closure (Algebra.subset_adjoin (Or.inr ?_))
      rw [hrange]; exact ⟨k, rfl⟩
    intro f hf
    rw [hL] at hf
    exact (sup_le hlF hxF) hf
  have hfracL : ∀ f ∈ L, ∃ g ∈ Bx, ∃ h ∈ Bx, h ≠ 0 ∧ f = g / h := by
    intro f hf
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 (hLcl f hf)
    have hcR : Subring.closure (Bx : Set Ω) = Bx.toSubring := Subring.closure_eq Bx.toSubring
    rw [hcR] at ha hb
    by_cases hb0 : b = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      rw [← hab, hb0]; simp
    · exact ⟨a, ha, b, hb, hb0, hab.symm⟩
  have hfB : IsFractionRing B' L := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, h0, e⟩ := hfracL f f.2
    refine ⟨⟨g, hBl hg⟩, hg, ⟨h, hBl hh⟩, hh, fun h' => h0 (congrArg Subtype.val h'), Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]; exact e
  have htr : Algebra.trdeg κ l = Algebra.trdeg κ L := by
    refine Desingularization.LogResolution.LocalMonomialization.trdeg_eq_of_isIntegral hlL fun a ha => ?_
    let E : IntermediateField l Ω := IntermediateField.adjoin l (Set.range xn)
    haveI : Algebra.IsAlgebraic l E := IntermediateField.isAlgebraic_adjoin (by
      rintro _ ⟨k, rfl⟩; exact (halg k).isIntegral)
    have hLE : L ≤ E.restrictScalars κ := by
      rw [hL]
      refine sup_le (fun f hf => ?_) ?_
      · exact E.algebraMap_mem ⟨f, hf⟩
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx; exact IntermediateField.subset_adjoin l _ hx
    have haE : a ∈ E := hLE ha
    have hi : IsIntegral l (⟨a, haE⟩ : E) := (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    exact hi.map E.val
  have hsurjA : ∀ g ∈ B', ∃ g₀ ∈ C₁.B, Desingularization.restrict w L (g - IntermediateField.inclusion hlL g₀) < 1 := by
    intro g hg
    obtain ⟨g₀, hg₀, c, hc, hgc⟩ := exists_add_sum_mul_of_mem_adjoin_union κ (G₀ : Set Ω) xL hg
    refine ⟨⟨g₀, hA0l g₀ hg₀⟩, (hA0 _).2 hg₀, ?_⟩
    show w (((g : L) : Ω) - g₀) < 1
    have hgc' : ((g : L) : Ω) = g₀ + ∑ j, xL j * c j := hgc
    rw [hgc', add_sub_cancel_left]
    exact valuation_sum_mul_lt_one w xL c hltL fun j => h1B _ (hc j)
  have hdimAB := ringKrullDim_centerSubalgebra_eq_of_trdeg_eq (Desingularization.restrict w l) (Desingularization.restrict w L) (IntermediateField.inclusion hlL) (fun _ => rfl)
    C₁.B B' (fun a ha => (hsubG ((hA0 a).1 ha) : _)) (fun a ha => hle1 ⟨a, hBS a ha⟩)
    (fun b hb => h1B _ hb) C₁.fg hB'fg hfA hfB htr hsurjA
  have hCS : centerSubalgebra (Desingularization.restrict w l) C₁.B = C₁.S := by
    ext f; exact (C₁.loc f).symm
  have hdim' : ringKrullDim R' = ((Desingularization.rationalRank (Desingularization.restrict w L) + C₁.c : ℕ) : WithBot ℕ∞) := by
    rw [← hRB, hdimAB, hCS, hdim1, hr]
  have hfr : IsFractionRing R' L := Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials.isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, h0, e⟩ := hfracL f f.2
    refine ⟨⟨g, hBl hg⟩, le_centerSubalgebra (w := w) _ hg, ⟨h, hBl hh⟩, le_centerSubalgebra (w := w) _ hh,
      fun h' => h0 (congrArg Subtype.val h'), Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]; exact e
  let toR' : ∀ f : Ω, f ∈ R2 → R' := fun f hf => ⟨⟨f, hR2l f hf⟩, hf⟩
  let xR : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → R' := fun j => toR' (xL j) (hx'R j)
  have hyc : ∀ k, (((C₁.y k : C₁.S) : l) : Ω) ∈ centerSubalgebra w (Algebra.adjoin κ (G₀ : Set Ω)) := fun k =>
    (hring1 _).1 (Subalgebra.mem_map.2 ⟨_, (C₁.y k).2, rfl⟩)
  let yS : Fin C₁.c → R' := fun k => toR' _ (hc0 _ (hyc k))
  set X : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω := C₁.boundary p w with hXdef
  have hm0 : ∀ g ∈ centerSubalgebra w (Algebra.adjoin κ (G₀ : Set Ω)), w g < 1 → ∃ a : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω,
      ∃ b : Fin C₁.c → Ω,
      (∀ i, a i ∈ centerSubalgebra w (Algebra.adjoin κ (G₀ : Set Ω))) ∧
      (∀ k, b k ∈ centerSubalgebra w (Algebra.adjoin κ (G₀ : Set Ω))) ∧
      g = ∑ i, X i * a i + ∑ k, (((C₁.y k : C₁.S) : l) : Ω) * b k := by
    intro g hg hgw
    obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 ((hring1 g).2 hg)
    have hm : (⟨s, hs⟩ : C₁.S) ∈ IsLocalRing.maximalIdeal C₁.S := (hmax1 _).2 hgw
    rw [← hspan1] at hm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
    refine ⟨fun i => ((c (Fin.castAdd C₁.c i) : C₁.S) : l), fun k => ((c (Fin.natAdd _ k) : C₁.S) : l),
      fun i => (hring1 _).1 (Subalgebra.mem_map.2 ⟨_, (c _).2, rfl⟩),
      fun k => (hring1 _).1 (Subalgebra.mem_map.2 ⟨_, (c _).2, rfl⟩), ?_⟩
    have hc' := congrArg (fun z : C₁.S => ((z : l) : Ω)) hc
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, smul_eq_mul] at hc'
    push_cast at hc'
    have hs' : l.val s = (((⟨s, hs⟩ : C₁.S) : l) : Ω) := rfl
    rw [hs', ← hc']
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  choose u A hu using hbd
  have hXlt : ∀ i, w (X i) < 1 := fun i => Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.valuation_boundary_lt_one C₁ i
  have hpos : ∀ i, ∃ j, 0 < A i j := by
    intro i
    by_contra hc
    push Not at hc
    have h0 : ∏ k, xn k ^ A i k = 1 := Finset.prod_eq_one fun k _ => by rw [Nat.le_zero.1 (hc k), pow_zero]
    have := hXlt i
    rw [(hu i).2.2, h0, mul_one, (hu i).2.1] at this
    exact lt_irrefl _ this
  choose jX hjX using hpos
  let qX : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω := fun i =>
    u i * (xn (jX i) ^ (A i (jX i) - 1) * ∏ k ∈ Finset.univ.erase (jX i), xn k ^ A i k)
  have hxnR : ∀ k, xn k ∈ R2 := fun k => by
    have : xn k = xL (Fin.cast hr.symm k) := by simp [xL]
    rw [this]; exact hx'R _
  have hqX : ∀ i, qX i ∈ R2 := fun i => mul_mem (hR0 _ (hu i).1)
    (mul_mem (pow_mem (hxnR _) _) (prod_mem fun k _ => pow_mem (hxnR k) _))
  have hXq : ∀ i, X i = xL (Fin.cast hr.symm (jX i)) * qX i := fun i => by
    rw [(hu i).2.2, prod_pow_eq_mul_prod_pow_of_pos xn (A i) (jX i) (hjX i)]
    simp only [xL, qX, Fin.cast_cast, Fin.cast_eq_self]
    ring
  have hspan' : Ideal.span (Set.range (Fin.append xR yS)) = IsLocalRing.maximalIdeal R' := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      refine (hmax' _).2 ?_
      refine Fin.addCases (fun i => ?_) (fun k => ?_) j
      · rw [Fin.append_left]; exact hltL i
      · rw [Fin.append_right]
        show w (((C₁.y k : C₁.S) : l) : Ω) < 1
        exact (hmax1 (C₁.y k)).1 (by
          rw [← hspan1]; exact Ideal.subset_span ⟨Fin.natAdd _ k, Fin.append_right _ _ _⟩)
    · intro f hf
      have hfw : w ((f : L) : Ω) < 1 := (hmax' f).1 hf
      obtain ⟨a, b, ha, hb, hab⟩ := exists_eq_sum_mul_coords_of_valuation_lt_one w κ (G₀ : Set Ω) xL hltL h1B X
        (fun k => (((C₁.y k : C₁.S) : l) : Ω)) hyc hm0 (fun i => Fin.cast hr.symm (jX i)) qX hqX hXq f.2 hfw
      refine (Submodule.mem_span_range_iff_exists_fun _).2
        ⟨Fin.append (fun j => toR' (a j) (ha j)) (fun k => toR' (b k) (hb k)), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, smul_eq_mul]
      push_cast
      refine Eq.trans ?_ (hab.symm : _ = ((f : L) : Ω))
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hreg' : IsRegularLocalRing R' := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R' ?_
    rw [← hspan', hdim']
    have h3 : (Ideal.span (Set.range (Fin.append xR yS))).spanFinrank ≤ Desingularization.rationalRank (Desingularization.restrict w L) + C₁.c := by
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast h3
  let φ : C₁.S →+* R' :=
    { toFun := fun f => toR' ((f : l) : Ω) (hR0 _ (Subalgebra.mem_map.2 ⟨_, f.2, rfl⟩))
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  haveI : IsLocalHom φ := ⟨fun a ha => by
    have hw : w (((a : C₁.S) : l) : Ω) = 1 :=
      (Desingularization.LogResolution.LocalUniformizationCharts.LocalRingOfValuation.isUnit_iff_valuation_eq_one (w := Desingularization.restrict w L) R' (fun f hf => h1 _ hf) h2' (φ a)).1 ha
    by_contra hn
    have h5 : a ∈ IsLocalRing.maximalIdeal C₁.S := hn
    have h6 := (hmax1 a).1 h5
    change w (((a : C₁.S) : l) : Ω) < 1 at h6
    rw [hw] at h6; exact lt_irrefl _ h6⟩
  have hs : ∀ f : R', ∃ g : C₁.S, f - φ g ∈ IsLocalRing.maximalIdeal R' := by
    intro f
    obtain ⟨g, hg, hgw⟩ := exists_mem_centerSubalgebra_valuation_sub_lt_one w κ (G₀ : Set Ω) xL hltL h1B f.2
    obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 ((hring1 g).2 hg)
    exact ⟨⟨s, hs⟩, (hmax' _).2 hgw⟩
  let ι₁ : C₁.S →+* Ω := (l.val : l →ₐ[κ] Ω).toRingHom.comp (C₁.S.val : C₁.S →ₐ[κ] l).toRingHom
  have hcoe1 : ∀ (a : (Fin C₁.s → Fin p) → C₁.S),
      ((∑ I, (∏ k, C₁.W k ^ (I k : ℕ)) * a I ^ p : C₁.S) : l) =
        ∑ I, (∏ k, ((C₁.W k : C₁.S) : l) ^ (I k : ℕ)) * ((a I : C₁.S) : l) ^ p := by
    intro a; push_cast; rfl
  have hW1 : ThickLocalUniformization.IsPBasis p (IsLocalRing.residue C₁.S ∘ C₁.W) :=
    isPBasis_residue_of_valuation_indep_span w ι₁ (fun f => ⟨hle1 f, hmax1 f⟩) C₁.W
      (fun a ha => by
        show w (((∑ I, (∏ k, C₁.W k ^ (I k : ℕ)) * a I ^ p : C₁.S) : l) : Ω) = 1
        rw [hcoe1]; exact C₁.resInd a ha)
      (fun f => by
        obtain ⟨a, ha⟩ := C₁.resSpan f
        refine ⟨a, ?_⟩
        show w (((f - ∑ I, (∏ k, C₁.W k ^ (I k : ℕ)) * a I ^ p : C₁.S) : l) : Ω) < 1
        rw [Subalgebra.coe_sub, hcoe1]; exact ha)
  have hWr := isPBasis_residue_map_of_isLocalHom p φ hs C₁.W hW1
  obtain ⟨-, -, W₁, hW₁⟩ := C₁.chart
  let Wc : Fin (Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → R' := fun k => φ (W₁ (Fin.cast hd k))
  have hWI : Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) (fun k => ((Wc k : R') : L)) := by
    refine (algebraicIndependentResidues_restrict_iff _).2 ?_
    have h7 := (algebraicIndependentResidues_restrict_iff _).1 hW₁
    intro P hP
    have hP' : MvPolynomial.rename (Fin.cast hd) P ≠ 0 := fun h0 =>
      hP ((MvPolynomial.rename_injective _ (Fin.cast_injective hd)) (by rw [h0, map_zero]))
    have h8 := h7 _ hP'
    rw [MvPolynomial.aeval_rename] at h8
    exact h8
  have regm : Desingularization.IsRegularLocalModel (Desingularization.restrict w L) R' (Fin.append xR yS) :=
    ⟨hreg', hEss, hfr, hle', hmax', hspan', hdim'⟩
  have hchart : Desingularization.IsValuationChart (Desingularization.restrict w L) R' xR := ⟨⟨C₁.c, yS, regm⟩, (multiplicativelyIndependentValues_restrict_iff _).2 hVIL, Wc, hWI⟩
  let vR : R' → ℝ≥0 := fun f => Desingularization.restrict w L (f : L)
  have hcoe : ∀ (a : (Fin C₁.s → Fin p) → R'),
      ((∑ I, (∏ k, (φ ∘ C₁.W) k ^ (I k : ℕ)) * a I ^ p : R') : L) =
        ∑ I, (∏ k, (((φ ∘ C₁.W) k : R') : L) ^ (I k : ℕ)) * ((a I : R') : L) ^ p := by
    intro a; push_cast; rfl
  let C : CoordinateChart p w κ L :=
    { B := B', S := R', x := xR, c := C₁.c, y := yS, s := C₁.s, W := φ ∘ C₁.W
      fg := hB'fg
      loc := hloc
      chart := hchart
      regm := regm
      resInd := fun a ha => by
        rw [← hcoe]; exact ResidueCoordPBasis.apply_sum_prod_mul_pow_eq_one_of_isPBasis p vR hle' hmax' (φ ∘ C₁.W) hWr a ha
      resSpan := fun f => by
        obtain ⟨a, ha⟩ := ResidueCoordPBasis.exists_apply_sub_sum_prod_mul_pow_lt_one p vR hmax' (φ ∘ C₁.W) hWr f
        exact ⟨a, by rw [← hcoe]; exact ha⟩ }
  have hCring : ∀ f : Ω, f ∈ C.ambientSubring ↔ f ∈ R2 := fun f => by
    show f ∈ R'.map L.val ↔ _
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hf; exact ⟨⟨f, hR2l _ hf⟩, hf, rfl⟩
  have hBsub : ∀ z ∈ Bx, z ∈ Subring.closure ((C₁.ambientSubring : Set Ω) ∪ Set.range xn) := fun z hz => by
    have hz' : z ∈ Bx.toSubring := hz
    rw [hBx, Algebra.adjoin_eq_ring_closure] at hz'
    refine Subring.closure_mono ?_ hz'
    rintro _ (⟨c, rfl⟩ | hz | hz)
    · exact Or.inl (show algebraMap κ Ω c ∈ C₁.S.map l.val from Subalgebra.algebraMap_mem _ c)
    · exact Or.inl ((hring1 _).2 (le_centerSubalgebra (w := w) _ (Algebra.subset_adjoin hz)))
    · rw [hrange] at hz; exact Or.inr hz
  refine ⟨C, fun f hf => (hCring f).2 (hR0 f hf), fun k => rfl, fun e he hw => ?_, fun f hf => ?_⟩
  · exact (hCring _).2 (h2 e ((hCring e).1 he) hw)
  · obtain ⟨g, hg, h, hh, hw, rfl⟩ := (hCring f).1 hf
    exact ⟨g, hBsub g hg, h, hBsub h hh, hw, rfl⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
