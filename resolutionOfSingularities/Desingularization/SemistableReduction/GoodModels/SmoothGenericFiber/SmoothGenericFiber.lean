import Desingularization.LogSmoothReduction.SmoothPullback.SmoothOfFormallySmoothStalk
import Desingularization.SemistableReduction.GoodModels.SmoothGenericFiber.NonunitsIdeal
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula

open AlgebraicGeometry CategoryTheory Limits
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem formallySmooth_stalkMap_of_asIdeal_eq_bot (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (hF : IsFunctionField g K)
    (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X)
    (hH : ∀ R ∈ X, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R)
    (O : Type u) [CommRing O] [IsDomain O] (κ : O ≃+* L.valuation.integer)
    (X₀ : Scheme.{u}) [IsIntegral X₀] (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : ValuedFunctionFieldModel X₀ L.valuation L.FormField)
    (hsp : M.stalkSpace = s.𝒳) (hfn : ∀ y : O, M.baseFunction f y = algebraMap L.E L.FormField (κ y : L.E))
    (x : X₀) (hx : (f x).asIdeal = ⊥) : (f.stalkMap x).hom.FormallySmooth := by
  let P := (Spec (CommRingCat.of O)).presheaf.stalk (f x)
  let _ : Algebra O P := StructureSheaf.stalkAlgebra O (f x)
  have _ : (f x).asIdeal.IsPrime := PrimeSpectrum.isPrime (f x)
  have hloc : IsLocalization.AtPrime P (f x).asIdeal := StructureSheaf.IsLocalization.to_stalk O (f x)
  have hfr : IsFractionRing O P := by
    have : (f x).asIdeal.primeCompl = nonZeroDivisors O := by
      ext y; rw [Ideal.mem_primeCompl_iff, hx, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
    show IsLocalization (nonZeroDivisors O) P
    rw [← this]; exact hloc
  have halg : ∀ y : O, algebraMap O P y =
      (Spec (CommRingCat.of O)).presheaf.germ ⊤ (f x) trivial ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom y) :=
    fun y => rfl
  let β : X₀.presheaf.stalk x →+* L.FormField := M.φ.comp (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom
  have hβ : Function.Injective β :=
    M.bij.1.comp (IsFractionRing.injective (X₀.presheaf.stalk x) X₀.functionField)
  have hkey : ∀ y : O, β ((f.stalkMap x).hom (algebraMap O P y)) = algebraMap L.E L.FormField (κ y : L.E) := by
    intro y
    rw [← hfn y, halg]
    have h1 := Scheme.Hom.germ_stalkMap_apply f ⊤ x (by trivial) ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom y)
    erw [h1]
    simp only [β, RingHom.comp_apply, Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField, ValuedFunctionFieldModel.baseFunction]
    congr 1
    erw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
    rfl
  set S := M.stalkSubalgebra x
  have hS : S ∈ s.𝒳 := hsp ▸ ⟨x, rfl⟩
  have hβS : ∀ a, β a ∈ S := fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  have hSβ : ∀ z ∈ S, ∃ a, β a = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨a, rfl⟩ := hz; exact ⟨a, rfl⟩
    | algebraMap c => obtain ⟨a, ha⟩ := M.kin x c; exact ⟨a, ha⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, rfl⟩ := hz; obtain ⟨b, rfl⟩ := hw; exact ⟨a + b, map_add β a b⟩
    | mul z w _ _ hz hw =>
      obtain ⟨a, rfl⟩ := hz; obtain ⟨b, rfl⟩ := hw; exact ⟨a * b, map_mul β a b⟩
  let βS : X₀.presheaf.stalk x ≃+* S := RingEquiv.ofBijective (β.codRestrict S hβS)
    ⟨fun a b h => hβ (congrArg (fun z : S => (z : L.FormField)) h),
      fun z => let ⟨a, ha⟩ := hSβ z z.2; ⟨a, Subtype.ext ha⟩⟩
  have _ : IsFractionRing L.valuation.integer L.E := DiscreteValuationIntegers.isFractionRing_integer L.valuation
  let α : P ≃+* L.E := IsFractionRing.ringEquivOfRingEquiv κ
  have hα : ∀ y : O, α (algebraMap O P y) = (κ y : L.E) := fun y =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap κ y
  have hcomm : ∀ a : P, β ((f.stalkMap x).hom a) = algebraMap L.E L.FormField (α a) := by
    have : β.comp (f.stalkMap x).hom = (algebraMap L.E L.FormField).comp α.toRingHom :=
      IsLocalization.ringHom_ext (nonZeroDivisors O) (RingHom.ext fun y => by
        show β ((f.stalkMap x).hom (algebraMap O P y)) = algebraMap L.E L.FormField (α (algebraMap O P y))
        rw [hkey, hα])
    exact fun a => RingHom.congr_fun this a
  have hE : ∀ e : L.E, algebraMap L.E L.FormField e ∈ S := fun e => by
    have := hcomm (α.symm e)
    rw [α.apply_symm_apply] at this
    rw [← this]; exact hβS _
  have hfs := formallySmooth_subfieldToSubalgebra kk g K hF L X s hH S hS hE
  have heq : (f.stalkMap x).hom = βS.symm.toRingHom.comp ((subfieldToSubalgebra L S hE).comp α.toRingHom) := by
    ext a
    apply βS.injective
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact Subtype.ext (hcomm a)
  rw [heq]
  exact RingHom.FormallySmooth.respectsIso.1 _ _ (RingHom.FormallySmooth.respectsIso.2 _ _ hfs)

theorem isLocalizationAway_fractionRing (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
    (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ (FractionRing O) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    show IsUnit (algebraMap O (FractionRing O) (ϖ ^ n))
    rw [map_pow]
    exact IsUnit.pow n (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).mpr hϖ.ne_zero))
  surj z := by
    obtain ⟨⟨a, b, hb⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) z
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨⟨a * ↑u⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    simp only at h ⊢
    rw [hu] at h
    have hu1 : algebraMap O (FractionRing O) (u : O) * algebraMap O (FractionRing O) (↑u⁻¹ : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [map_mul, ← h, map_mul]
    linear_combination (-(z * algebraMap O (FractionRing O) (ϖ ^ n))) * hu1
  exists_of_eq h := ⟨1, by simpa using IsFractionRing.injective O (FractionRing O) h⟩

theorem smooth_genericFiber : SmoothGenericFiberOfFormModel.{u} := by
  intro kk _ _ _ g _ K _ _ L X s hF _ hH O _ _ _ κ X₀ _ f M hsp hfn _ _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have _ := isLocalizationAway_fractionRing O hϖ
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :=
    IsOpenImmersion.of_isLocalization ϖ
  apply Desingularization.SemistableModelConstruction.ToricModels.smooth_snd_of_stalk
  rintro x ⟨z, hz⟩
  apply formallySmooth_stalkMap_of_asIdeal_eq_bot kk g K hF L X s hH O κ X₀ f M hsp hfn x
  rw [← hz]
  have hz0 : z.asIdeal = ⊥ := by
    have := z.isPrime
    exact (Ideal.eq_bot_or_top z.asIdeal).resolve_right this.ne_top
  show Ideal.comap (algebraMap O (FractionRing O)) z.asIdeal = ⊥
  rw [hz0]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O (FractionRing O))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
