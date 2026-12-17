import Desingularization.SemistableReduction.GoodModels.GoodModelOfScheme
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FormMonotone
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.CompatibleModels

open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

def ExistsFormOfFiniteExtension : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (K : Type u) [Field K]
    [Algebra g.Eb K] (L : FunctionFieldForm g K) (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (κ : O ≃+* L.valuation.integer) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
    (ϖ' : O'), Module.Finite O O' → Irreducible ϖ' → IsFunctionField g K →
    ∃ (L' : FunctionFieldForm g K) (κ' : O' ≃+* L'.valuation.integer), L ≤ L' ∧
      (∀ a : O, ((κ' (algebraMap O O' a) : L'.E) : g.Eb) = ((κ a : L.E) : g.Eb)) ∧ (κ' ϖ' : L'.E) = L'.subfieldUniformizer ∧
      CharZero (IsLocalRing.ResidueField O')

def ExistsBaseChangeModel : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (K : Type u) [Field K]
    [Algebra g.Eb K] (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X), IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (κ : O ≃+* L.valuation.integer)
    (X₀ : Scheme.{u}) [IsIntegral X₀] (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : ValuedFunctionFieldModel X₀ L.valuation L.FormField),
    M.stalkSpace = s.𝒳 → (∀ y : O, M.baseFunction f y = algebraMap L.E L.FormField (κ y : L.E)) → Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
  ∀ (L' : FunctionFieldForm g K) (s' : FormModel L' X) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra O O'] (κ' : O' ≃+* L'.valuation.integer), L ≤ L' →
    (∀ a : O, ((κ' (algebraMap O O' a) : L'.E) : g.Eb) = ((κ a : L.E) : g.Eb)) → Module.Finite O O' →
    ∃ (_ : IsIntegral (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))))
      (M' : ValuedFunctionFieldModel (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) L'.valuation L'.FormField),
      M'.stalkSpace = s'.𝒳 ∧
      (∀ y : O', M'.baseFunction (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) y =
        algebraMap L'.E L'.FormField (κ' y : L'.E)) ∧
      IsSeparated (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
      LocallyOfFiniteType (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
      QuasiCompact (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
      Flat (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

def FlatOfUniformizerNeZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (O' : Type u) [CommRing O'] [IsDomain O']
    [Algebra O O'] (ϖ : O), Irreducible ϖ → algebraMap O O' ϖ ≠ 0 → Module.Flat O O'

def IsBlowupFlatBaseChange : Prop :=
  ∀ (O : Type u) [CommRing O] (O' : Type u) [CommRing O'] [Algebra O O'], Module.Flat O O' →
    ∀ (X W : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X) (J : X.IdealSheafData),
      Desingularization.IsBlowup π J →
      Desingularization.IsBlowup (Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap f π O')
        (J.comap (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))))

def CoherentIdealOfIdealSheaf : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (κ' : O' ≃+* vk.integer) (Ks : Type u) [Field Ks] [Algebra k Ks] (Z : Scheme.{u}) [IsIntegral Z]
    (pz : Z ⟶ Spec (CommRingCat.of O')) (MZ : ValuedFunctionFieldModel Z vk Ks) (I : Z.IdealSheafData) (ϖ : O'),
    IsSeparated pz → LocallyOfFiniteType pz → QuasiCompact pz → (∀ y : O', MZ.baseFunction pz y = algebraMap k Ks (κ' y : k)) →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety MZ.stalkSpace → Irreducible ϖ → (∀ x ∈ I.support, pz x = IsLocalRing.closedPoint O') →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf MZ.stalkSpace (MZ.idealOfIdealSheaf I) ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn MZ.stalkSpace (MZ.idealOfIdealSheaf I) (fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap k Ks (κ' ϖ : k)})

def NormalizedBlowupModelOfFinite : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (κ' : O' ≃+* vk.integer) (Ks : Type u) [Field Ks] [Algebra k Ks] (Z : Scheme.{u}) [IsIntegral Z]
    (pz : Z ⟶ Spec (CommRingCat.of O')) (MZ : ValuedFunctionFieldModel Z vk Ks) (I : Z.IdealSheafData)
    (W' : Scheme.{u}) (b : W' ⟶ Z) (pw : W' ⟶ Spec (CommRingCat.of O')) (V' : Scheme.{u}) (ν : V' ⟶ W'),
    IsSeparated pz → LocallyOfFiniteType pz → QuasiCompact pz → Flat pz →
    (∀ y : O', MZ.baseFunction pz y = algebraMap k Ks (κ' y : k)) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety MZ.stalkSpace →
    (∀ x ∈ I.support, pz x = IsLocalRing.closedPoint O') → Desingularization.IsBlowup b I → b ≫ pz = pw →
    IsFinite ν → Flat (ν ≫ pw) → (∀ v : V', IsDomain (V'.presheaf.stalk v) ∧ IsIntegrallyClosed (V'.presheaf.stalk v)) →
    (∃ U : W'.Opens, (∀ x, x ∈ U ↔ pw x ≠ IsLocalRing.closedPoint O') ∧ IsIso (ν ∣_ U)) →
    ∃ (_ : IsIntegral V') (M' : ValuedFunctionFieldModel V' vk Ks),
      M'.stalkSpace = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup MZ.stalkSpace (MZ.idealOfIdealSheaf I) ∧ ∀ y : O', M'.baseFunction (ν ≫ pw) y = algebraMap k Ks (κ' y : k)

def UniformizerIdealRadicalOfReduced : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (κ' : O' ≃+* vk.integer) (Ks : Type u) [Field Ks] [Algebra k Ks] (V : Scheme.{u}) [IsIntegral V]
    (pv : V ⟶ Spec (CommRingCat.of O')) (M : ValuedFunctionFieldModel V vk Ks) (ϖ : O'),
    (∀ y : O', M.baseFunction pv y = algebraMap k Ks (κ' y : k)) → Irreducible ϖ →
    IsReduced (Limits.pullback pv (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O')))) →
    ∀ S ∈ M.stalkSpace, ∀ (y : Ks) (n : ℕ), y ∈ S → y ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap k Ks (κ' ϖ : k)} → 0 < n →
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap k Ks (κ' ϖ : k)}

def ExistsToricChartOfLocallyToric : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (κ' : O' ≃+* vk.integer) (Ks : Type u) [Field Ks] [Algebra k Ks] (V : Scheme.{u}) [IsIntegral V]
    (pv : V ⟶ Spec (CommRingCat.of O')) (M : ValuedFunctionFieldModel V vk Ks),
    (∀ y : O', M.baseFunction pv y = algebraMap k Ks (κ' y : k)) →
    (∀ v : V, IsIntegrallyClosed (V.presheaf.stalk v)) → Desingularization.SemistableModelConstruction.ToricModels.IsLocallyToric O' pv →
    ∀ v : V, ∃ (A : Subalgebra vk.integer Ks) (n k' s : ℕ) (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ)
      (hq : ∀ i, nr i q₀ = 1) (ϖ : O') (φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A),
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ M.stalkSubalgebra v ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ (∀ a, (∀ i, nr i a = 0) → a = 0) ∧ Irreducible ϖ ∧
        φ.Etale ∧ ∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k)

def LogCoordinatesOfToricChart : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (κ' : O' ≃+* vk.integer), CharZero (IsLocalRing.ResidueField O') → ∀ (Ks : Type u) [Field Ks] [Algebra k Ks]
    (A : Subalgebra vk.integer Ks) (n k' s : ℕ) (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1)
    (ϖ : O') (φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → (∀ a, (∀ i, nr i a = 0) → a = 0) → Irreducible ϖ → φ.Etale →
    (∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k)) →
    ∀ (ϖ₁ : O'), Irreducible ϖ₁ → ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, algebraMap k Ks (κ' ϖ₁ : k) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S →
      ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap k Ks (κ' ϖ₁ : k)}), 0 < C.m

theorem eq_closedPoint_of_map_eq_closedPoint {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] {ϖ : O} (hϖ : Irreducible ϖ)
    (h0 : algebraMap O O' ϖ ≠ 0) (y : Spec (CommRingCat.of O'))
    (hy : Spec.map (CommRingCat.ofHom (algebraMap O O')) y = IsLocalRing.closedPoint O) :
    y = IsLocalRing.closedPoint O' := by
  have hc : Ideal.comap (algebraMap O O') (y : PrimeSpectrum O').asIdeal = IsLocalRing.maximalIdeal O :=
    congrArg PrimeSpectrum.asIdeal hy
  have hne : (y : PrimeSpectrum O').asIdeal ≠ ⊥ := by
    intro hb
    rw [hb] at hc
    have hm : ϖ ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
    rw [← hc, Ideal.mem_comap, Ideal.mem_bot] at hm
    exact h0 hm
  have hmax : (y : PrimeSpectrum O').asIdeal.IsMaximal := (y : PrimeSpectrum O').isPrime.isMaximal hne
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)

theorem map_snd_eq_closedPoint_of_mem_support_comap_fst {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] {ϖ : O} (hϖ : Irreducible ϖ)
    (h0 : algebraMap O O' ϖ ≠ 0) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (J : X.IdealSheafData)
    (hJ : ∀ x ∈ J.support, f x = IsLocalRing.closedPoint O) :
    ∀ x ∈ (J.comap (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))).support,
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) x = IsLocalRing.closedPoint O' := by
  intro x hx
  rw [Scheme.IdealSheafData.support_comap] at hx
  have h1 := hJ _ hx
  apply eq_closedPoint_of_map_eq_closedPoint hϖ h0
  rw [← Scheme.Hom.comp_apply, ← Limits.pullback.condition, Scheme.Hom.comp_apply]
  exact h1

theorem definedOver_mono {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L L' : FunctionFieldForm g K}
    (h : L ≤ L') {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : IsCoveredByFormCharts L X) : IsCoveredByFormCharts L' X := by
  obtain ⟨s, hs, hA, hX⟩ := hX
  exact ⟨s, hs, fun A hAs => ⟨(hA A hAs).1, (FormsOverSubfield.hasFormMonotoneOverSubfield kk g g.E₀ K L L' h).1 A (hA A hAs).2⟩, hX⟩

theorem kummerSpace_of_flat_blowup (h1 : ExistsFormOfFiniteExtension.{u}) (h2 : ExistsBaseChangeModel.{u}) (h3 : FlatOfUniformizerNeZero.{u}) (h4 : IsBlowupFlatBaseChange.{u})
    (h5 : CoherentIdealOfIdealSheaf.{u}) (h6 : NormalizedBlowupModelOfFinite.{u}) (h7 : UniformizerIdealRadicalOfReduced.{u}) (h8 : ExistsToricChartOfLocallyToric.{u}) (h9 : LogCoordinatesOfToricChart.{u}) :
    ExistsLogCoordinateBlowupAfterKummerBaseChange.{u} := by
  intro kk _ _ _ g _ rft K _ _ L X s hF hV hH O _ _ _ κ X₀ _ f M hsp hfn hin B J W π hB hπ m O' _ _ _ _ ϖ ϖ' V' ν hK
  obtain ⟨-, hϖ, hϖ', he, hfin, hνf, hfl, hnor, hU, htor, hred⟩ := hK
  obtain ⟨L', κ', hLL, hκ, hpi, h0'⟩ := h1 kk g K L O κ O' ϖ' hfin hϖ' hF
  obtain ⟨s'⟩ := existsModelOfCoveredByFormCharts kk g K L' X hV (definedOver_mono hLL s.cov)
  obtain ⟨hZ, MZ, hMZ, hfnZ, hsZ, hlZ, hqZ, hflZ⟩ := h2 kk g K L X s hF hV O κ X₀ f M hsp hfn hin L' s' O' κ' hLL hκ hfin
  have hflat : Module.Flat O O' := h3 O O' ϖ hϖ (by rw [he]; exact pow_ne_zero _ hϖ'.ne_zero)
  have hbl := h4 O O' hflat X₀ W f π J hπ.2.1
  set I := J.comap (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) with hIdef
  have hsupp : ∀ x ∈ I.support, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) x =
      IsLocalRing.closedPoint O' := by
    refine map_snd_eq_closedPoint_of_mem_support_comap_fst hϖ (by rw [he]; exact pow_ne_zero _ hϖ'.ne_zero) f J fun x hx => ?_
    have := hπ.1 hx
    rw [hB] at this
    exact this
  have hvar : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety MZ.stalkSpace := hMZ ▸ s'.var
  obtain ⟨hI, hC⟩ := h5 L'.E L'.valuation O' κ' L'.FormField _ _ MZ I ϖ' hsZ hlZ hqZ hfnZ hvar hϖ' hsupp
  obtain ⟨hV', M', hM', hfn'⟩ := h6 L'.E L'.valuation O' κ' L'.FormField _ _ MZ I _ (Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap f π O') _ V' ν hsZ hlZ hqZ hflZ hfnZ hvar
    hsupp hbl (Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap_comp_snd f π O') hνf hfl hnor hU
  have hpiI : L'.uniformizerIdeal = fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap L'.E L'.FormField (κ' ϖ' : L'.E)} := by
    funext S; simp only [FunctionFieldFormOver.uniformizerIdeal, FunctionFieldFormOver.uniformizerForm, hpi]
  refine ⟨L', s', MZ.idealOfIdealSheaf I, hMZ ▸ hI, ?_, ?_, ?_⟩
  · rw [hpiI]; exact hMZ ▸ hC
  · intro S' hS' y n hy hyn hn
    rw [← hMZ, ← hM'] at hS'
    have := h7 L'.E L'.valuation O' κ' L'.FormField V' _ M' ϖ' hfn' hϖ' hred S' hS' y n hy
    simp only [FunctionFieldFormOver.uniformizerForm, ← hpi] at hyn ⊢
    exact this hyn hn
  · intro S' hS' hnon
    rw [← hMZ, ← hM'] at hS'
    obtain ⟨v, rfl⟩ := hS'
    obtain ⟨A, n, k', s₁, nr, q₀, hq, ϖ₂, φ, hA, hvA, hsh, hϖ₂, het, hc⟩ :=
      h8 L'.E L'.valuation O' κ' L'.FormField V' _ M' hfn' (fun v => (hnor v).2) htor v
    rw [hpiI]
    exact h9 L'.E L'.valuation O' κ' h0' L'.FormField A n k' s₁ nr q₀ hq ϖ₂ φ hA hsh hϖ₂ het hc ϖ' hϖ' _ hvA
      (by simpa only [FunctionFieldFormOver.uniformizerForm, ← hpi] using hnon)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
