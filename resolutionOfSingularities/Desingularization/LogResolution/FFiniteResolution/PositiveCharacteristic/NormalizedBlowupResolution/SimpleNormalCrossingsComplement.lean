import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.ReducedResolutionConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.ReducedSchemeResolution
open Desingularization.SingleBlowup

def IsSimpleNormalCrossingsComplementAt (W : Scheme.{u}) (V : W.Opens) (w : W) : Prop :=
  ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w)
    (S : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
    ringKrullDim (W.presheaf.stalk w) = m ∧
    ∀ (w' : W) (h : w' ⤳ w), w' ∈ V ↔ IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i))

theorem isSimpleNormalCrossingsComplementAt_of_isOpenImmersion {W W' : Scheme.{u}} (j : W' ⟶ W) [IsOpenImmersion j] (V : W.Opens)
    (V' : W'.Opens) (hV : ∀ x, x ∈ V' ↔ j.base x ∈ V) (w : W') (h : IsSimpleNormalCrossingsComplementAt W' V' w) :
    IsSimpleNormalCrossingsComplementAt W V (j.base w) := by
  obtain ⟨hreg, m, z, s, hspan, hdim, hu⟩ := h
  let e : W.presheaf.stalk (j.base w) ≃+* W'.presheaf.stalk w :=
    (asIso (j.stalkMap w)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), s, ?_, ?_, ?_⟩
  · have h1 : Ideal.map e.symm (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hspan]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro w₁ h₁
    have hmem : w₁ ∈ j.opensRange := h₁.mem_open j.opensRange.isOpen ⟨w, rfl⟩
    obtain ⟨w₁', rfl⟩ := hmem
    have h' : w₁' ⤳ w := (j.isOpenEmbedding.toIsInducing.specializes_iff).1 h₁
    rw [← hV, hu w₁' h']
    have key := j.stalkSpecializes_stalkMap_apply w₁' w h' (∏ i ∈ s, e.symm (z i))
    have hprod : j.stalkMap w (∏ i ∈ s, e.symm (z i)) = ∏ i ∈ s, z i := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ => e.apply_symm_apply (z i)
    rw [hprod] at key
    rw [← key]
    exact isUnit_map_iff (asIso (j.stalkMap w₁')).commRingCatIsoToRingEquiv _

theorem isEmpty_of_isLocallyGeneratedByNonZeroDivisor_bot {T : Scheme.{u}}
    (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (⊥ : T.IdealSheafData)) : IsEmpty T := by
  refine ⟨fun t => ?_⟩
  obtain ⟨U, g, htU, hg, hU⟩ := h t
  have h0 : g = 0 := by
    have : g ∈ Ideal.span {g} := Ideal.subset_span rfl
    rw [← hU] at this; simpa using this
  subst h0
  have h1 : (1 : Γ(T, U.1)) = 0 := by
    have := (mem_nonZeroDivisors_iff.mp hg).1 1
    simpa using this
  have h10 : (1 : T.presheaf.stalk t) = 0 := by
    have := congrArg (T.presheaf.germ U.1 t htU).hom h1
    simp at this
  exact one_ne_zero h10

theorem isBlowupAlongIdealSheaf_top_subschemeι_bot (Y : Scheme.{u}) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (⊤ : Y.IdealSheafData).subschemeι ⊥ := by
  refine ⟨fun x => isEmptyElim x, fun T g hg => ?_⟩
  simp only [Scheme.IdealSheafData.comap_bot] at hg
  have := isEmpty_of_isLocallyGeneratedByNonZeroDivisor_bot hg
  exact ⟨isInitialOfIsEmpty.to _, isInitialOfIsEmpty.hom_ext _ _,
    fun _ _ => isInitialOfIsEmpty.hom_ext _ _⟩

theorem exists_blowup_le_isSimpleNormalCrossingsComplementAt (k : Type u) [Field k] (hG : ExistsSimpleNormalCrossingsResolvingBlowupWithCenter k) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    {Y : Scheme.{u}} [IsIntegral Y] (ι : Y ⟶ X) [IsClosedImmersion ι] (U : X.Opens)
    (e : Y.IdealSheafData) (he : ∀ y, y ∈ e.support → ι.base y ∉ U)
    (hYreg : ∀ y, ¬ IsRegularLocalRing (Y.presheaf.stalk y) → ι.base y ∉ U) :
    ∃ (a' : Y.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Y), Desingularization.Blowup.IsBlowupAlongIdealSheaf π a' ∧ a' ≤ e ∧
      (∀ y, y ∈ a'.support → ι.base y ∉ U) ∧ ∀ w, IsSimpleNormalCrossingsComplementAt W (π ⁻¹ᵁ (ι ⁻¹ᵁ U)) w := by
  by_cases hη : ι.base (genericPoint Y) ∈ U
  · let NR : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
    let I₀ : Y.IdealSheafData := (Scheme.IdealSheafData.vanishingIdeal NR).comap ι
    have hI₀ : ∀ y, y ∈ I₀.support ↔ ι.base y ∉ U := fun y => by
      rw [Scheme.IdealSheafData.support_comap]
      change ι.base y ∈ ((Scheme.IdealSheafData.vanishingIdeal NR).support : Set X) ↔ _
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    obtain ⟨a, W, π, hbl, hle, hsupp, -, -, -, -, hsnc⟩ := hG Y (ι ≫ f) I₀ e
      (fun y hy => (hI₀ y).2 (hYreg y hy)) (fun h => (hI₀ _).1 h hη)
      (fun y hy => (hI₀ y).2 (he y hy))
    have hoff : supportCompl I₀ = ι ⁻¹ᵁ U := by
      ext y
      change y ∉ (I₀.support : Set Y) ↔ ι.base y ∈ U
      rw [SetLike.mem_coe, hI₀, not_not]
    refine ⟨a, W, π, hbl, hle, fun y hy => (hI₀ y).1 (hsupp hy), ?_⟩
    rw [← hoff]
    exact hsnc
  · have hall : ∀ y, ι.base y ∉ U := fun y hy =>
      hη ((((genericPoint_spec Y).specializes (Set.mem_univ y)).map ι.base.hom.continuous).mem_open
        U.isOpen hy)
    exact ⟨⊥, (⊤ : Y.IdealSheafData).subscheme, _, isBlowupAlongIdealSheaf_top_subschemeι_bot Y, bot_le,
      fun y _ => hall y, fun w => isEmptyElim w⟩

theorem exists_ne_mem_of_mem_support_iInf_vanishingIdeal {X : Scheme.{u}} {m : ℕ} (Z : Fin m → Closeds X) (i : Fin m) (x : X)
    (hx : x ∈ (⨅ (k : Fin m) (_ : k ≠ i), Scheme.IdealSheafData.vanishingIdeal (Z k)).support) :
    ∃ k, k ≠ i ∧ x ∈ Z k := by
  let C : Closeds X := ⟨⋃ (k : Fin m) (_ : k ≠ i), (Z k : Set X),
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => (Z k).isClosed⟩
  have hle : Scheme.IdealSheafData.vanishingIdeal C ≤
      ⨅ (k : Fin m) (_ : k ≠ i), Scheme.IdealSheafData.vanishingIdeal (Z k) :=
    le_iInf₂ fun k hk => Scheme.IdealSheafData.vanishingIdeal_antimono
      (show (Z k : Set X) ⊆ C from fun z hz => Set.mem_iUnion₂.mpr ⟨k, hk, hz⟩)
  have h2 : x ∈ (Scheme.IdealSheafData.vanishingIdeal C).support :=
    Scheme.IdealSheafData.support_antitone hle hx
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  simpa [C] using h2

theorem isSimpleNormalCrossingsComplementAt_sigmaDesc {X : Scheme.{u}} {m : ℕ} (q : Fin m → X.IdealSheafData) (U : X.Opens)
    (W : Fin m → Scheme.{u}) (π : ∀ i, W i ⟶ (q i).subscheme)
    (hsnc : ∀ i w, IsSimpleNormalCrossingsComplementAt (W i) (π i ⁻¹ᵁ ((q i).subschemeι ⁻¹ᵁ U)) w) (w : (∐ W : Scheme.{u})) :
    IsSimpleNormalCrossingsComplementAt (∐ W : Scheme.{u}) ((Sigma.desc fun i => π i ≫ (q i).subschemeι) ⁻¹ᵁ U) w := by
  suffices key : ∀ (i : Fin m) (y : W i), IsSimpleNormalCrossingsComplementAt (∐ W : Scheme.{u})
      ((Sigma.desc fun i => π i ≫ (q i).subschemeι) ⁻¹ᵁ U) ((Sigma.ι W i).base y) by
    obtain ⟨y, hy⟩ := (sigmaOpenCover W).covers w
    rw [← hy]
    exact key _ y
  intro i y
  refine isSimpleNormalCrossingsComplementAt_of_isOpenImmersion (Sigma.ι W i) _ _ (fun x => ?_) y (hsnc i y)
  have hc : Sigma.ι W i ≫ (Sigma.desc fun i => π i ≫ (q i).subschemeι) = π i ≫ (q i).subschemeι :=
    Sigma.ι_desc _ _
  change (q i).subschemeι.base ((π i).base x) ∈ U ↔
    (Sigma.desc fun i => π i ≫ (q i).subschemeι).base ((Sigma.ι W i).base x) ∈ U
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hc]

theorem existsSncResolvingBlowupOfReduced_of_components (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hG : ExistsSimpleNormalCrossingsResolvingBlowupWithCenter k) (hS : BlowupOfSplitIdealIsSigma.{u})
    (hX : ExtensionByZeroOfComponentIdeals.{u}) (hC : IrreducibleComponentsRegularLocus k) : ExistsSncResolvingBlowupOfReduced k := by
  intro X f _ _ _ _
  obtain ⟨m, Z, hint, hbot, hcov, hUo, hUd, hreg⟩ := hC X f
  let U : X.Opens := ⟨{x | IsRegularLocalRing (X.presheaf.stalk x)}, hUo⟩
  let q : Fin m → X.IdealSheafData := fun i => Scheme.IdealSheafData.vanishingIdeal (Z i)
  let e : ∀ i, (q i).subscheme.IdealSheafData := fun i =>
    (⨅ (k : Fin m) (_ : k ≠ i), q k).comap (q i).subschemeι
  have he : ∀ i y, y ∈ (e i).support → (q i).subschemeι.base y ∉ U := by
    intro i y hy hU
    rw [Scheme.IdealSheafData.support_comap] at hy
    obtain ⟨j, hj, hmem⟩ := exists_ne_mem_of_mem_support_iInf_vanishingIdeal Z i _ hy
    exact ((hreg i y).1 hU).2 j hj hmem
  have hYreg : ∀ i y, ¬ IsRegularLocalRing ((q i).subscheme.presheaf.stalk y) →
      (q i).subschemeι.base y ∉ U := fun i y hy hU => hy ((hreg i y).1 hU).1
  choose a' W π hbl hle hsupp hsnc using fun i =>
    @exists_blowup_le_isSimpleNormalCrossingsComplementAt k _ hG X f _ _ _ (q i).subscheme (hint i) (q i).subschemeι _ U (e i) (he i) (hYreg i)
  obtain ⟨hcomap, hsplit⟩ := hX X m q a' hle
  set a := ⨆ j, ((a' j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k) with ha
  have hN : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hB := hS X m q a W π hbot hsplit (fun i => by rw [hcomap i]; exact hbl i)
  have hsa : ∀ x, x ∈ a.support → x ∉ U := by
    intro x hx hxU
    obtain ⟨i, hi⟩ := hcov x
    have hr : x ∈ Set.range (q i).subschemeι.base := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hi
    obtain ⟨y, rfl⟩ := hr
    have hy : y ∈ (a.comap (q i).subschemeι).support := by
      rw [Scheme.IdealSheafData.support_comap]; exact hx
    rw [hcomap i] at hy
    exact hsupp i y hy hxU
  have hW := isSimpleNormalCrossingsComplementAt_sigmaDesc q U W π hsnc
  refine ⟨a, ∐ W, Sigma.desc fun i => π i ≫ (q i).subschemeι, U, hB, fun x hx => hsa x hx,
    fun w => (hW w).1, Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hB, hUd, ?_, fun x => Iff.rfl, hW⟩
  have h1 := hB.restrict U
  have htop : a.comap U.ι = ⊤ :=
    Desingularization.Blowup.comap_eq_top_of_notMem_support _ _ (fun x hx => hsa _ hx x.2)
  rw [htop] at h1
  exact h1.isIso_of_top

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.ReducedSchemeResolution
