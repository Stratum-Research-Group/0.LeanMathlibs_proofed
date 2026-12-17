import Desingularization.SemistableReduction.GoodModels.NormalizedBlowupModel
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
set_option linter.style.haveILetI false

theorem integralModel : IntegralOfFiniteFlatIsoOffSpecialFiber.{u} := by
  intro O' _ _ _ W' _ pw V' ν ⟨w, hw⟩ hfin hfl hdom U hUi hUiso
  have hwU : w ∈ U := (hUi w).2 hw
  have hUd : Dense (U : Set W') := U.isOpen.dense ⟨w, hwU⟩
  refine ⟨?_, hUd⟩
  haveI : ∀ v : V', _root_.IsReduced (V'.presheaf.stalk v) := fun v => by haveI := hdom v; infer_instance
  haveI : IsReduced V' := isReduced_of_isReduced_stalk V'
  obtain ⟨x0, -⟩ := (ν ∣_ U).surjective ⟨w, hwU⟩
  haveI : Nonempty (ν ⁻¹ᵁ U) := ⟨x0⟩
  haveI : Nonempty V' := ⟨x0.1⟩
  haveI : Nonempty U := ⟨⟨w, hwU⟩⟩
  haveI : IsIntegral (U : Scheme) := isIntegral_of_isOpenImmersion U.ι
  haveI : IsIntegral ((ν ⁻¹ᵁ U) : Scheme) := isIntegral_of_isOpenImmersion (ν ∣_ U)
  have hirr : IsIrreducible ((ν ⁻¹ᵁ U : V'.Opens) : Set V') := by
    have h1 : IsIrreducible (Set.univ : Set (ν ⁻¹ᵁ U)) := IrreducibleSpace.isIrreducible_univ _
    have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
    convert h2 using 1
    ext x
    constructor
    · intro h; exact ⟨⟨x, h⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩; exact y.2
  have hdense : Dense ((ν ⁻¹ᵁ U : V'.Opens) : Set V') := by
    rw [dense_iff_inter_open]
    intro A hA ⟨v, hvA⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
    set s := (ν ≫ pw).appTop ((Scheme.ΓSpecIso (CommRingCat.of O')).inv ϖ) with hs
    have hbo : (V'.basicOpen s : Set V') ⊆ ((ν ⁻¹ᵁ U : V'.Opens) : Set V') := by
      intro x hx
      have hx' : x ∈ (ν ≫ pw) ⁻¹ᵁ (Spec (CommRingCat.of O')).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of O')).inv ϖ) := by
        rw [Scheme.preimage_basicOpen_top]; exact hx
      change (ν ≫ pw) x ∈ (Spec (CommRingCat.of O')).basicOpen _ at hx'
      rw [basicOpen_eq_of_affine] at hx'
      show ν x ∈ U
      rw [hUi]
      intro hc
      rw [Scheme.Hom.comp_apply, hc] at hx'
      exact hx' ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
    let A' : V'.Opens := ⟨A, hA⟩
    set sA := V'.presheaf.map (homOfLE (le_top : A' ≤ ⊤)).op s with hsA
    have hbA : V'.basicOpen sA = ⊥ := by
      rw [hsA, Scheme.basicOpen_res]
      ext x
      simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
        TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxA hxs
      have : x ∈ A ∩ ((ν ⁻¹ᵁ U : V'.Opens) : Set V') := ⟨hxA, hbo hxs⟩
      rw [hempty] at this
      exact this
    have hsA0 : sA = 0 := (basicOpen_eq_bot_iff sA).1 hbA
    have hg0 : V'.presheaf.germ ⊤ v trivial s = 0 := by
      rw [← V'.presheaf.germ_res_apply (homOfLE (le_top : A' ≤ ⊤)) v hvA s, ← hsA, hsA0, map_zero]
    have hgs : V'.presheaf.germ ⊤ v trivial s = ((ν ≫ pw).stalkMap v).hom
        ((Spec (CommRingCat.of O')).presheaf.germ ⊤ ((ν ≫ pw) v) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of O')).inv ϖ)) := by
      exact (Scheme.Hom.germ_stalkMap_apply (ν ≫ pw) ⊤ v trivial _).symm
    set e := (Spec (CommRingCat.of O')).presheaf.germ ⊤ ((ν ≫ pw) v) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of O')).inv ϖ) with he_def
    have he : e ≠ 0 := by
      intro h0
      have hinj := germ_injective_of_isIntegral (Spec (CommRingCat.of O')) ((ν ≫ pw) v) (U := ⊤) trivial
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of O')).inv ϖ = 0 := hinj (by rw [← he_def, h0, map_zero])
      have h2 : ϖ = 0 := by
        have := congrArg (Scheme.ΓSpecIso (CommRingCat.of O')).hom h1
        simpa using this
      exact hϖ.ne_zero h2
    have hφ : ((ν ≫ pw).stalkMap v).hom.Flat := Flat.stalkMap (ν ≫ pw) v
    letI := ((ν ≫ pw).stalkMap v).hom.toAlgebra
    have : Module.Flat _ (V'.presheaf.stalk v) := hφ
    have hreg : IsSMulRegular (V'.presheaf.stalk v) e :=
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero he)
    have h10 : (1 : V'.presheaf.stalk v) = 0 := by
      apply hreg
      show e • (1 : V'.presheaf.stalk v) = e • (0 : V'.presheaf.stalk v)
      rw [smul_zero, Algebra.smul_def, mul_one]
      show ((ν ≫ pw).stalkMap v).hom e = 0
      rw [← hgs]; exact hg0
    exact one_ne_zero h10

  have huniv : IsIrreducible (Set.univ : Set V') := by
    have := hirr.closure
    rwa [hdense.closure_eq] at this
  haveI : IrreducibleSpace V' := (irreducibleSpace_def V').2 huniv
  exact isIntegral_of_irreducibleSpace_of_isReduced V'

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
