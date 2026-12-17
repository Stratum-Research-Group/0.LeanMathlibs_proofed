import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.WordPointCoefficientMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.InfiniteRankSpecialization
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

theorem exists_subring_ringHom_of_specializes {F₀ κ : Type*} [Field F₀] [Field κ] [Algebra F₀ κ] {ι : Type}
    (z z' : ι → κ) (hsp : ∀ p : MvPolynomial ι F₀, aeval z p = 0 → aeval z' p = 0)
    (G : Set (MvPolynomial ι F₀)) (hG : ∀ g ∈ G, aeval z g ≠ 0 ∧ aeval z' g ≠ 0) :
    ∃ (Rs : Subring κ) (φ : Rs →+* κ),
      (∀ c : F₀, ∃ h : algebraMap F₀ κ c ∈ Rs, φ ⟨_, h⟩ = algebraMap F₀ κ c) ∧
      (∀ i, ∃ h : z i ∈ Rs, φ ⟨z i, h⟩ = z' i) ∧
      (∀ g ∈ G, ∃ e ∈ Rs, e * aeval z g = 1) := by
  classical
  let A := MvPolynomial ι F₀
  let Mon : Submonoid A := Submonoid.closure G
  let e₁ : A →+* κ := (aeval z : A →ₐ[F₀] κ)
  let e₂ : A →+* κ := (aeval z' : A →ₐ[F₀] κ)
  have hM₁ : Mon ≤ (IsUnit.submonoid κ).comap e₁ :=
    Submonoid.closure_le.2 fun g hg => isUnit_iff_ne_zero.2 (hG g hg).1
  have hM₂ : Mon ≤ (IsUnit.submonoid κ).comap e₂ :=
    Submonoid.closure_le.2 fun g hg => isUnit_iff_ne_zero.2 (hG g hg).2
  let ε₁ : Localization Mon →+* κ := IsLocalization.lift (M := Mon) (g := e₁) fun m => hM₁ m.2
  let ε₂ : Localization Mon →+* κ := IsLocalization.lift (M := Mon) (g := e₂) fun m => hM₂ m.2
  have hε₁ : ∀ a, ε₁ (algebraMap A _ a) = e₁ a := IsLocalization.lift_eq _
  have hε₂ : ∀ a, ε₂ (algebraMap A _ a) = e₂ a := IsLocalization.lift_eq _
  have hker : ∀ a, ε₁ a = 0 → ε₂ a = 0 := fun a ha => by
    obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective Mon a
    have s := IsLocalization.mk'_spec (Localization Mon) p m
    have h1 := congrArg ε₁ s
    have h2 := congrArg ε₂ s
    rw [map_mul, hε₁, hε₁] at h1
    rw [map_mul, hε₂, hε₂] at h2
    simp only at ha
    rw [ha, zero_mul] at h1
    have hp : e₂ p = 0 := hsp p h1.symm
    rw [hp] at h2
    exact (mul_eq_zero.1 h2).resolve_right (hM₂ m.2).ne_zero
  let f : Localization Mon →+* ε₁.range := ε₁.rangeRestrict
  have hf : Function.Surjective f := ε₁.rangeRestrict_surjective
  have hk : RingHom.ker f ≤ RingHom.ker ε₂ := fun a ha => by
    rw [RingHom.mem_ker] at ha ⊢
    exact hker a (congrArg Subtype.val ha)
  let φ : ε₁.range →+* κ :=
    (RingHom.liftOfRightInverse f (Function.surjInv hf) (Function.rightInverse_surjInv hf)) ⟨ε₂, hk⟩
  have hφ : ∀ a, φ (f a) = ε₂ a := fun a =>
    RingHom.liftOfRightInverse_comp_apply f _ _ ⟨ε₂, hk⟩ a
  have key : ∀ a : A, ∃ h : e₁ a ∈ ε₁.range, φ ⟨_, h⟩ = e₂ a := fun a =>
    ⟨⟨algebraMap A _ a, hε₁ a⟩, by
      have := hφ (algebraMap A _ a)
      rw [hε₂] at this
      rw [← this]
      congr 1
      exact Subtype.ext (hε₁ a).symm⟩
  refine ⟨ε₁.range, φ, fun c => ?_, fun i => ?_, fun g hg => ?_⟩
  · obtain ⟨h, e⟩ := key (C c)
    have e1 : e₁ (C c) = algebraMap F₀ κ c := aeval_C _ _
    have e2 : e₂ (C c) = algebraMap F₀ κ c := aeval_C _ _
    refine ⟨e1 ▸ h, ?_⟩
    have : (⟨algebraMap F₀ κ c, e1 ▸ h⟩ : ε₁.range) = ⟨e₁ (C c), h⟩ := Subtype.ext e1.symm
    rw [this, e, e2]
  · obtain ⟨h, e⟩ := key (X i)
    have e1 : e₁ (X i) = z i := aeval_X _ _
    have e2 : e₂ (X i) = z' i := aeval_X _ _
    refine ⟨e1 ▸ h, ?_⟩
    have : (⟨z i, e1 ▸ h⟩ : ε₁.range) = ⟨e₁ (X i), h⟩ := Subtype.ext e1.symm
    rw [this, e, e2]
  · let m : Mon := ⟨g, Submonoid.subset_closure hg⟩
    refine ⟨ε₁ (IsLocalization.mk' (Localization Mon) (1 : A) m), ⟨_, rfl⟩, ?_⟩
    have s := IsLocalization.mk'_spec (Localization Mon) (1 : A) m
    have := congrArg ε₁ s
    rw [map_mul, hε₁, hε₁, map_one] at this
    exact this

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
