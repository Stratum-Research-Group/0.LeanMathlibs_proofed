import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

open TensorProduct LinearMap

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion

def TorOneVanishing (A : Type u) [CommRing A] (M : Type w) [AddCommGroup M] [Module A M] (N : Type u) [AddCommGroup N] [Module A N] : Prop :=
  ∀ (K L : Type u) [AddCommGroup K] [Module A K] [AddCommGroup L] [Module A L]
    (f : K →ₗ[A] L) (g : L →ₗ[A] N), Function.Injective f → Function.Surjective g →
    Function.Exact f g → Function.Injective (f.rTensor M)

variable {A : Type u} [CommRing A] {M : Type w} [AddCommGroup M] [Module A M]

theorem torOneVanishing_of_linearEquiv {N N₂ : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N₂]
    [Module A N₂] (e : N ≃ₗ[A] N₂) (h : TorOneVanishing A M N) : TorOneVanishing A M N₂ := by
  intro K L _ _ _ _ f g hf hg hfg
  refine h K L f (e.symm.toLinearMap ∘ₗ g) hf (e.symm.surjective.comp hg) ?_
  intro y
  rw [← hfg y]
  simp

theorem torOneVanishing_of_subsingleton {N : Type u} [AddCommGroup N] [Module A N] [Subsingleton N] :
    TorOneVanishing A M N := by
  intro K L _ _ _ _ f g hf hg hfg
  have hs : Function.Surjective f := fun y => (hfg y).mp (Subsingleton.elim _ _)
  let e := LinearEquiv.ofBijective f ⟨hf, hs⟩
  have : f.rTensor M = (LinearEquiv.rTensor M e).toLinearMap := by
    rw [LinearEquiv.coe_rTensor]; rfl
  rw [this]
  exact (LinearEquiv.rTensor M e).injective

theorem torOneVanishing_of_exact {N N' N'' : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N']
    [Module A N'] [AddCommGroup N''] [Module A N''] (i : N' →ₗ[A] N) (q : N →ₗ[A] N'')
    (hi : Function.Injective i) (hq : Function.Surjective q) (hiq : Function.Exact i q)
    (h' : TorOneVanishing A M N') (h'' : TorOneVanishing A M N'') : TorOneVanishing A M N := by
  intro K L _ _ _ _ f g hf hg hfg
  let L' : Submodule A L := LinearMap.ker (q ∘ₗ g)
  have hfL : ∀ k, f k ∈ L' := fun k => by
    simp [L', hfg.apply_apply_eq_zero]
  let f' : K →ₗ[A] L' := f.codRestrict L' hfL
  have hgL : ∀ l : L', g l ∈ LinearMap.range i := fun l =>
    (hiq (g l)).mp (LinearMap.mem_ker.mp l.2)
  let g' : L' →ₗ[A] N' :=
    (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ (g ∘ₗ L'.subtype).codRestrict _ hgL
  have hg'i : ∀ l : L', i (g' l) = g l := fun l => by
    have := congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply ⟨g l, hgL l⟩)
    rw [LinearEquiv.ofInjective_apply] at this
    exact this
  have hf' : Function.Injective f' := fun a b hab => hf (by simpa [f'] using congrArg Subtype.val hab)
  have hg' : Function.Surjective g' := by
    intro n
    obtain ⟨l, hl⟩ := hg (i n)
    have hl' : l ∈ L' := by simp [L', hl, hiq.apply_apply_eq_zero]
    refine ⟨⟨l, hl'⟩, hi ?_⟩
    rw [hg'i]; exact hl
  have hex' : Function.Exact f' g' := by
    intro l
    constructor
    · intro h0
      have : g l = 0 := by rw [← hg'i, h0, map_zero]
      obtain ⟨k, hk⟩ := (hfg l).mp this
      exact ⟨k, Subtype.ext (by simpa [f'] using hk)⟩
    · rintro ⟨k, rfl⟩
      apply hi
      rw [hg'i, map_zero]
      simpa [f'] using hfg.apply_apply_eq_zero k
  have h1 := h' K L' f' g' hf' hg' hex'
  have h2 := h'' L' L L'.subtype (q ∘ₗ g) L'.injective_subtype (hq.comp hg)
    (LinearMap.exact_subtype_ker_map _)
  have hcomp : f = L'.subtype ∘ₗ f' := by ext; rfl
  rw [hcomp, LinearMap.rTensor_comp]
  exact h2.comp h1

theorem rTensor_zero_apply {X Y : Type*} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module A Y] (z : X ⊗[A] M) : ((0 : X →ₗ[A] Y).rTensor M) z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

theorem torOneVanishing_of_presentation {N F R : Type u} [AddCommGroup N] [Module A N] [AddCommGroup F] [Module A F]
    [Module.Projective A F] [AddCommGroup R] [Module A R] (f0 : R →ₗ[A] F) (g0 : F →ₗ[A] N)
    (hg0 : Function.Surjective g0) (hex0 : Function.Exact f0 g0)
    (hT : Function.Injective (f0.rTensor M)) : TorOneVanishing A M N := by
  intro K L _ _ _ _ f g hf hg hfg
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g g0 hg
  have hρ : ∀ r, h (f0 r) ∈ LinearMap.range f := fun r =>
    (hfg _).mp (by rw [← LinearMap.comp_apply g h, hh, hex0.apply_apply_eq_zero])
  let ρ : R →ₗ[A] K :=
    (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ (h ∘ₗ f0).codRestrict _ hρ
  have hfρ : ∀ r, f (ρ r) = h (f0 r) := fun r => by
    have := congrArg Subtype.val
      ((LinearEquiv.ofInjective f hf).apply_symm_apply ⟨h (f0 r), hρ r⟩)
    rw [LinearEquiv.ofInjective_apply] at this
    exact this
  let φ : (K × F) →ₗ[A] L := f.coprod h
  let ψ : R →ₗ[A] (K × F) := (-ρ).prod f0
  have hφ : Function.Surjective φ := by
    intro l
    obtain ⟨p, hp⟩ := hg0 (g l)
    have : g (l - h p) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply g h, hh, hp, sub_self]
    obtain ⟨k, hk⟩ := (hfg _).mp this
    exact ⟨(k, p), by simp [φ, hk]⟩
  have hex : Function.Exact ψ φ := by
    rintro ⟨k, p⟩
    constructor
    · intro h0
      have h0' : f k + h p = 0 := by simpa [φ] using h0
      have hp' : h p = - f k := eq_neg_of_add_eq_zero_right h0'
      have hp : g0 p = 0 := by
        rw [← hh, LinearMap.comp_apply, hp', map_neg, hfg.apply_apply_eq_zero, neg_zero]
      obtain ⟨r, hr⟩ := (hex0 p).mp hp
      have hk : k = -ρ r := hf (by rw [map_neg, hfρ, hr, hp', neg_neg])
      exact ⟨r, Prod.ext (by simp [ψ, hk]) (by simp [ψ, hr])⟩
    · rintro ⟨r, hr⟩
      rw [← hr]
      simp [φ, ψ, hfρ]
  rw [injective_iff_map_eq_zero]
  intro x hx
  let inl := LinearMap.inl A K F
  have hφinl : φ ∘ₗ inl = f := by ext; simp [φ, inl]
  have h1 : φ.rTensor M (inl.rTensor M x) = 0 := by
    rw [← LinearMap.rTensor_comp_apply, hφinl, hx]
  obtain ⟨y, hy⟩ := ((rTensor_exact M hex hφ) _).mp h1
  have e1 : (LinearMap.snd A K F) ∘ₗ ψ = f0 := by ext; simp [ψ]
  have e2 : (LinearMap.snd A K F) ∘ₗ inl = 0 := by ext; simp [inl]
  have h2 : f0.rTensor M y = 0 := by
    rw [← e1, LinearMap.rTensor_comp_apply, hy, ← LinearMap.rTensor_comp_apply, e2,
      rTensor_zero_apply]
  have hy0 : y = 0 := hT (by rw [h2, map_zero])
  have e3 : (LinearMap.fst A K F) ∘ₗ inl = LinearMap.id := by ext; simp [inl]
  have : x = (LinearMap.fst A K F).rTensor M (inl.rTensor M x) := by
    rw [← LinearMap.rTensor_comp_apply, e3, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [this, ← hy, hy0, map_zero, map_zero]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion
