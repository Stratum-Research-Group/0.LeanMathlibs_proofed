import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceComapIsomorphisms
open scoped BigOperators

universe u

section

variable {M M' : Type u} [CommMonoid M] [CommMonoid M']

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap (e : M ≃* M') (F' : Submonoid M') : Submonoid M := F'.comap e.toMonoidHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_faceComap (e : M ≃* M') (F' : Submonoid M') (x : M) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e F' ↔ e x ∈ F' := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_comap_symm (e : M ≃* M') (F : Submonoid M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e (F.comap e.symm.toMonoidHom) = F := by
  ext x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_faceComap, Submonoid.mem_comap]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_le_iff (e : M ≃* M') {F' G' : Submonoid M'} : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e F' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e G' ↔ F' ≤ G' := by
  constructor
  · intro h y hy
    have := h (x := e.symm y) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_faceComap]; simpa using hy)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_faceComap] at this
    simpa using this
  · intro h x hx
    exact h hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_injective (e : M ≃* M') : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e) := fun _ _ h =>
  le_antisymm ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_le_iff e).1 h.le) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_le_iff e).1 h.ge)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_top (e : M ≃* M') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e ⊤ = ⊤ := by
  ext x
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_faceComap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_ne_top_iff (e : M ≃* M') {F' : Submonoid M'} : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e F' ≠ ⊤ ↔ F' ≠ ⊤ := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_top e]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_injective e).ne_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_mulEquiv (e : M ≃* M') (u' : M' →* Multiplicative ℕ) :
    MonoidHom.mker (u'.comp e.toMonoidHom) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e (MonoidHom.mker u') := by
  ext x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_faceComap, MonoidHom.mem_mker, MonoidHom.mem_mker]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isKernelFace_faceComap (e : M ≃* M') {F' : Submonoid M'} : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e F') ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F' := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.comp e.symm.toMonoidHom, ?_⟩
    ext y
    rw [MonoidHom.mem_mker, MonoidHom.comp_apply, ← MonoidHom.mem_mker, hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_faceComap]
    simp
  · rintro ⟨u', hu'⟩
    exact ⟨u'.comp e.toMonoidHom, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_mulEquiv, hu']⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr (e : M ≃* M') : (M' →* Multiplicative ℕ) ≃* (M →* Multiplicative ℕ) where
  toFun u' := u'.comp e.toMonoidHom
  invFun u := u.comp e.symm.toMonoidHom
  left_inv u' := by ext x; simp
  right_inv u := by ext x; simp
  map_mul' v w := by ext x; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr_apply (e : M ≃* M') (u' : M' →* Multiplicative ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e u' = u'.comp e.toMonoidHom := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isAtom_homCongr (e : M ≃* M') (a' : M' →* Multiplicative ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e a') ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h, map_one]), fun v w h => ?_⟩
    rcases h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e w) (by rw [h, map_mul]) with h3 | h3
    · left
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).injective (by rw [h3, map_one])
    · right
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).injective (by rw [h3, map_one])
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).injective (by rw [h, map_one])), fun v w h => ?_⟩
    have h' : a' = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).symm v * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).symm w := by
      apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).injective
      rw [map_mul]
      simpa using h
    rcases h2 _ _ h' with h3 | h3
    · left
      rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).apply_symm_apply v, h3, map_one]
    · right
      rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).apply_symm_apply w, h3, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_homCongr (e : M ≃* M') (a' : M' →* Multiplicative ℕ) :
    MonoidHom.mker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e a') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e (MonoidHom.mker a') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_mulEquiv e a'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter_faceComap (e : M ≃* M') (F' : Submonoid M') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap e F') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter F') := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter
  rw [← finprod_comp_equiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homCongr e).toEquiv]
  rw [MulEquiv.map_finprod]
  refine finprod_congr fun a' => ?_
  rw [MulEquiv.map_finprod]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isAtom_homCongr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_homCongr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceComap_le_iff]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceComapIsomorphisms
