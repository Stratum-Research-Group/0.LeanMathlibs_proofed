import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceComap
open scoped BigOperators

universe u

section

section

variable {M M' : Type u} [CommMonoid M] [CommMonoid M']

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom (q : M →* M') : (M' →* Multiplicative ℕ) →* (M →* Multiplicative ℕ) := MonoidHom.compHom' q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_apply (q : M →* M') (u' : M' →* Multiplicative ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom q u' = u'.comp q := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_injective {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom q) := by
  intro u v h
  ext x
  obtain ⟨y, rfl⟩ := hq.1 x
  exact DFunLike.congr_fun h y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_factor_through_faceQuot {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (u : M →* Multiplicative ℕ)
    (hu : MonoidHom.mker q ≤ MonoidHom.mker u) : ∃ u' : M' →* Multiplicative ℕ, u'.comp q = u := by
  have key : ∀ a b, q a = q b → u a = u b := by
    intro a b h
    obtain ⟨c, d, hc, hd, hcd⟩ := (hq.2 a b).1 h
    have hc' : u c = 1 := MonoidHom.mem_mker.1 (hu (MonoidHom.mem_mker.2 hc))
    have hd' : u d = 1 := MonoidHom.mem_mker.1 (hu (MonoidHom.mem_mker.2 hd))
    have := congrArg u hcd
    rw [map_mul, map_mul, hc', hd', mul_one, mul_one] at this
    exact this
  let g := Function.surjInv hq.1
  have hg : ∀ x, q (g x) = x := Function.surjInv_eq hq.1
  refine ⟨{ toFun := fun x => u (g x), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · rw [← u.map_one]; exact key _ _ (by rw [hg, map_one])
  · intro x y; rw [← map_mul]; exact key _ _ (by rw [hg, map_mul, hg, hg])
  · ext a; exact key _ _ (hg (q a))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_eq_comap (q : M →* M') (u' : M' →* Multiplicative ℕ) :
    MonoidHom.mker (u'.comp q) = (MonoidHom.mker u').comap q :=
  (MonoidHom.comap_mker u' q).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_le_comap (q : M →* M') (F' : Submonoid M') : MonoidHom.mker q ≤ F'.comap q := by
  intro x hx
  rw [MonoidHom.mem_mker] at hx
  show q x ∈ F'
  rw [hx]; exact F'.one_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isKernelFace_comap_iff {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (F' : Submonoid M') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace (F'.comap q) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F' := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨u', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_factor_through_faceQuot hq u (hu ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_le_comap q F')
    exact ⟨u', Submonoid.comap_injective_of_surjective hq.1 (by rw [← hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_eq_comap])⟩
  · rintro ⟨u', rfl⟩; exact ⟨u'.comp q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_eq_comap q u'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_face_eq_comap {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) {G : Submonoid M} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G)
    (h0 : MonoidHom.mker q ≤ G) : ∃ G' : Submonoid M', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G' ∧ G = G'.comap q := by
  obtain ⟨u, rfl⟩ := hG
  obtain ⟨u', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_factor_through_faceQuot hq u h0
  exact ⟨MonoidHom.mker u', ⟨u', rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_eq_comap q u'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.comap_eq_top_iff {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (F' : Submonoid M') :
    F'.comap q = ⊤ ↔ F' = ⊤ :=
  ⟨fun h => Submonoid.comap_injective_of_surjective hq.1 (h.trans (Submonoid.comap_top q).symm),
    fun h => h ▸ Submonoid.comap_top q⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_comap {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (F' : Submonoid M') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (F'.comap q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel
  have : {G : Submonoid M | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤ ∧ F'.comap q ≤ G} =
      (Submonoid.comap q) '' {G' : Submonoid M' | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G' ∧ G' ≠ ⊤ ∧ F' ≤ G'} := by
    ext G; constructor
    · rintro ⟨hG, hGt, hle⟩
      obtain ⟨G', hG', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_face_eq_comap hq hG ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_le_comap q F').trans hle)
      exact ⟨G', ⟨hG', fun h => hGt ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.comap_eq_top_iff hq G').2 h),
        (Submonoid.comap_le_comap_iff_of_surjective hq.1).1 hle⟩, rfl⟩
    · rintro ⟨G', ⟨hG', hGt, hle⟩, rfl⟩
      exact ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isKernelFace_comap_iff hq G').2 hG', fun h => hGt ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.comap_eq_top_iff hq G').1 h),
        (Submonoid.comap_le_comap_iff_of_surjective hq.1).2 hle⟩
  rw [this, Set.ncard_image_of_injective _ (Submonoid.comap_injective_of_surjective hq.1)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_mul_le_left (v w : M →* Multiplicative ℕ) : MonoidHom.mker (v * w) ≤ MonoidHom.mker v := by
  intro x hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero] at hx ⊢
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (v * w) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v x + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w x := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight; rw [MonoidHom.mul_apply, toAdd_mul]
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isAtom_comp_iff {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (u' : M' →* Multiplicative ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom (u'.comp q) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom u' := by
  have inj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_injective hq
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h, MonoidHom.one_comp]), fun v' w' h => ?_⟩
    rcases h2 (v'.comp q) (w'.comp q) (by rw [h, MonoidHom.mul_comp]) with h | h
    · left; exact inj (by rw [map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_apply]; exact h)
    · right; exact inj (by rw [map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_apply]; exact h)
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (inj (by rw [map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_apply]; exact h)), fun v w h => ?_⟩
    have hv : MonoidHom.mker q ≤ MonoidHom.mker v := by
      intro x hx
      have : x ∈ MonoidHom.mker (u'.comp q) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_eq_comap]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_le_comap q _ hx
      rw [h] at this; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_mul_le_left v w this
    have hw : MonoidHom.mker q ≤ MonoidHom.mker w := by
      intro x hx
      have : x ∈ MonoidHom.mker (u'.comp q) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_eq_comap]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_le_comap q _ hx
      rw [h, mul_comm] at this; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_mul_le_left w v this
    obtain ⟨v', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_factor_through_faceQuot hq v hv
    obtain ⟨w', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_factor_through_faceQuot hq w hw
    have : u' = v' * w' := inj (by rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_apply]; exact h)
    rcases h2 v' w' this with h | h
    · left; rw [h, MonoidHom.one_comp]
    · right; rw [h, MonoidHom.one_comp]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceComap
