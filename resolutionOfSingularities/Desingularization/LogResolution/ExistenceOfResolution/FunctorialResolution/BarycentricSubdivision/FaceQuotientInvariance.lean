import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceQuotientInvariance
open scoped BigOperators

universe u

section

section

variable {M M' : Type u} [CommMonoid M] [CommMonoid M']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter_comap {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (F' : Submonoid M') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (F'.comap q) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter F').comp q := by
  have inj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_injective hq
  have hS : {a : M →* Multiplicative ℕ | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a ∧ F'.comap q ≤ MonoidHom.mker a} =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom q) '' {a' : M' →* Multiplicative ℕ | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a' ∧ F' ≤ MonoidHom.mker a'} := by
    ext a; constructor
    · rintro ⟨ha, hle⟩
      obtain ⟨a', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_factor_through_faceQuot hq a ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_le_comap q F').trans hle)
      refine ⟨a', ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isAtom_comp_iff hq a').1 ha, ?_⟩, rfl⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_eq_comap] at hle
      exact (Submonoid.comap_le_comap_iff_of_surjective hq.1).1 hle
    · rintro ⟨a', ⟨ha, hle⟩, rfl⟩
      refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isAtom_comp_iff hq a').2 ha, ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_comp_eq_comap]
      exact (Submonoid.comap_le_comap_iff_of_surjective hq.1).2 hle
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter
  change (∏ᶠ a ∈ {a : M →* Multiplicative ℕ | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a ∧ F'.comap q ≤ MonoidHom.mker a}, a) =
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pullbackHom q (∏ᶠ a' ∈ {a' : M' →* Multiplicative ℕ | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a' ∧ F' ≤ MonoidHom.mker a'}, a')
  rw [hS, finprod_mem_image inj.injOn, MonoidHom.map_finprod_of_injective _ inj]
  congr 1; funext a'
  rw [MonoidHom.map_finprod_of_injective _ inj]

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.image_comap_mem_faceChains {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) {s' : Finset (Submonoid M')} (hs : s' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) :
    s'.image (Submonoid.comap q) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains := by
  refine ⟨fun F hF => ?_, fun F hF G hG => ?_⟩
  · obtain ⟨F', hF', rfl⟩ := Finset.mem_image.1 hF
    exact ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isKernelFace_comap_iff hq F').2 (hs.1 F' hF').1,
      fun h => (hs.1 F' hF').2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.comap_eq_top_iff hq F').1 h)⟩
  · obtain ⟨F', hF', rfl⟩ := Finset.mem_image.1 hF
    obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    rcases hs.2 F' hF' G' hG' with h | h
    · exact Or.inl ((Submonoid.comap_le_comap_iff_of_surjective hq.1).2 h)
    · exact Or.inr ((Submonoid.comap_le_comap_iff_of_surjective hq.1).2 h)

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_image_comap {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (s' : Finset (Submonoid M')) (m : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (s'.image (Submonoid.comap q)) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter s' (q m) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval
  rw [Finset.sum_image (fun F _ G _ h => Submonoid.comap_injective_of_surjective hq.1 h)]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_comap hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter_comap hq]; rfl

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_image_comap {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (s' : Finset (Submonoid M')) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (s'.image (Submonoid.comap q)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter s' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone
  congr 1
  · rw [Finset.image_image]
    congr 1; funext F; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_comap hq F
  · congr 1
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨q m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_image_comap hq s' m).symm⟩
    · rintro ⟨m', rfl⟩
      obtain ⟨m, rfl⟩ := hq.1 m'
      exact ⟨m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_image_comap hq s' m⟩

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_comp_faceQuot {q : M →* M'} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q) (u' : M' →* Multiplicative ℕ)
    (p : Finset (Submonoid M') × (ℕ → ℚ)) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter u' p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (u'.comp q) (p.1.image (Submonoid.comap q), p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.image_comap_mem_faceChains hq h1, ?_, ?_, ?_⟩
  · show p.2 ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (p.1.image (Submonoid.comap q))).positiveOrthant
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_image_comap hq]; exact h2
  · show ∀ j ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (p.1.image (Submonoid.comap q))).support, 0 < p.2 j
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_image_comap hq]; exact h3
  · intro m
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (u'.comp q) m : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (p.1.image (Submonoid.comap q))).support
      (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (p.1.image (Submonoid.comap q)) m j : ℤ) : ℚ)) p.2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_image_comap hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_image_comap hq]
    exact h4 (q m)

end

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition_spec {b : Submonoid M → (M →* Multiplicative ℕ)} {u : M →* Multiplicative ℕ}
    (h : ∃ p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition; rw [dif_pos h]; exact h.choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition_eq_of_unique {b : Submonoid M → (M →* Multiplicative ℕ)} {u : M →* Multiplicative ℕ}
    (h : ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) {p : Finset (Submonoid M) × (ℕ → ℚ)} (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u = p :=
  h.unique (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition_spec h.exists) hp

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition_face_quotient_invariant : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.DecompositionFaceQuotientInvariant.{u} := by
  intro M M' _ _ _ _ hU hU' q hq u'
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition_spec (hU' u').exists
  have he := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition_eq_of_unique (hU (u'.comp q)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_comp_faceQuot hq u' _ hd)
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter u').2 = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (u'.comp q)).2 ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter u').1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (u'.comp q)).1
  rw [he]
  exact ⟨rfl, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_image_comap hq _).symm⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceQuotientInvariance
