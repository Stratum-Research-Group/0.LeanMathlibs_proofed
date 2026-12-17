import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsomorphismInvariance
universe u

section

section

variable {M M' : Type u} [CommMonoid M] [CommMonoid M']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_lift_of {G : Type u} [CommGroup G] (f : M →* G) (m : M) :
    Algebra.GrothendieckGroup.lift f (Algebra.GrothendieckGroup.of m) = f m := by
  have h := Algebra.GrothendieckGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckGroup.lift_symm_apply] at h
  exact DFunLike.congr_fun h m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_hom_ext {G : Type u} [CommGroup G] {g₁ g₂ : Algebra.GrothendieckGroup M →* G}
    (h : ∀ m, g₁ (Algebra.GrothendieckGroup.of m) = g₂ (Algebra.GrothendieckGroup.of m)) : g₁ = g₂ := by
  apply Algebra.GrothendieckGroup.lift.symm.injective
  rw [Algebra.GrothendieckGroup.lift_symm_apply, Algebra.GrothendieckGroup.lift_symm_apply]
  ext m
  exact h m

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr (e : M ≃* M') : Algebra.GrothendieckGroup M ≃* Algebra.GrothendieckGroup M' :=
  MonoidHom.toMulEquiv
    (Algebra.GrothendieckGroup.lift ((Algebra.GrothendieckGroup.of (M := M')).comp e.toMonoidHom))
    (Algebra.GrothendieckGroup.lift ((Algebra.GrothendieckGroup.of (M := M)).comp e.symm.toMonoidHom))
    (by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_hom_ext; intro m
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_lift_of, MonoidHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_lift_of,
        MonoidHom.comp_apply]
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply])
    (by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_hom_ext; intro m
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_lift_of, MonoidHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_lift_of,
        MonoidHom.comp_apply]
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr_of (e : M ≃* M') (m : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr e (Algebra.GrothendieckGroup.of m) = Algebra.GrothendieckGroup.of (e m) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroup_lift_of ((Algebra.GrothendieckGroup.of (M := M')).comp e.toMonoidHom) m

end

section

variable {G G' : Type u} [CommGroup G] [CommGroup G']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.saturated_map_mulEquiv (f : G ≃* G') (Q : Submonoid G) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (Q.map f.toMonoidHom) := by
  intro g n hn hg
  rw [Submonoid.mem_map_equiv] at hg ⊢
  rw [map_pow] at hg
  exact h _ n hn hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.free_sharp_map_mulEquiv (f : G ≃* G') (Q : Submonoid G) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (Q.map f.toMonoidHom) := by
  obtain ⟨r, e, he, hgen, huniq⟩ := h
  refine ⟨r, fun i => f (e i), ?_, ?_, ?_⟩
  · intro i
    rw [Submonoid.mem_map_equiv]
    simpa using he i
  · intro q hq
    rw [Submonoid.mem_map_equiv] at hq
    obtain ⟨c, w, hw, hw', hqe⟩ := hgen _ hq
    refine ⟨c, f w, ?_, ?_, ?_⟩
    · rw [Submonoid.mem_map_equiv]; simpa using hw
    · rw [Submonoid.mem_map_equiv]; simpa [map_inv] using hw'
    · have := congrArg f hqe
      simpa [map_mul, map_prod, map_pow] using this
  · intro c c' ⟨w, hw, hw', hwe⟩
    rw [Submonoid.mem_map_equiv] at hw hw'
    apply huniq
    refine ⟨f.symm w, hw, by simpa [map_inv] using hw', ?_⟩
    have := congrArg f.symm hwe
    simpa [map_mul, map_prod, map_pow] using this

end

section

variable {M M' : Type u} [CommMonoid M] [CommMonoid M']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.comp_symm_toMonoidHom_comp (e : M ≃* M') (u : M →* Multiplicative ℕ) :
    (u.comp e.symm.toMonoidHom).comp e.toMonoidHom = u := by
  ext m; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.mem_positiveLocus_comp_iff (e : M ≃* M') (φ : (M →* Multiplicative ℕ) → ℕ) (m' : M') :
    m' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder (fun u' : M' →* Multiplicative ℕ => φ (u'.comp e.toMonoidHom)) ↔ e.symm m' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder φ := by
  constructor
  · intro h u
    have := h (u.comp e.symm.toMonoidHom)
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.comp_symm_toMonoidHom_comp] at this
    simpa using this
  · intro h u'
    have := h (u'.comp e.toMonoidHom)
    simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.chartMonoid_map_mulEquiv (e : M ≃* M') (K : Set M) (K' : Set M') (hK : ∀ m', m' ∈ K' ↔ e.symm m' ∈ K) (k : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid K' (e k) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid K k).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr e).toMonoidHom := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid
  rw [MonoidHom.map_mclosure]
  congr 1
  ext g
  simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, Set.mem_image, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro (⟨m', rfl⟩ | ⟨k', hk', rfl⟩)
    · exact ⟨Algebra.GrothendieckGroup.of (e.symm m'), Or.inl ⟨_, rfl⟩, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr_of, MulEquiv.apply_symm_apply]⟩
    · refine ⟨Algebra.GrothendieckGroup.of (e.symm k') / Algebra.GrothendieckGroup.of k,
        Or.inr ⟨e.symm k', (hK k').1 hk', rfl⟩, ?_⟩
      rw [map_div, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr_of, MulEquiv.apply_symm_apply]
  · rintro ⟨x, (⟨m, rfl⟩ | ⟨k₁, hk₁, rfl⟩), rfl⟩
    · exact Or.inl ⟨e m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr_of e m).symm⟩
    · refine Or.inr ⟨e k₁, (hK _).2 (by simpa using hk₁), ?_⟩
      rw [map_div, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.grothendieckGroupCongr_of]

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.admissibleOrderFunction_iso_invariant : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.AdmissibleOrderFunctionIsoInvariant.{u} := by
  intro M M' _ _ e φ ⟨h0, ⟨L, hLne, hL⟩, ⟨s, hs, hsg⟩, hch⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h0
  · refine ⟨L.image (fun p => (e p.1, e p.2)), hLne.image _, fun u' => ?_⟩
    obtain ⟨hle, p, hp, hpe⟩ := hL (u'.comp e.toMonoidHom)
    refine ⟨?_, ⟨(e p.1, e p.2), Finset.mem_image_of_mem _ hp, by simpa using hpe⟩⟩
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    simpa using hle p hp
  · refine ⟨s.image e, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.mem_positiveLocus_comp_iff]
      simpa using hs (Finset.mem_coe.2 hi)
    · intro k' hk'
      obtain ⟨i, hi, p, hp⟩ := hsg _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.mem_positiveLocus_comp_iff e φ k').1 hk')
      refine ⟨e i, Finset.mem_image_of_mem _ hi, e p, ?_⟩
      rw [← map_mul, ← hp, MulEquiv.apply_symm_apply]
  · intro k' hk'
    have hk := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.mem_positiveLocus_comp_iff e φ k').1 hk'
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.chartMonoid_map_mulEquiv e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder φ) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.mem_positiveLocus_comp_iff e φ) (e.symm k')
    rw [MulEquiv.apply_symm_apply] at hc
    rw [hc]
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.saturated_map_mulEquiv _ _ (hch _ hk).1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.free_sharp_map_mulEquiv _ _ (hch _ hk).2⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsomorphismInvariance
