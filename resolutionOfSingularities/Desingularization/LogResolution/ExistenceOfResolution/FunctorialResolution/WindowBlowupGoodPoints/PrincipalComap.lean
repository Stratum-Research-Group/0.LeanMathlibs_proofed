import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.PrincipalComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.mem_nonZeroDivisors_of_germ_ne_zero {W : Scheme.{u}} (hW : ∀ x : W, IsDomain (W.presheaf.stalk x)) (V' : W.Opens) (g : Γ(W, V'))
    (hg : ∀ (x : W) (hx : x ∈ V'), W.presheaf.germ V' x hx g ≠ 0) : g ∈ nonZeroDivisors Γ(W, V') := by
  have key : ∀ h : Γ(W, V'), h * g = 0 → h = 0 := by
    intro h hh
    apply TopCat.Presheaf.section_ext W.sheaf V' h 0
    intro x hx
    have := hW x
    have e : W.presheaf.germ V' x hx h * W.presheaf.germ V' x hx g = 0 := by rw [← map_mul, hh, map_zero]
    rcases mul_eq_zero.mp e with h1 | h1
    · change W.presheaf.germ V' x hx h = W.presheaf.germ V' x hx 0
      rw [h1, map_zero]
    · exact absurd h1 (hg x hx)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun h hh => key h (by rwa [mul_comm]), key⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.principal_comap_at {V W : Scheme.{u}} (π : V.IdealSheafData) (ν : W ⟶ V)
    (hW : ∀ x : W, IsDomain (W.presheaf.stalk x)) (hnd : IsNowhereDense ((π.comap ν).support : Set W)) (w : W)
    (U : V.affineOpens) (f : Γ(V, U.1)) (hwU : ν.base w ∈ U.1) (hU : π.ideal U = Ideal.span {f}) :
    ∃ (U' : W.affineOpens) (g : Γ(W, U'.1)), w ∈ U'.1 ∧ g ∈ nonZeroDivisors Γ(W, U'.1) ∧
      (π.comap ν).ideal U' = Ideal.span {g} := by
  obtain ⟨_, ⟨V', hV', rfl⟩, hwV', hle⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ ν ⁻¹ᵁ U.1 from hwU) (ν ⁻¹ᵁ U.1).isOpen
  have hid : (π.comap ν).ideal ⟨V', hV'⟩ = Ideal.span {ν.appLE U V' hle f} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le π ν U ⟨V', hV'⟩ hle, hU, Ideal.map_span, Set.image_singleton]
  refine ⟨⟨V', hV'⟩, _, hwV', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.mem_nonZeroDivisors_of_germ_ne_zero hW V' _ ?_, hid⟩
  intro x hx h0
  obtain ⟨N, hxN, iN, iN', hres⟩ :=
    W.presheaf.germ_eq x hx hx (ν.appLE U V' hle f) 0 (by rw [h0, map_zero])
  have hsub : (N : Set W) ⊆ ((π.comap ν).support : Set W) := by
    intro y hy
    have hyV : y ∈ V' := iN.le hy
    rw [SetLike.mem_coe, mem_support_iff_of_mem (U := ⟨V', hV'⟩) hyV, hid, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton]
    intro hb
    rw [SetLike.mem_coe, Scheme.mem_basicOpen _ _ y hyV] at hb
    have := hW y
    have hz : W.presheaf.germ V' y hyV (ν.appLE U V' hle f) = 0 := by
      rw [← W.presheaf.germ_res_apply iN y hy, hres, map_zero, map_zero]
    rw [hz] at hb
    exact not_isUnit_zero hb
  have hx' : x ∈ interior (closure ((π.comap ν).support : Set W)) :=
    interior_maximal (hsub.trans subset_closure) N.isOpen hxN
  rw [hnd] at hx'
  exact hx'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.PrincipalComap
