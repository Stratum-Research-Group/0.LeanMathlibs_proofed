import Desingularization.FunctorialResolution.CartierPullback.IsPrincipalCover.PrincipalCovers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CartierPullback

variable {X W : Scheme.{u}}

theorem mem_map_ideal_of_restrict_mem (π : W ⟶ X) [QuasiCompact π] (M : W.IdealSheafData) (U : X.affineOpens)
    {IA : Ideal Γ(X, U.1)} {G : Finset Γ(X, U.1)} {O : Γ(X, U.1) → W.Opens}
    (C : IsPrincipalCover (π ⁻¹ᵁ U.1) (π.app U.1).hom IA G O) (r : Γ(X, U.1))
    (h : ∀ b (hb : b ∈ G), restrict (C.le b hb) ((π.app U.1).hom r) ∈ M.ideal ⟨O b, C.isAffineOpen b hb⟩) :
    r ∈ (M.map π).ideal U := by
  have hker : (M.map π).ideal U = RingHom.ker ((M.subschemeι ≫ π).app U.1).hom := by
    rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply]
  rw [hker, RingHom.mem_ker]
  change (M.subschemeι.app (π ⁻¹ᵁ U.1)).hom ((π.app U.1).hom r) = 0
  apply ext_of_germ
  intro z hz
  obtain ⟨b, hb, hzb⟩ := C.covers (M.subschemeι z) hz
  have h0 : (M.subschemeι.app (O b)).hom (restrict (C.le b hb) ((π.app U.1).hom r)) = 0 := by
    rw [← RingHom.mem_ker, Scheme.IdealSheafData.ker_subschemeι_app M ⟨O b, C.isAffineOpen b hb⟩]
    exact h b hb
  have hle : M.subschemeι ⁻¹ᵁ O b ≤ M.subschemeι ⁻¹ᵁ (π ⁻¹ᵁ U.1) := fun x hx => C.le b hb hx
  have hnat : restrict hle ((M.subschemeι.app (π ⁻¹ᵁ U.1)).hom ((π.app U.1).hom r)) =
      (M.subschemeι.app (O b)).hom (restrict (C.le b hb) ((π.app U.1).hom r)) := by
    have hn := congrArg (fun f => CommRingCat.Hom.hom f ((π.app U.1).hom r))
      (M.subschemeι.naturality (homOfLE (C.le b hb)).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hn
    exact hn.symm
  rw [← germ_restrict hle z hzb, hnat, h0, map_zero, map_zero]

theorem comap_ideal_eq_map (π : W ⟶ X) (I : X.IdealSheafData) (U : X.affineOpens) (V : W.affineOpens)
    (h : V.1 ≤ π ⁻¹ᵁ U.1) :
    (I.comap π).ideal V = Ideal.map ((restrict h).comp (π.app U.1).hom) (I.ideal U) := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I π U V h]
  rfl

theorem exists_pow_le_comap_map (π : W ⟶ X) [QuasiCompact π] [QuasiSeparatedSpace W] (I : X.IdealSheafData)
    (J : W.IdealSheafData) (U : X.affineOpens) {G : Finset Γ(X, U.1)} {O : Γ(X, U.1) → W.Opens}
    (C : IsPrincipalCover (π ⁻¹ᵁ U.1) (π.app U.1).hom (I.ideal U) G O)
    (hfg : ∀ a (ha : a ∈ G), (J.ideal ⟨O a, C.isAffineOpen a ha⟩).FG)
    (hF1 : ∀ s : Γ(W, π ⁻¹ᵁ U.1), ∃ m : ℕ, ∀ y ∈ I.ideal U ^ m, ∃ r,
      (π.app U.1).hom y * s = (π.app U.1).hom r)
    {a : Γ(X, U.1)} (ha : a ∈ G) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ((I.comap π) ^ d * J).ideal ⟨O a, C.isAffineOpen a ha⟩ ≤
      ((((I.comap π) ^ d * J).map π).comap π).ideal ⟨O a, C.isAffineOpen a ha⟩ := by
  classical
  have hL : ∀ b (hb : b ∈ G), (I.comap π).ideal ⟨O b, C.isAffineOpen b hb⟩ =
      Ideal.map ((restrict (C.le b hb)).comp (π.app U.1).hom) (I.ideal U) :=
    fun b hb => comap_ideal_eq_map π I U ⟨O b, C.isAffineOpen b hb⟩ (C.le b hb)
  obtain ⟨d₁, S, hS, hspan⟩ := C.exists_finset_le_span (I.comap π) J hL ha (hfg a ha)
  choose m hm using hF1
  refine ⟨d₁ + S.sup m, fun d hd => ?_⟩
  refine (hspan d (by omega)).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  have hmσ : m σ ≤ d - d₁ := le_trans (Finset.le_sup hσ) (by omega)
  obtain ⟨r, hr⟩ := hm σ (a ^ (d - d₁))
    (Ideal.pow_le_pow_right hmσ (Ideal.pow_mem_pow (C.mem_ideal a ha) _))
  have hres : ∀ b (hb : b ∈ G), restrict (C.le b hb) ((π.app U.1).hom r) =
      restrict (C.le b hb) ((π.app U.1).hom a) ^ (d - d₁) * restrict (C.le b hb) σ := by
    intro b hb
    rw [← hr, map_mul, map_pow, map_pow]
  have hrmem : r ∈ (((I.comap π) ^ d * J).map π).ideal U := by
    apply mem_map_ideal_of_restrict_mem π _ U C r
    intro b hb
    rw [hres b hb, ideal_pow_mul]
    have hσb := hS σ hσ b hb
    rw [ideal_pow_mul] at hσb
    have hab : restrict (C.le b hb) ((π.app U.1).hom a) ∈ (I.comap π).ideal ⟨O b, C.isAffineOpen b hb⟩ := by
      rw [hL b hb]
      exact Ideal.mem_map_of_mem _ (C.mem_ideal a ha)
    have hmul := Ideal.mul_mem_mul (Ideal.pow_mem_pow hab (d - d₁)) hσb
    rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : d₁ ≤ d)] at hmul
  rw [SetLike.mem_coe, comap_ideal_eq_map π _ U ⟨O a, C.isAffineOpen a ha⟩ (C.le a ha)]
  have hval : restrict (C.le a ha) ((π.app U.1).hom a) ^ (d - d₁) * restrict (C.le a ha) σ =
      ((restrict (C.le a ha)).comp (π.app U.1).hom) r := by
    rw [RingHom.comp_apply, hres a ha]
  beta_reduce
  rw [hval]
  exact Ideal.mem_map_of_mem _ hrmem
end Desingularization.FunctorialResolution.CartierPullback
