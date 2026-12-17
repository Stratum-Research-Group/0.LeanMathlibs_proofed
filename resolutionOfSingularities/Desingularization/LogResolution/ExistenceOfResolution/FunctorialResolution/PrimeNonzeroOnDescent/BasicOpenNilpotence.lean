import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.StalkConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.BasicOpenNilpotence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.isNilpotent_of_basicOpen_eq_bot {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) (s : Γ(X, V))
    (h : X.basicOpen s = ⊥) : IsNilpotent s := by
  rw [← PrimeSpectrum.basicOpen_eq_bot_iff, ← hV.fromSpec_preimage_basicOpen, h]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.mem_basicOpen_pow {X : Scheme.{u}} {V : X.Opens} (g : Γ(X, V)) (n : ℕ) (x : X)
    (hx : x ∈ X.basicOpen g) : x ∈ X.basicOpen (g ^ n) := by
  have hxV : x ∈ V := X.basicOpen_le g hx
  rw [Scheme.mem_basicOpen X (g ^ n) x hxV, map_pow]
  exact ((Scheme.mem_basicOpen X g x hxV).mp hx).pow n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.exists_mem_basicOpen_of_saturated {Y : Scheme.{u}} (I : Y.IdealSheafData) (t : Γ(Y, ⊤))
    (hsat : ∀ (W : Y.affineOpens) (g : Γ(Y, W.1)) (k : ℕ),
      (Y.presheaf.map (homOfLE le_top).op t) ^ k * g ∈ I.ideal W → g ∈ I.ideal W)
    (U : I.subscheme.Opens) (x : I.subscheme) (hx : x ∈ U) :
    ∃ z ∈ U, z ∈ I.subscheme.basicOpen (I.subschemeι.appTop t) := by
  by_contra hno
  push Not at hno
  obtain ⟨W, hW, hxW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (I.subschemeι.base x))
  let W' : Y.affineOpens := ⟨W, hW⟩
  have hV : IsAffineOpen (I.subschemeι ⁻¹ᵁ W'.1) := by
    exact hW.preimage I.subschemeι
  have hxV : x ∈ I.subschemeι ⁻¹ᵁ W'.1 := hxW
  obtain ⟨g, hgU, hxg⟩ := hV.exists_basicOpen_le (V := U) ⟨x, hx⟩ hxV
  obtain ⟨g0, rfl⟩ := I.subschemeι_app_surjective W' g
  have htV : I.subschemeι.app W'.1 (Y.presheaf.map (homOfLE (le_top : W'.1 ≤ ⊤)).op t) =
      I.subscheme.presheaf.map (homOfLE le_top).op (I.subschemeι.appTop t) := by
    have h := congrArg (fun f => f t)
      (congrArg CommRingCat.Hom.hom (I.subschemeι.naturality (homOfLE (le_top : W'.1 ≤ ⊤)).op))
    exact h
  have hbot : I.subscheme.basicOpen
      (I.subschemeι.app W'.1 (Y.presheaf.map (homOfLE (le_top : W'.1 ≤ ⊤)).op t * g0)) = ⊥ := by
    rw [map_mul, Scheme.basicOpen_mul, htV, Scheme.basicOpen_res]
    refine eq_bot_iff.mpr fun z hz => ?_
    exact hno z (hgU hz.2) hz.1.2
  obtain ⟨n, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.isNilpotent_of_basicOpen_eq_bot hV _ hbot
  rw [← map_pow] at hn
  have hmem : (Y.presheaf.map (homOfLE (le_top : W'.1 ≤ ⊤)).op t * g0) ^ n ∈ I.ideal W' := by
    rw [← I.ker_subschemeι_app W']; exact hn
  rw [mul_pow] at hmem
  have hg0 : g0 ^ n ∈ I.ideal W' := hsat W' _ n hmem
  have hz : I.subschemeι.app W'.1 (g0 ^ n) = 0 := by
    rw [← I.ker_subschemeι_app W'] at hg0; exact hg0
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.mem_basicOpen_pow _ n x hxg
  rw [← map_pow, hz, Scheme.basicOpen_zero] at h2
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.BasicOpenNilpotence
