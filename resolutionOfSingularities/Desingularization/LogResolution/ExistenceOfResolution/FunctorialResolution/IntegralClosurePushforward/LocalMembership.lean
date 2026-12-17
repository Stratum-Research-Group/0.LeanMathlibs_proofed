import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.MonicReesPolynomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IntegralClosureIdealComparison
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.LocalMembership
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.appLE_mem_pow_map_of_mem_pushforward {W N : Scheme.{u}} (g : W ⟶ N) [QuasiCompact g] (L : N.IdealSheafData) (d : ℕ)
    (V : N.affineOpens) {x : Γ(N, V.1)} (hx : x ∈ (((L.comap g) ^ d).map g).ideal V)
    (U : W.affineOpens) (e : U.1 ≤ g ⁻¹ᵁ V.1) :
    (g.appLE V.1 U.1 e).hom x ∈ (L.ideal V).map (g.appLE V.1 U.1 e).hom ^ d := by
  set M := (L.comap g) ^ d with hM
  have h1 : (M.subschemeι.app (g ⁻¹ᵁ V.1)).hom ((g.app V.1).hom x) = 0 := by
    rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker, Scheme.Hom.comp_app] at hx
    exact hx
  have h2 : (M.subschemeι.app U.1).hom ((g.appLE V.1 U.1 e).hom x) = 0 := by
    have hn := congrArg (fun φ => φ.hom ((g.app V.1).hom x)) (M.subschemeι.naturality (homOfLE e).op)
    simp only [CommRingCat.comp_apply] at hn
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, hn, h1, map_zero]
  have h3 : (g.appLE V.1 U.1 e).hom x ∈ M.ideal U := by
    rw [← Scheme.IdealSheafData.ker_subschemeι_app]
    exact h2
  rwa [hM, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE L g V U e] at h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.map_germ_le_maximalIdeal_of_mem_support {W N : Scheme.{u}} (g : W ⟶ N) (L : N.IdealSheafData) (V : N.affineOpens)
    (U : W.Opens) (e : U ≤ g ⁻¹ᵁ V.1) (w : W) (hw : w ∈ U) (hy : g w ∈ L.support) :
    (L.ideal V).map ((W.presheaf.germ U w hw).hom.comp (g.appLE V.1 U e).hom) ≤
      IsLocalRing.maximalIdeal (W.presheaf.stalk w) := by
  rw [Ideal.map_le_iff_le_comap]
  intro l hl
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.comp_apply,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.germ_appLE]
  intro hu
  have hyV : g w ∈ V.1 := e hw
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem hyV).1 hy
  rw [Scheme.mem_zeroLocus_iff] at h1
  apply h1 l hl
  rw [Scheme.mem_basicOpen _ _ _ hyV]
  exact (isUnit_map_iff _ _).1 hu

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.LocalMembership
