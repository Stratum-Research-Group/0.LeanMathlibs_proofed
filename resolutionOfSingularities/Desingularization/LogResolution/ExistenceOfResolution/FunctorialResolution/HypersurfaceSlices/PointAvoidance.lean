import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.PointAvoidance
open AlgebraicGeometry CategoryTheory Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.natDegree_le_of_common_root {F k : Type*} [Field F] [Field k] (φ : F →+* k) (r : k) (g q : ℤ[X])
    (hg : g.Monic) (hq : q.Monic) (hirr : Irreducible (g.map (Int.castRingHom F)))
    (hgr : g.eval₂ (Int.castRingHom k) r = 0) (hqr : q.eval₂ (Int.castRingHom k) r = 0) :
    g.natDegree ≤ q.natDegree := by
  let _ := φ.toAlgebra
  have hc : (algebraMap F k).comp (Int.castRingHom F) = Int.castRingHom k :=
    RingHom.ext_int _ _
  have hG : aeval r (g.map (Int.castRingHom F)) = 0 := by
    rw [aeval_def, eval₂_map, hc, hgr]
  have hQ : aeval r (q.map (Int.castRingHom F)) = 0 := by
    rw [aeval_def, eval₂_map, hc, hqr]
  have hm := minpoly.eq_of_irreducible_of_monic hirr hG (hg.map _)
  have hd := minpoly.dvd F r hQ
  rw [← hm] at hd
  have hle := natDegree_le_of_dvd hd (hq.map _).ne_zero
  rwa [hg.natDegree_map, hq.natDegree_map] at hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.natDegree_le_natDegree_minpoly {k : Type*} [Field k] (r : k) (g : ℤ[X]) (hg : g.Monic)
    (hQ : Irreducible (g.map (Int.castRingHom ℚ)))
    (hL : ∀ ℓ : ℕ, ℓ.Prime → CharP k ℓ → Irreducible (g.map (Int.castRingHom (ZMod ℓ))))
    (h0 : g.eval₂ (Int.castRingHom k) r = 0) : g.natDegree ≤ (minpoly ℤ r).natDegree := by
  have hint : IsIntegral ℤ r := ⟨g, hg, by rwa [algebraMap_int_eq]⟩
  have hqr : (minpoly ℤ r).eval₂ (Int.castRingHom k) r = 0 := by
    have ha := minpoly.aeval ℤ r
    rwa [aeval_def, algebraMap_int_eq] at ha
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hz
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.natDegree_le_of_common_root (ZMod.castHom (dvd_refl _) k) r g _ hg
      (minpoly.monic hint) (hL _ hp (ringChar.charP k)) h0 hqr
  · have : CharP k 0 := ringChar.eq_iff.mp hz
    have := CharP.charP_to_charZero k
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.natDegree_le_of_common_root (Rat.castHom k) r g _ hg (minpoly.monic hint) hQ h0 hqr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.slice_avoids_point : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceAvoidsPoint.{u} := by
  intro Y x w
  set ψ : Γ(Y, ⊤) →+* Y.residueField w :=
    (Y.presheaf.germ ⊤ w trivial ≫ Y.residue w).hom with hψ
  refine ⟨(minpoly ℤ (ψ x)).natDegree, fun g hg hN hQ hL => ?_⟩
  rw [Scheme.mem_basicOpen_top]
  by_contra hu
  have h0 : g.eval₂ (Int.castRingHom _) (ψ x) = 0 := by
    have h1 : ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial x g) = 0 := by
      by_contra h
      exact hu ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 h)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial, hom_eval₂, RingHom.ext_int (ψ.comp (Int.castRingHom _)) (Int.castRingHom _)] at h1
    exact h1
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.natDegree_le_natDegree_minpoly (ψ x) g hg hQ hL h0
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.PointAvoidance
