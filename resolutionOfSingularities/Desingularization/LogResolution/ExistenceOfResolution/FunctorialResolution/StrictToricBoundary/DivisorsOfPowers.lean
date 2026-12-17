import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.AssociatedDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DivisibilityAtHeightOnePrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.MinimalPrimesOfHeightOne
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.SmoothPreservesNormalPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothStalkMaps.StalkMapDivisibility
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.NormalStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.DivisorsOfPowers
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.associated_of_dvd_dvd_of_localRing {R : Type*} [CommRing R] [IsLocalRing R] {b b' : R} (h1 : b' ∣ b) (h2 : b ∣ b') :
    Associated b b' := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨s, hs⟩ := h2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (s * r) with hu | hu
  · have hsu : IsUnit s := isUnit_of_mul_isUnit_left hu
    exact ⟨hsu.unit, hs.symm⟩
  · have hb : b = 0 := by
      have h0 : b * (1 - s * r) = 0 := by
        rw [mul_sub, mul_one, ← mul_assoc, ← hs, ← hr, sub_self]
      exact (hu.mul_left_eq_zero).1 h0
    have hb' : b' = 0 := by rw [hs, hb, zero_mul]
    rw [hb, hb']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.isUnit_of_mem_divisorsOfPowers_unit {R : Type*} [CommRing R] {a u : R} (hu : IsUnit u) (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid u) : IsUnit a := by
  obtain ⟨n, hn⟩ := ha
  exact isUnit_of_dvd_unit hn (hu.pow n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.strict_toric_boundary (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricStrataNormal.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.StrictBoundaryPullback.{u} p := by
  intro V V' _ _ f f' g hsm hv hG hG' y
  have hφ : ∃ w : (V'.presheaf.stalk y)ˣ,
      (g.stalkMap y).hom (V.presheaf.germ ⊤ (g.base y) trivial f) = w * V'.presheaf.germ ⊤ y trivial f' := by
    obtain ⟨v, hvu, hvf⟩ := hv
    refine ⟨(hvu.map (V'.presheaf.germ ⊤ y trivial).hom).unit, ?_⟩
    change (g.stalkMap y) (V.presheaf.germ ⊤ (g.base y) trivial f) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothStalkMaps.stalkMap_germ_top, hvf, map_mul]
    rfl
  refine ⟨?_, fun b b' h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.associated_of_dvd_dvd_of_localRing
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothStalkMaps.dvd_of_associated_stalkMap_of_smooth g hsm y b b' h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothStalkMaps.dvd_of_associated_stalkMap_of_smooth g hsm y b' b h.symm)⟩
  intro a ha
  by_cases hu : IsUnit (V.presheaf.germ ⊤ (g.base y) trivial f)
  · obtain ⟨w, hw⟩ := hφ
    have hu' : IsUnit (V'.presheaf.germ ⊤ y trivial f') := by
      have h1 : IsUnit ((g.stalkMap y).hom (V.presheaf.germ ⊤ (g.base y) trivial f)) := hu.map _
      rw [hw] at h1
      exact isUnit_of_mul_isUnit_right h1
    have hau := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.isUnit_of_mem_divisorsOfPowers_unit hu' ha
    refine ⟨1, ⟨0, by simp⟩, hau.unit, ?_⟩
    simp
  · obtain ⟨hD, hIC, hF0, hstr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.stalk_normal_and_boundary_normal p hA hT f (g.base y) (hG.2 _ hu)
    have hu' : ¬ IsUnit (V'.presheaf.germ ⊤ y trivial f') := by
      intro h'
      obtain ⟨w, hw⟩ := hφ
      have h1 : IsUnit ((g.stalkMap y).hom (V.presheaf.germ ⊤ (g.base y) trivial f)) := by
        rw [hw]; exact w.isUnit.mul h'
      exact hu ((isUnit_map_iff (g.stalkMap y).hom _).1 h1)
    obtain ⟨hD', hIC', -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.stalk_normal_and_boundary_normal p hA hT f' y (hG'.2 _ hu')
    obtain ⟨n, hnd⟩ := ha
    have hsm' := hsm
    algebraize [(g.stalkMap y).hom]
    have : Module.FaithfullyFlat (V.presheaf.stalk (g.base y)) (V'.presheaf.stalk y) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap g y) (g.toLRSHom.prop y)
    set F := V.presheaf.germ ⊤ (g.base y) trivial f with hF
    have hmap : ∀ q ∈ (Ideal.span {F}).minimalPrimes,
        (q.map (algebraMap (V.presheaf.stalk (g.base y)) (V'.presheaf.stalk y))).IsPrime := by
      intro q hq
      have := hq.isPrime
      obtain ⟨h0, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.ne_bot_and_height_le_one_of_mem_minimalPrimes hF0 hq
      have hq1 : q.height = 1 := by
        refine le_antisymm h1 ?_
        rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]; exact h0
      have hnorm := hstr q this hq1 (hq.1.2 (Ideal.mem_span_singleton_self F))
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.smooth_preserves_normal_primes V V' g hsm y q this hnorm
    have hdvd : a ∣ algebraMap (V.presheaf.stalk (g.base y)) (V'.presheaf.stalk y) F ^ n := by
      obtain ⟨w, hw⟩ := hφ
      refine hnd.trans (pow_dvd_pow_of_dvd ⟨(w : V'.presheaf.stalk y), ?_⟩ n)
      change (g.stalkMap y).hom F = _
      rw [hw, mul_comm]
    obtain ⟨m, hm, hass⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_associated_divisor_of_dvd_pow _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.dvd_of_dvd_at_height_one_primes hF0 hmap hdvd
    obtain ⟨u, hu⟩ := hass
    refine ⟨m, ⟨n, hm⟩, u⁻¹, ?_⟩
    change _ = _ * (algebraMap (V.presheaf.stalk (g.base y)) (V'.presheaf.stalk y)) m
    rw [← hu, mul_comm a, ← mul_assoc, Units.inv_mul, one_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.DivisorsOfPowers
