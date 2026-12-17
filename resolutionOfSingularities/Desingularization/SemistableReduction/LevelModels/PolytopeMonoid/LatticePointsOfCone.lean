import Mathlib

open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

def weightedDifferenceMap {r J : ℕ} (w : Fin J → Fin r → ℤ) : (Fin r ⊕ Fin r ⊕ Fin J → ℕ) →+ (Fin J → ℤ) where
  toFun z := fun j => ∑ i, w j i * ((z (Sum.inl i) : ℤ) - z (Sum.inr (Sum.inl i)))
  map_zero' := by funext j; simp
  map_add' x y := by
    funext j; simp only [Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring

def extraCoordinateMap {r J : ℕ} : (Fin r ⊕ Fin r ⊕ Fin J → ℕ) →+ (Fin J → ℤ) where
  toFun z := fun j => (z (Sum.inr (Sum.inr j)) : ℤ)
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp

def differenceMap {r J : ℕ} : (Fin r ⊕ Fin r ⊕ Fin J → ℕ) →+ (Fin r → ℤ) where
  toFun z := fun i => (z (Sum.inl i) : ℤ) - z (Sum.inr (Sum.inl i))
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp only [Pi.add_apply, Nat.cast_add]; ring

theorem gordan_cone_lattice_points_fg {r J : ℕ} (w : Fin J → Fin r → ℤ) :
    ∃ G : Finset (Fin r → ℤ), (∀ g ∈ G, ∀ j, 0 ≤ ∑ i, w j i * g i) ∧
      ∀ a : Fin r → ℤ, (∀ j, 0 ≤ ∑ i, w j i * a i) → ∃ n : (Fin r → ℤ) → ℕ, ∑ g ∈ G, n g • g = a := by
  classical
  have hE := AddSubmonoid.fg_eqLocusM (weightedDifferenceMap w) (extraCoordinateMap (r := r) (J := J))
  obtain ⟨G, hG, -⟩ := (hE.map (differenceMap (r := r) (J := J))).exists_minimal_closure_eq
  refine ⟨G, fun g hg j => ?_, fun a ha => ?_⟩
  · have hgD : g ∈ ((weightedDifferenceMap w).eqLocusM extraCoordinateMap).map differenceMap := hG ▸ AddSubmonoid.subset_closure hg
    obtain ⟨z, hz, rfl⟩ := AddSubmonoid.mem_map.1 hgD
    have hj := congrFun (hz : weightedDifferenceMap w z = extraCoordinateMap z) j
    simp only [weightedDifferenceMap, extraCoordinateMap, differenceMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hj ⊢
    rw [hj]; exact Nat.cast_nonneg _
  · let z : Fin r ⊕ Fin r ⊕ Fin J → ℕ := fun x => match x with
      | Sum.inl i => (a i).toNat
      | Sum.inr (Sum.inl i) => (-a i).toNat
      | Sum.inr (Sum.inr j) => (∑ i, w j i * a i).toNat
    have hz : weightedDifferenceMap w z = extraCoordinateMap z := by
      funext j
      simp only [weightedDifferenceMap, extraCoordinateMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, z, Int.toNat_sub_toNat_neg]
      rw [Int.toNat_of_nonneg (ha j)]
    have hza : differenceMap z = a := by
      funext i
      simp only [differenceMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, z, Int.toNat_sub_toNat_neg]
    have haD : a ∈ AddSubmonoid.closure (G : Set (Fin r → ℤ)) := by
      rw [hG]; exact AddSubmonoid.mem_map.2 ⟨z, hz, hza⟩
    obtain ⟨n, -, hn⟩ := AddSubmonoid.mem_closure_finset.1 haD
    exact ⟨n, hn⟩

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
