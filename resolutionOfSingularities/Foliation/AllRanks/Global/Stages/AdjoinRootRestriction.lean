import Foliation.AllRanks.Global.Stages.UnitRootExtensionDatumHolds

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

variable {M M' : Type*} [CommRing M] [CommRing M']

theorem eval₂_adjoinedRoot_map_eq_zero (π : M →+* M') (n : ℕ) (F : M) :
    (X ^ n - Polynomial.C F : M[X]).eval₂ ((algebraMap M' (RootAdjoinedRing n (π F))).comp π) (adjoinedRoot n (π F)) = 0 := by
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, Foliation.AllRanks.Global.Stages.adjoinedRoot_pow, sub_self]

def adjoinNthRootMap (π : M →+* M') (n : ℕ) (F : M) : RootAdjoinedRing n F →+* RootAdjoinedRing n (π F) :=
  AdjoinRoot.lift _ _ (eval₂_adjoinedRoot_map_eq_zero π n F)

theorem adjoinNthRootMap_adjoinedRoot (π : M →+* M') (n : ℕ) (F : M) : adjoinNthRootMap π n F (adjoinedRoot n F) = adjoinedRoot n (π F) :=
  AdjoinRoot.lift_root _

theorem adjoinNthRootMap_algebraMap (π : M →+* M') (n : ℕ) (F : M) (f : M) :
    adjoinNthRootMap π n F (algebraMap M (RootAdjoinedRing n F) f) = algebraMap M' (RootAdjoinedRing n (π F)) (π f) :=
  AdjoinRoot.lift_of _

theorem adjoinNthRootMap_mk (π : M →+* M') (n : ℕ) (F : M) (p : M[X]) :
    adjoinNthRootMap π n F (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.map π) := by
  rw [adjoinNthRootMap, AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_map]

theorem adjoinNthRootMap_surjective_and_ker_eq_span (π : M →+* M') (x : M) (hsurj : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {x}) (n : ℕ) (F : M) :
    Function.Surjective (adjoinNthRootMap π n F) ∧
      RingHom.ker (adjoinNthRootMap π n F) = Ideal.span {algebraMap M (RootAdjoinedRing n F) x} := by
  constructor
  · intro m'
    obtain ⟨p', rfl⟩ := AdjoinRoot.mk_surjective m'
    obtain ⟨p, rfl⟩ := Polynomial.map_surjective π hsurj p'
    exact ⟨_, adjoinNthRootMap_mk π n F p⟩
  · apply le_antisymm
    · intro m hm
      rw [RingHom.mem_ker] at hm
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective m
      rw [adjoinNthRootMap_mk, AdjoinRoot.mk_eq_zero] at hm
      obtain ⟨q', hq'⟩ := hm
      obtain ⟨q, rfl⟩ := Polynomial.map_surjective π hsurj q'
      have hmap : (p - (X ^ n - Polynomial.C F) * q).map π = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hq', Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, sub_self]
      have hmem : p - (X ^ n - Polynomial.C F) * q ∈ Ideal.span {(Polynomial.C x : M[X])} := by
        have h1 : p - (X ^ n - Polynomial.C F) * q ∈ RingHom.ker (Polynomial.mapRingHom π) := hmap
        rw [Polynomial.ker_mapRingHom, hker, Ideal.map_span, Set.image_singleton] at h1
        exact h1
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hmem
      have e : p = w * Polynomial.C x + (X ^ n - Polynomial.C F) * q := by rw [hw]; ring
      rw [e, _root_.map_add, _root_.map_mul, _root_.map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, AdjoinRoot.mk_C]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show adjoinNthRootMap π n F (algebraMap M (RootAdjoinedRing n F) x) = 0
      rw [adjoinNthRootMap_algebraMap]
      have : π x = 0 := by
        rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
      rw [this, _root_.map_zero]

end Foliation.AllRanks.Global.Stages

end
