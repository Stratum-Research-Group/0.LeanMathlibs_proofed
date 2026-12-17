import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace ProjCastAdd

def projCastAdd (r₁ b : ℕ) : (Fin (r₁ + b) → ℤ) →+ (Fin r₁ → ℤ) where
  toFun t i := t (Fin.castAdd b i)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma projCastAdd_apply {r₁ b : ℕ} (t : Fin (r₁ + b) → ℤ) (i : Fin r₁) :
    projCastAdd r₁ b t i = t (Fin.castAdd b i) := rfl

lemma sum_sum_filter_nsmul_eq_sum_nsmul {ι κ M : Type*} [DecidableEq κ] [AddCommMonoid M] {s : Finset ι} {t : Finset κ}
    {g : ι → κ} (h : ∀ i ∈ s, g i ∈ t) (c : ι → ℕ) (x : κ → M) :
    ∑ j ∈ t, (∑ i ∈ s with g i = j, c i) • x j = ∑ i ∈ s, c i • x (g i) := by
  calc
    _ = ∑ j ∈ t, ∑ i ∈ s with g i = j, c i • x (g i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to h _

end ProjCastAdd

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ProjCastAdd in
theorem saturationAddProdSplit : SaturationAddProdSplit := by
  classical
  intro r₁ b Q Q₁ T hQ hT q
  have hproj : (T.image (fun t i => t (Fin.castAdd b i))) = T.image (projCastAdd r₁ b) := rfl
  rw [hproj]
  constructor
  · rintro ⟨n, hn, a, ha, c, h⟩
    have ha' := (hQ a).1 ha
    refine ⟨⟨n, hn, projCastAdd r₁ b a, ha'.1, fun s => ∑ t ∈ T with projCastAdd r₁ b t = s, c t, ?_⟩, ?_⟩
    · have h1 := congrArg (projCastAdd r₁ b) h
      rw [map_add, map_sum, map_nsmul] at h1
      simp only [map_nsmul] at h1
      show n • projCastAdd r₁ b q = projCastAdd r₁ b a +
        ∑ s ∈ T.image (projCastAdd r₁ b), (∑ t ∈ T with projCastAdd r₁ b t = s, c t) • id s
      rw [sum_sum_filter_nsmul_eq_sum_nsmul (fun t ht => Finset.mem_image_of_mem _ ht) c id]
      exact h1
    · intro j
      have h2 := congrFun h (Fin.natAdd r₁ j)
      simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, nsmul_eq_mul] at h2
      rw [Finset.sum_eq_zero (fun t ht => by simp [hT t ht j])] at h2
      have := ha'.2 j
      by_contra hneg
      replace hneg := lt_of_not_ge hneg
      have : (n : ℤ) * q (Fin.natAdd r₁ j) < 0 :=
        mul_neg_of_pos_of_neg (by exact_mod_cast hn) hneg
      omega
  · rintro ⟨⟨n, hn, a₁, ha₁, c', h⟩, hq2⟩
    have h' : n • projCastAdd r₁ b q = a₁ + ∑ s ∈ T.image (projCastAdd r₁ b), c' s • s := h
    have hsec : ∀ s ∈ T.image (projCastAdd r₁ b), ∃ t ∈ T, projCastAdd r₁ b t = s := fun s hs => by
      simpa using Finset.mem_image.1 hs
    let g : (Fin r₁ → ℤ) → (Fin (r₁ + b) → ℤ) := fun s =>
      if hs : s ∈ T.image (projCastAdd r₁ b) then (hsec s hs).choose else 0
    have hgT : ∀ s ∈ T.image (projCastAdd r₁ b), g s ∈ T := fun s hs => by
      simp only [g, dif_pos hs]; exact (hsec s hs).choose_spec.1
    have hgp : ∀ s ∈ T.image (projCastAdd r₁ b), projCastAdd r₁ b (g s) = s := fun s hs => by
      simp only [g, dif_pos hs]; exact (hsec s hs).choose_spec.2
    let c : (Fin (r₁ + b) → ℤ) → ℕ := fun t => ∑ s ∈ T.image (projCastAdd r₁ b) with g s = t, c' s
    have hsum : ∑ t ∈ T, c t • t = ∑ s ∈ T.image (projCastAdd r₁ b), c' s • g s :=
      sum_sum_filter_nsmul_eq_sum_nsmul hgT c' id
    refine ⟨n, hn, n • q - ∑ t ∈ T, c t • t, ?_, c, by abel⟩
    rw [hQ]
    constructor
    · have e : projCastAdd r₁ b (n • q - ∑ t ∈ T, c t • t) = a₁ := by
        rw [map_sub, map_nsmul, hsum, map_sum]
        simp only [map_nsmul]
        rw [Finset.sum_congr rfl (fun s hs => by rw [hgp s hs])]
        rw [h']; abel
      have e' : (fun i => (n • q - ∑ t ∈ T, c t • t) (Fin.castAdd b i)) = a₁ := e
      rw [e']; exact ha₁
    · intro j
      rw [hsum]
      simp only [Pi.sub_apply, Finset.sum_apply, nsmul_eq_mul]
      rw [Finset.sum_eq_zero (fun s hs => by simp [hT _ (hgT s hs) j])]
      have := hq2 j
      have : (0 : ℤ) ≤ (n : ℤ) * q (Fin.natAdd r₁ j) := mul_nonneg (by positivity) this
      simpa using this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
