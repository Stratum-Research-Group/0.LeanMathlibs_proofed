import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem exists_sub_mem_map_maximalIdeal_pow (N : ℕ) (x : LocalCompletion A) :
    ∃ a : A, x - algebraMap A (LocalCompletion A) a ∈ ((maximalIdeal A) ^ N).map (algebraMap A (LocalCompletion A)) := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (maximalIdeal A) A N x)
  refine ⟨a, ?_⟩
  have hker : x - algebraMap A (LocalCompletion A) a ∈
      (AdicCompletion.eval (maximalIdeal A) A N).ker := by
    rw [LinearMap.mem_ker, map_sub, ← ha, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]
    simp
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
    Ideal.smul_top_eq_map] at hker
  exact hker

theorem map_comap_eq_of_dense {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (K₀ : Ideal R)
    (I : Ideal T) (hK : K₀.map f ≤ I) (hd : ∀ t, ∃ r, t - f r ∈ K₀.map f) :
    (I.comap f).map f = I := by
  refine le_antisymm Ideal.map_comap_le ?_
  have hK' : K₀.map f ≤ (I.comap f).map f := by
    apply Ideal.map_mono
    rw [← Ideal.map_le_iff_le_comap]
    exact hK
  intro t ht
  obtain ⟨r, hr⟩ := hd t
  have hrI : f r ∈ I := by
    have := I.sub_mem ht (hK hr)
    rwa [sub_sub_cancel] at this
  have ht' : t = f r + (t - f r) := by abel
  rw [ht']
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ (show r ∈ I.comap f from hrI)) (hK' hr)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion
