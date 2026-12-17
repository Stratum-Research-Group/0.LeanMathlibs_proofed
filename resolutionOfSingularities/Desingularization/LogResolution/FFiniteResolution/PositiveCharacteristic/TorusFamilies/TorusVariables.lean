import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EmbDomainRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def cubeTorusVarEquiv {ι : Type} {j j' n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (hN' : n' = j') : Fin n' ≃ Fin j ⊕ ι :=
  (finCongr hN').trans σ

def baseVarEmbedding {ι : Type} {j j' n n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (hN : n = j) (hN' : n' = j') : Fin n ↪ Fin n' :=
  ⟨fun b => (cubeTorusVarEquiv σ hN').symm (Sum.inl (finCongr hN b)),
    (cubeTorusVarEquiv σ hN').symm.injective.comp (Sum.inl_injective.comp (finCongr hN).injective)⟩

theorem baseVarEmbedding_apply {ι : Type} {j j' n n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (hN : n = j) (hN' : n' = j') (b : Fin n) :
    baseVarEmbedding σ hN hN' b = (cubeTorusVarEquiv σ hN').symm (Sum.inl (finCongr hN b)) := rfl

theorem prod_one_add_X_pow_cast_eq_mul {R : Type*} [CommRing R] {ι : Type} [Fintype ι] {j j' n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)
    (hN' : n' = j') (H : Fin j ⊕ ι → ℕ) :
    ∏ b : Fin n', (1 + X b : MvPowerSeries (Fin n') R) ^ H (σ (Fin.cast hN' b)) =
      (∏ m : Fin j, (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inl m))) ^ H (Sum.inl m)) *
        ∏ a : ι, (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) ^ H (Sum.inr a) := by
  rw [← Fintype.prod_sum_type (fun s => (1 + X ((cubeTorusVarEquiv σ hN').symm s) : MvPowerSeries (Fin n') R) ^ H s)]
  refine Fintype.prod_equiv (cubeTorusVarEquiv σ hN') _ _ (fun b => ?_)
  rw [Equiv.symm_apply_apply]
  rfl

theorem rename_baseVarEmbedding_prod_one_add_X_pow {R : Type*} [CommRing R] {ι : Type} {j j' n n' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)
    (hN : n = j) (hN' : n' = j') (F : Fin j → ℕ) :
    rename (baseVarEmbedding σ hN hN') (∏ b : Fin n, (1 + X b : MvPowerSeries (Fin n) R) ^ F (Fin.cast hN b)) =
      ∏ m : Fin j, (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inl m))) ^ F m := by
  rw [map_prod]
  refine Fintype.prod_equiv (finCongr hN) _ _ (fun b => ?_)
  rw [map_pow, map_add, map_one, rename_X, baseVarEmbedding_apply]
  rfl

theorem map_prod_one_add_X_pow {σ : Type} [Fintype σ] (i : K →ₐ[k] K') (F : σ → ℕ) :
    MvPowerSeries.map (i : K →+* K') (∏ b, (1 + X b : MvPowerSeries σ K) ^ F b) = ∏ b, (1 + X b) ^ F b := by
  simp [map_prod, map_pow, map_add, map_one, map_X]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
