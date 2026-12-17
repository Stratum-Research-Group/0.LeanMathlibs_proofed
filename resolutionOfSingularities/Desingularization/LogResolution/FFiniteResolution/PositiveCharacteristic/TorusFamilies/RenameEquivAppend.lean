import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WordAppendVariables
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_equivMapDomain_renameEquiv {σ σ' : Type} (e : σ ≃ σ') (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff (Finsupp.equivMapDomain e d) (renameEquiv K e F) = coeff d F := by
  have h : Finsupp.equivMapDomain e d = Finsupp.embDomain e.toEmbedding d := by
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]; rfl
  rw [h]
  exact coeff_embDomain_rename e.toEmbedding F d

theorem coeff_renameEquiv {σ σ' : Type} (e : σ ≃ σ') (F : MvPowerSeries σ K) (d : σ' →₀ ℕ) :
    coeff d (renameEquiv K e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  conv_lhs => rw [show d = Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm d) by
    ext a; simp [Finsupp.equivMapDomain_apply]]
  exact coeff_equivMapDomain_renameEquiv e F _

theorem wordExpansion_append_singleton (p : LocalPresentation k K) (l : List (LocalPresentation k K)) (x : K) :
    (wordExpansion (l ++ [p])).τ x = renameEquiv K (wordAppendVarsEquiv p l).symm (compExpansion (wordExpansion l).τ p.τ x) := by
  ext d
  rw [coeff_renameEquiv, ← coeff_wordExpansion_append_singleton p l x]
  rw [show Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm (Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm.symm d) = d by
    ext a; simp [Finsupp.equivMapDomain_apply]]

section
variable {σ σ' : Type} (e : σ ≃ σ') {z : Subalgebra k K}

theorem hasCoeffsIn_renameEquiv {F : MvPowerSeries σ K} (h : HasCoeffsIn z F) : HasCoeffsIn z (renameEquiv K e F) := fun d => by
  rw [coeff_renameEquiv]; exact h _

theorem hasUnitCoeff_renameEquiv {F : MvPowerSeries σ K} (h : HasUnitCoeff z F) : HasUnitCoeff z (renameEquiv K e F) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨Finsupp.equivMapDomain e d, by rw [coeff_equivMapDomain_renameEquiv]; exact hd⟩

theorem homogenizedSum_renameEquiv {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) :
    homogenizedSum q D (fun i => renameEquiv K e (F i)) (fun i => renameEquiv K e (G i)) = renameEquiv K e (homogenizedSum q D F G) := by
  have hC : ∀ c : K, renameEquiv K e (C c : MvPowerSeries σ K) = C c := fun c => by
    rw [MvPowerSeries.c_eq_algebraMap, AlgEquiv.commutes, ← MvPowerSeries.c_eq_algebraMap]
  unfold homogenizedSum
  simp only [map_sum, map_mul, map_prod, map_pow, hC]

theorem ratiosAlgIndependent_renameEquiv {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (h : RatiosAlgIndependent z F G) :
    RatiosAlgIndependent z (fun i => renameEquiv K e (F i)) (fun i => renameEquiv K e (G i)) := by
  refine ⟨fun i => ⟨hasCoeffsIn_renameEquiv e (h.1 i).1, hasCoeffsIn_renameEquiv e (h.1 i).2.1, hasUnitCoeff_renameEquiv e (h.1 i).2.2⟩, ?_⟩
  intro D q hq hu hdeg
  rw [homogenizedSum_renameEquiv]
  exact hasUnitCoeff_renameEquiv e (h.2 D q hq hu hdeg)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
