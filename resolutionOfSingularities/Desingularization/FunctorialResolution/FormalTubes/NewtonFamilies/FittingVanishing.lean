import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Conditions
import Desingularization.FunctorialResolution.FormalTubes.RowMinors
import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
open Polynomial TensorProduct

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes

theorem fittingIdeal_field_pred_finrank_eq_bot {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : ℕ) (hD : 1 ≤ D) (hV : Module.finrank K V = D) : fittingIdeal K V (D - 1) = ⊥ := by
  unfold fittingIdeal
  refine le_bot_iff.mp (iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_)
  rw [Ideal.span_le]
  rintro x ⟨r, c, hr, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  classical
  let L : (Fin n → K) →ₗ[K] V := Fintype.linearCombination K m
  have hrange : LinearMap.range L = ⊤ := by
    rw [Fintype.range_linearCombination]; exact hm
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, hV, Module.finrank_fin_fun] at hdim
  let v : Fin (n - (D - 1)) → LinearMap.ker L := fun a =>
    ⟨r a, by rw [LinearMap.mem_ker, Fintype.linearCombination_apply]; exact hr a⟩
  have hnot : ¬ LinearIndependent K v := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hg' : ∑ a, g a • r a = 0 := by
    have := congrArg Subtype.val hg
    simpa [v] using this
  apply (Matrix.exists_vecMul_eq_zero_iff).mp
  refine ⟨g, fun h => hi (by simp [h]), ?_⟩
  funext b
  have := congrFun hg' (c b)
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this

private theorem fittingIdeal_le_of_linearEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (j : ℕ) : fittingIdeal R M j ≤ fittingIdeal R N j := by
  unfold fittingIdeal
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  have hm' : Submodule.span R (Set.range (e ∘ m)) = ⊤ := by
    rw [Set.range_comp, ← LinearEquiv.coe_coe, Submodule.span_image, hm, Submodule.map_top, LinearEquiv.range]
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le (e ∘ m) (le_iSup_of_le hm' le_rfl)))
  apply Ideal.span_mono
  rintro x ⟨r, c, hr, rfl⟩
  refine ⟨r, c, fun a => ?_, rfl⟩
  simp only [Function.comp_apply, ← map_smul, ← map_sum, hr a, map_zero]

private theorem fittingIdeal_eq_of_linearEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (j : ℕ) : fittingIdeal R M j = fittingIdeal R N j :=
  le_antisymm (fittingIdeal_le_of_linearEquiv e j) (fittingIdeal_le_of_linearEquiv e.symm j)

theorem fittingIdeal_below_rank_eq_bot : FittingIdealBelowRankVanishes.{u} := by
  intro k B _ _ _ F hF
  obtain ⟨t, d, e, hred, ht, hft, hsm, hrank, hfit⟩ := F
  dsimp only at hF ⊢
  letI : Algebra k[X] B := polynomialAlgebraOf t
  have hinj : Function.Injective (algebraMap B (Localization.Away t)) :=
    IsLocalization.injective (M := Submonoid.powers t) _ ((Submonoid.powers_le).mpr ht)
  apply (Ideal.map_eq_bot_iff_of_injective hinj).mp
  haveI : Algebra.FormallyEtale B (Localization.Away t) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers t)
  rw [← fittingIdeal_baseChange B (Localization.Away t) Ω[B⁄k[X]] (d - 1) inferInstance,
    fittingIdeal_eq_of_linearEquiv
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k[X] B (Localization.Away t)) (d - 1)]
  haveI : IsReduced (Localization.Away t) := inferInstance
  rw [eq_bot_iff]
  intro x hx
  have hnil : x ∈ nilradical (Localization.Away t) := by
    rw [nilradical_eq_sInf, Submodule.mem_sInf]
    intro (p : Ideal (Localization.Away t)) hp
    haveI : p.IsPrime := hp
    have hbc := fittingIdeal_baseChange (Localization.Away t) p.ResidueField
      Ω[Localization.Away t⁄k[X]] (d - 1) inferInstance
    rw [fittingIdeal_field_pred_finrank_eq_bot d hF (hrank ⟨p, hp⟩)] at hbc
    have hx' : algebraMap _ p.ResidueField x = 0 := by
      have := Ideal.mem_map_of_mem (algebraMap (Localization.Away t) p.ResidueField) hx
      rw [← hbc] at this
      exact (Submodule.mem_bot _).mp this
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField] at hx'
    exact hx'
  rw [nilradical_eq_zero] at hnil
  exact hnil

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
