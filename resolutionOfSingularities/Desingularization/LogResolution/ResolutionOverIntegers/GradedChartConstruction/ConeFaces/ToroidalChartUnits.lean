import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
namespace MonomialSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
universe u

section
variable {K : Type u} [Field K]

theorem unitMonomial_eq_prod {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a = ∏ i, (e i : K) ^ a i := by
  rw [unitMonomial, Units.coe_prod]; simp [Units.val_zpow_eq_zpow_val]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  rw [unitMonomial_eq_prod, unitMonomial_eq_prod, unitMonomial_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add₀ (Units.ne_zero _)]

theorem unitMonomial_sub_mul {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) * unitMonomial e b = unitMonomial e a := by
  rw [← unitMonomial_add, sub_add_cancel]

theorem unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = (e i : K) := by
  rw [unitMonomial_eq_prod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _
end

theorem exists_closure_range_eq_addNegBasisSubmonoid {r l : ℕ} (M0 : AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ))) (hM : M0.FG) (U : Set (Fin r)) :
    ∃ (m : ℕ) (g : Fin m → (Fin r → ℤ) × (Fin l → ℤ)), AddSubmonoid.closure (Set.range g) = addNegBasisSubmonoid M0 U := by
  have hfin : {q : (Fin r → ℤ) × (Fin l → ℤ) | ∃ i ∈ U, q = (-(Pi.single i 1 : Fin r → ℤ), 0)}.Finite := by
    have : {q : (Fin r → ℤ) × (Fin l → ℤ) | ∃ i ∈ U, q = (-(Pi.single i 1 : Fin r → ℤ), 0)} =
        (fun i => ((-(Pi.single i 1 : Fin r → ℤ)), (0 : Fin l → ℤ))) '' U := by
      ext q; simp [eq_comm]
    rw [this]; exact (Set.toFinite U).image _
  have h2 : (AddSubmonoid.closure {q : (Fin r → ℤ) × (Fin l → ℤ) |
      ∃ i ∈ U, q = (-(Pi.single i 1 : Fin r → ℤ), 0)}).FG := (AddSubmonoid.fg_iff _).2 ⟨_, rfl, hfin⟩
  obtain ⟨S, hS, -⟩ := (hM.sup h2).exists_minimal_closure_eq
  refine ⟨S.card, fun i => ((S.equivFin.symm i : S) : (Fin r → ℤ) × (Fin l → ℤ)), ?_⟩
  have : Set.range (fun i : Fin S.card => ((S.equivFin.symm i : S) : (Fin r → ℤ) × (Fin l → ℤ))) =
      (S : Set ((Fin r → ℤ) × (Fin l → ℤ))) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  rw [this, hS]; rfl

theorem addMonoidHom_apply_eq_add_sum_single {r l : ℕ} (lam : ((Fin r → ℤ) × (Fin l → ℤ)) →+ ℤ) (a : Fin r → ℤ) (b : Fin l → ℤ) :
    lam (a, b) = lam (a, 0) + ∑ j, lam (0, Pi.single j 1) * b j := by
  have h1 : ((a, b) : (Fin r → ℤ) × (Fin l → ℤ)) = (a, 0) + (0, b) := by simp
  have h2 : ((0 : Fin r → ℤ), b) = ∑ j, b j • ((0 : Fin r → ℤ), (Pi.single j 1 : Fin l → ℤ)) := by
    ext x
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [h1, map_add, h2, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, smul_eq_mul, mul_comm]

end MonomialSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
