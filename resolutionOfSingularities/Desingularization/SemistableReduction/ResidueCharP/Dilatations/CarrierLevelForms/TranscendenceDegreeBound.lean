import Mathlib

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

open scoped TensorProduct

theorem isIntegral_of_etale (P A : Type u) [CommRing P] [CommRing A] [Algebra P A] [Algebra.Etale P A] (k K' : Type u) [Field k] [Field K'] [Algebra k K']
    (M : IntermediateField k K') (φ : A →+* K') (h : ∀ p : P, φ (algebraMap P A p) ∈ M) (a : A) : IsIntegral M (φ a) := by
  let i : P →+* M := (φ.comp (algebraMap P A)).codRestrict M h
  let _ : Algebra P M := i.toAlgebra
  let _ : Algebra P K' := (φ.comp (algebraMap P A)).toAlgebra
  have _ : IsScalarTower P M K' := IsScalarTower.of_algebraMap_eq fun p => rfl
  let φ' : A →ₐ[P] K' := { φ with commutes' := fun p => rfl }
  have _ : Module.Finite M (M ⊗[P] A) := Algebra.FormallyUnramified.finite_of_free M (M ⊗[P] A)
  let ψ : M ⊗[P] A →ₐ[M] K' := Algebra.TensorProduct.lift (Algebra.ofId M K') φ' (fun _ _ => Commute.all _ _)
  have h1 : ψ (1 ⊗ₜ a) = φ a := by simp [ψ, φ']
  rw [← h1]
  exact (Algebra.IsIntegral.isIntegral (R := M) ((1 : M) ⊗ₜ[P] a)).map ψ

theorem exists_generators_of_independent_mod {n r : ℕ} (H : AddSubgroup (Fin n → ℤ)) (α : Fin r → (Fin n → ℤ)) (hα : ∀ b : Fin r → ℤ, ∑ i, b i • α i ∈ H → b = 0) :
    ∃ (f : ℕ) (β : Fin f → (Fin n → ℤ)), r + f ≤ n ∧ (∀ j, β j ∈ H) ∧ H ≤ AddSubgroup.closure (Set.range β) := by
  classical
  let Hs : Submodule ℤ (Fin n → ℤ) := AddSubgroup.toIntSubmodule H
  obtain ⟨f, bs⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) Hs
  refine ⟨f, fun j => (bs j : Fin n → ℤ), ?_, fun j => (bs j).2, ?_⟩
  · let l : (Fin r → ℤ) →ₗ[ℤ] ((Fin n → ℤ) ⧸ Hs) := Hs.mkQ.comp (Fintype.linearCombination ℤ α)
    have hl : Function.Injective l := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro b hb
      apply hα b
      have : (Fintype.linearCombination ℤ α) b ∈ Hs := (Submodule.Quotient.mk_eq_zero Hs).1 hb
      rw [Fintype.linearCombination_apply] at this
      exact this
    have h1 := LinearMap.finrank_le_finrank_of_injective hl
    have h2 := Submodule.finrank_quotient_add_finrank Hs
    have h3 : Module.finrank ℤ Hs = f := by rw [Module.finrank_eq_card_basis bs, Fintype.card_fin]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
    omega
  · intro a ha
    have h1 : (⟨a, ha⟩ : Hs) = ∑ j, bs.repr ⟨a, ha⟩ j • bs j := (bs.sum_repr _).symm
    have h2 : a = ∑ j, bs.repr ⟨a, ha⟩ j • (bs j : Fin n → ℤ) := by
      have := congrArg (Hs.subtype) h1
      rw [map_sum] at this
      simp only [map_smul] at this
      exact this
    rw [h2]
    exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) _

theorem trdeg_le_of_isAlgebraic_adjoin (k K' : Type u) [Field k] [Field K'] [Algebra k K'] {N : ℕ} (x : Fin N → K')
    (h : ∀ y : K', IsAlgebraic (IntermediateField.adjoin k (Set.range x)) y) : Algebra.trdeg k K' ≤ (N : Cardinal.{u}) := by
  have _ : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K' := ⟨fun y => IntermediateField.isAlgebraic_adjoin_iff.1 (h y)⟩
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans ?_
  have h1 := Cardinal.mk_range_le_lift (f := x)
  simpa using h1

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
