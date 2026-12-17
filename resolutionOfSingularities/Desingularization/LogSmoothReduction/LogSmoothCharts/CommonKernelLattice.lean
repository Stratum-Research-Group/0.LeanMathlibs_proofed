import Mathlib

open Module

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.commonKernel {n k' : ℕ} (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (I : Finset (Fin k')) : Submodule ℤ (Fin n → ℤ) where
  carrier := {a | ∀ i ∈ I, nr i a = 0}
  add_mem' ha hb i hi := by rw [map_add, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := map_zero _
  smul_mem' c a ha i hi := by rw [map_zsmul, ha i hi, smul_zero]

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.mem_iInf_ker_iff {n k' : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {I : Finset (Fin k')} {a : Fin n → ℤ} :
    a ∈ Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.commonKernel nr I ↔ ∀ i ∈ I, nr i a = 0 := Iff.rfl

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isTorsionFree_quotient_ker_sup_span {n k' : ℕ} (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (I : Finset (Fin k'))
    (hI : I.Nonempty) (hq : ∀ i ∈ I, nr i q₀ = 1) :
    IsTorsionFree ℤ ((Fin n → ℤ) ⧸ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.commonKernel nr I ⊔ Submodule.span ℤ {q₀})) := by
  obtain ⟨i₀, hi₀⟩ := hI
  refine isTorsionFree_iff_smul_eq_zero.mpr fun m x hmx => ?_
  by_cases hm : m = 0
  · exact Or.inl hm
  right
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hmx
  obtain ⟨l, hl, z, hz, hlz⟩ := hmx
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
  have hβ : β = m * nr i₀ y := by
    have := congrArg (nr i₀) hlz
    rw [map_add, hl i₀ hi₀, map_zsmul, map_zsmul, hq i₀ hi₀, zero_add, smul_eq_mul, smul_eq_mul, mul_one] at this
    exact this
  refine ⟨y - nr i₀ y • q₀, fun i hi => ?_, nr i₀ y • q₀, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
    sub_add_cancel _ _⟩
  have h1 : m • (y - nr i₀ y • q₀) = l := by
    rw [smul_sub, ← hlz, hβ, smul_smul, mul_comm]
    abel
  have h2 := congrArg (nr i) h1
  rw [map_zsmul, hl i hi, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left hm

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_basis_adapted_to_ker_of_eq_one {n k' : ℕ} (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (I : Finset (Fin k'))
    (hI : I.Nonempty) (hq : ∀ i ∈ I, nr i q₀ = 1) :
    ∃ (ℓ r : ℕ) (l : Fin ℓ → (Fin n → ℤ)) (b : Fin r → (Fin n → ℤ)),
      (∀ i ∈ I, ∀ j, nr i (l j) = 0) ∧
      (∀ a, ∃ (α : Fin ℓ → ℤ) (β : ℤ) (γ : Fin r → ℤ), a = ∑ j, α j • l j + β • q₀ + ∑ j, γ j • b j) ∧
      (∀ (α : Fin ℓ → ℤ) (β : ℤ) (γ : Fin r → ℤ), ∑ j, α j • l j + β • q₀ + ∑ j, γ j • b j = 0 →
        α = 0 ∧ β = 0 ∧ γ = 0) ∧
      (∀ a, (∀ i ∈ I, nr i a = 0) → ∃ α : Fin ℓ → ℤ, a = ∑ j, α j • l j) := by
  classical
  set L := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.commonKernel nr I with hL
  set N := L ⊔ Submodule.span ℤ {q₀} with hN
  obtain ⟨ℓ, bL⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L
  have : IsTorsionFree ℤ ((Fin n → ℤ) ⧸ N) := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isTorsionFree_quotient_ker_sup_span nr q₀ I hI hq
  set bV := Module.finBasis ℤ ((Fin n → ℤ) ⧸ N) with hbV
  set r := Module.finrank ℤ ((Fin n → ℤ) ⧸ N)
  choose b hb using fun j => Submodule.Quotient.mk_surjective N (bV j)
  obtain ⟨i₀, hi₀⟩ := hI
  refine ⟨ℓ, r, fun j => (bL j : Fin n → ℤ), b, fun i hi j => (bL j).2 i hi, fun a => ?_, fun α β γ h => ?_,
    fun a ha => ?_⟩
  · set γ := bV.repr (Submodule.Quotient.mk a) with hγ
    have h1 : a - ∑ j, γ j • b j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
      simp only [map_zsmul, Submodule.mkQ_apply, hb]
      rw [hγ, bV.sum_repr, sub_self]
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h1
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine ⟨bL.repr ⟨x, hx⟩, β, γ, ?_⟩
    have hx' : (∑ j, bL.repr ⟨x, hx⟩ j • (bL j : Fin n → ℤ)) = x := by
      have := congrArg Subtype.val (bL.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at this
      simpa using this
    rw [hx', hxz]
    abel
  ·
    have hγ : γ = 0 := by
      have h1 := congrArg N.mkQ h
      rw [map_add, map_add, map_sum, map_sum, map_zero] at h1
      have hl0 : ∀ j, N.mkQ (α j • (bL j : Fin n → ℤ)) = 0 := fun j => by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (bL j).2)
      have hq0 : N.mkQ (β • q₀) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      simp only [hl0, hq0, Finset.sum_const_zero, zero_add, map_zsmul, Submodule.mkQ_apply, hb] at h1
      have := (Fintype.linearIndependent_iff.1 bV.linearIndependent) γ h1
      funext j; exact this j
    subst hγ
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
    have hβ : β = 0 := by
      have := congrArg (nr i₀) h
      rw [map_add, map_sum, map_zsmul, hq i₀ hi₀, map_zero] at this
      simpa only [map_zsmul, (bL _).2 i₀ hi₀, smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, zero_add]
        using this
    subst hβ
    simp only [zero_smul, add_zero] at h
    refine ⟨?_, rfl, rfl⟩
    have h' : ∑ j, α j • bL j = 0 := Subtype.ext (by rw [Submodule.coe_sum]; simpa using h)
    funext j
    exact (Fintype.linearIndependent_iff.1 bL.linearIndependent) α h' j
  · refine ⟨bL.repr ⟨a, ha⟩, ?_⟩
    have := congrArg Subtype.val (bL.sum_repr ⟨a, ha⟩)
    rw [Submodule.coe_sum] at this
    simpa using this.symm

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
