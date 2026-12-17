import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.LatticeMonomial
import Desingularization.LogSmoothReduction.LogSmoothCharts.ConeAlgebraDomain

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] {Ks : Type u} [Field Ks] [Algebra k Ks]
  {A : Subalgebra vk.integer Ks} {n k' s : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} {κ' : O' ≃+* vk.integer}
  {φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A}

theorem phi_injective (hk : 0 < k') (hϖ : Irreducible ϖ) (het : φ.Etale) :
    Function.Injective fun t => ((φ t : A) : Ks) := by
  haveI := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.toric_isDomain O' nr q₀ hq hk s ϖ hϖ
  letI : Algebra (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) A := φ.toAlgebra
  haveI : Algebra.Etale (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) A := het
  change Function.Injective (A.val.toRingHom.comp φ)
  rw [RingHom.injective_iff_map_eq_zero]
  intro t ht
  by_contra h0
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) (mem_nonZeroDivisors_of_ne_zero h0)
  have h1 : t • (1 : A) = t • (0 : A) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    exact Subtype.ext ht
  exact one_ne_zero (hreg h1)

theorem card_le_trdeg (hk : 0 < k') (hϖ : Irreducible ϖ) (het : φ.Etale)
    (hc : ∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k))
    {ℓ r : ℕ} (l : Fin ℓ → (Fin n → ℤ)) (b : Fin r → (Fin n → ℤ))
    (huniq : ∀ (α : Fin ℓ → ℤ) (β : ℤ) (γ : Fin r → ℤ), ∑ j, α j • l j + β • q₀ + ∑ j, γ j • b j = 0 →
      α = 0 ∧ β = 0 ∧ γ = 0) :
    (((ℓ + r + s : ℕ)) : Cardinal) ≤ Algebra.trdeg k Ks := by
  classical
  set Φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* Ks := A.val.toRingHom.comp φ
  have hΦ : Function.Injective Φ := phi_injective hq hk hϖ het
  set Nl : Fin ℓ → ℕ := fun j => shiftToCone nr (l j)
  set Nb : Fin r → ℕ := fun j => shiftToCone nr (b j)
  set v : Fin (ℓ + r) → (Fin n → ℤ) :=
    Fin.append (fun j => l j + Nl j • q₀) (fun j => b j + Nb j • q₀) with hvdef
  have hvQ : ∀ j, v j ∈ Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [hvdef, Fin.append_left]; exact add_nsmul_mem_coneMonoid hq _ _ le_rfl
    · rw [hvdef, Fin.append_right]; exact add_nsmul_mem_coneMonoid hq _ _ le_rfl
  have hv : LinearIndependent ℤ (Fin.cons q₀ v : Fin (ℓ + r + 1) → (Fin n → ℤ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hg
    simp only [Fin.cons_succ] at hg
    rw [Fin.sum_univ_add] at hg
    simp only [hvdef, Fin.append_left, Fin.append_right] at hg
    set α : Fin ℓ → ℤ := fun j => g (Fin.succ (Fin.castAdd r j))
    set γ : Fin r → ℤ := fun j => g (Fin.succ (Fin.natAdd ℓ j))
    set β : ℤ := g 0 + ∑ j, α j * (Nl j : ℤ) + ∑ j, γ j * (Nb j : ℤ)
    have key : ∑ j, α j • l j + β • q₀ + ∑ j, γ j • b j = 0 := by
      rw [← hg]
      simp only [β, α, γ, smul_add, Finset.sum_add_distrib, add_smul, Finset.sum_smul, mul_smul, natCast_zsmul]
      abel
    obtain ⟨hα, hβ, hγ⟩ := huniq α β γ key
    have hα' : ∀ j, α j = 0 := fun j => congrFun hα j
    have hγ' : ∀ j, γ j = 0 := fun j => congrFun hγ j
    have hg0 : g 0 = 0 := by
      have : β = g 0 := by simp only [β, hα', hγ', zero_mul, Finset.sum_const_zero, add_zero]
      rw [← this, hβ]
    intro i
    refine Fin.cases hg0 (fun j => ?_) i
    refine Fin.addCases (fun j => hα' j) (fun j => hγ' j) j
  have hind := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.toric_algIndep O' κ' nr q₀ hq hk s ϖ hϖ Ks Φ hΦ hc v hvQ hv
  have := hind.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast, Cardinal.lift_uzero] at this
  simpa [Nat.cast_add] using this

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
