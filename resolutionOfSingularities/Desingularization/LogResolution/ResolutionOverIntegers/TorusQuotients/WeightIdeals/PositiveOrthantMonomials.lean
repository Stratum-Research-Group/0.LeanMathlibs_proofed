import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification
universe u

theorem single_mem_positiveOrthant {t : ℕ} (i : Fin t) : (Pi.single i 1 : Fin t → ℤ) ∈ positiveOrthant t := by
  intro j; by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem eq_sum_toNat_smul_single_of_mem_positiveOrthant {t : ℕ} (a : Fin t → ℤ) (ha : a ∈ positiveOrthant t) :
    a = ∑ i, (a i).toNat • (Pi.single i 1 : Fin t → ℤ) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [Int.toNat_of_nonneg (ha j)]
  · intro i _ hij; simp [Ne.symm hij]
  · simp

theorem positiveOrthant_fg (t : ℕ) : (positiveOrthant t).FG := by
  classical
  refine (AddSubmonoid.fg_iff _).2 ⟨Set.range (fun i => (Pi.single i 1 : Fin t → ℤ)),
    le_antisymm ?_ ?_, Set.finite_range _⟩
  · rw [AddSubmonoid.closure_le]
    intro a ha
    obtain ⟨i, rfl⟩ := ha
    exact single_mem_positiveOrthant i
  · intro a ha
    rw [eq_sum_toNat_smul_single_of_mem_positiveOrthant a ha]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) _

theorem mem_positiveOrthant_of_nsmul_mem (t : ℕ) : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ positiveOrthant t → a ∈ positiveOrthant t := by
  intro a n hn h i
  have := h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  exact nonneg_of_mul_nonneg_right (by linarith) hn'

theorem closure_positiveOrthant_eq_top (t : ℕ) : AddSubgroup.closure (positiveOrthant t : Set (Fin t → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have e : a = (fun i => ((a i).toNat : ℤ)) - (fun i => ((-a i).toNat : ℤ)) := by
    funext i; simp only [Pi.sub_apply]; omega
  rw [e]
  refine AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.subset_closure ?_) <;>
    intro i <;> positivity

theorem exists_nsmul_sub_mem_positiveOrthant {t : ℕ} (a₀ : Fin t → ℤ) (ha₀ : ∀ i, 1 ≤ a₀ i) :
    ∀ a ∈ positiveOrthant t, ∃ n : ℕ, n • a₀ - a ∈ positiveOrthant t := by
  intro a _
  refine ⟨∑ i, (a i).toNat, fun j => ?_⟩
  have h1 : (a j).toNat ≤ ∑ i, (a i).toNat :=
    Finset.single_le_sum (f := fun i => (a i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : a j ≤ ((a j).toNat : ℤ) := Int.self_le_toNat (a j)
  have h3 : ((a j).toNat : ℤ) ≤ ((∑ i, (a i).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  have e : ((∑ i, (a i).toNat) • a₀ - a) j = ((∑ i, (a i).toNat : ℕ) : ℤ) * a₀ j - a j := by
    simp [nsmul_eq_mul]
  show 0 ≤ ((∑ i, (a i).toNat) • a₀ - a) j
  rw [e]
  have h4 := ha₀ j
  have h5 : (0 : ℤ) ≤ ((∑ i, (a i).toNat : ℕ) : ℤ) := by positivity
  nlinarith

theorem add_add_one_eq_add_of_addEquiv {s cc r' f' : ℕ} (ψ : ExponentLattice s cc ≃+ (Fin r' → ℤ) × (Fin f' → ℤ)) : s + cc + 1 = r' + f' := by
  have := ψ.toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at this
  omega

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData p T E r f)

noncomputable def monomialUnitsHom : Multiplicative (ExponentLattice H.s H.cc) →* K''ˣ where
  toFun a := Units.mk0 (H.χ (Multiplicative.toAdd a)) (H.χ_ne _)
  map_one' := by ext; simp [H.χ_zero]
  map_mul' a b := by ext; simp [H.χ_add]

theorem coe_monomialUnitsHom_ofAdd (a : ExponentLattice H.s H.cc) : ((monomialUnitsHom H (Multiplicative.ofAdd a) : K''ˣ) : K'') = H.χ a := rfl

variable {r' f' : ℕ}

theorem prodMk_zero_eq_sum_zsmul_single (q : Fin r' → ℤ) :
    (q, (0 : Fin f' → ℤ)) = ∑ i, q i • ((Pi.single i 1 : Fin r' → ℤ), (0 : Fin f' → ℤ)) := by
  ext j
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum]

theorem zero_prodMk_eq_sum_nsmul_single (n : Fin f' → ℤ) (hn : ∀ j, 0 ≤ n j) :
    ((0 : Fin r' → ℤ), n) = ∑ j, (n j).toNat • ((0 : Fin r' → ℤ), (Pi.single j 1 : Fin f' → ℤ)) := by
  ext j
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, hn j]

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials
