import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleResidueSeparable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ResidueSeparability
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints IsLocalRing Polynomial
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (b : Fin r → ℤ) (n : ℕ) :
    laurentMonomial e ((n : ℤ) • b) = laurentMonomial e b ^ n := by
  induction n with
  | zero => simp [laurentMonomial_zero]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_sum {r : ℕ} (e : Fin r → Kˣ) {ι : Type*} (s : Finset ι) (b : ι → Fin r → ℤ) :
    laurentMonomial e (∑ l ∈ s, b l) = ∏ l ∈ s, laurentMonomial e (b l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, laurentMonomial_add, ih]

theorem laurentMonomial_sum_smul_mul_prod_pow {r s : ℕ} (e : Fin r → Kˣ) (g : Fin s → Fin r → ℤ) (m : Fin s → ℤ) :
    laurentMonomial e (∑ l, m l • g l) * ∏ l, laurentMonomial e (g l) ^ (-m l).toNat = ∏ l, laurentMonomial e (g l) ^ (m l).toNat := by
  simp only [← laurentMonomial_nsmul, ← laurentMonomial_sum, ← laurentMonomial_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← add_smul]
  congr 1
  have := Int.toNat_sub_toNat_neg (m l)
  omega

theorem residue_algebraMap_mem_of_residue_integer_mem {R : Subalgebra vk.integer K} [IsLocalRing R] (T : Subfield (ResidueField R))
    (hT : ∀ c : vk.integer, residue R ⟨algebraMap vk.integer K c, R.algebraMap_mem c⟩ ∈ T) (κ : k)
    (h : algebraMap k K κ ∈ R) : residue R ⟨algebraMap k K κ, h⟩ ∈ T := by
  rcases le_total (vk κ) 1 with h1 | h1
  · exact hT ⟨κ, h1⟩
  · have h0 : κ ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact absurd h1 (by simp)
    have h2 : vk κ⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
    have h3 := hT ⟨κ⁻¹, h2⟩
    have h4 : (⟨algebraMap k K κ, h⟩ : R) *
        ⟨algebraMap vk.integer K ⟨κ⁻¹, h2⟩, R.algebraMap_mem _⟩ = 1 := by
      apply Subtype.ext
      show algebraMap k K κ * algebraMap k K κ⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h5 := congrArg (residue R) h4
    rw [map_mul, map_one] at h5
    rw [eq_inv_of_mul_eq_one_left h5]
    exact T.inv_mem h3

theorem residue_monoidTermAlgebra_mem (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} [IsLocalRing R] {r c d s : ℕ} (e : Fin r → Kˣ)
    (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (g : Fin s → k × (Fin r → ℤ))
    (hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ R) (hg : ∀ l, IsUnitIn R (monomialTerm e (g l)))
    (hF : ∀ q ∈ Q, IsUnitIn R (monomialTerm e q) → ∃ m : Fin s → ℤ, q.2 = ∑ l, m l • (g l).2)
    (T : Subfield (ResidueField R))
    (hT : ∀ x (hx : x ∈ R), x ∈ Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪
      Set.range W) → residue R ⟨x, hx⟩ ∈ T)
    (a : monoidTermAlgebra (vk := vk) e Q y W) : residue R (Subalgebra.inclusion hPR a) ∈ T := by
  classical
  have key : ∀ x, x ∈ Algebra.adjoin vk.integer ({f | ∃ q ∈ Q, f = monomialTerm e q} ∪ Set.range y ∪ Set.range W) →
      ∃ h : x ∈ R, residue R ⟨x, h⟩ ∈ T := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have hxR : x ∈ R := hPR (Algebra.subset_adjoin hx)
      refine ⟨hxR, ?_⟩
      rcases hx with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · by_cases hu : IsUnitIn R (monomialTerm e q)
        · obtain ⟨m, hm⟩ := hF _ hq hu
          let v : Fin s → R := fun l => ⟨monomialTerm e (g l), (hg l).1⟩
          have hv : ∀ l, residue R (v l) ≠ 0 := by
            intro l
            rw [Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not, ← hB.isU_iff]
            exact hg l
          have hT' : ∀ l, residue R (v l) ∈ T := fun l =>
            hT _ _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩)))
          have hc0 : ∀ l, (g l).1 ≠ 0 := fun l h0 => (hg l).2.1 (by simp [monomialTerm, h0])
          set α : k := ∏ l, (g l).1 ^ (m l).toNat with hα
          have hα0 : α ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hc0 l)
          set β : k := q.1 * ∏ l, (g l).1 ^ (-m l).toNat with hβ
          have hI : monomialTerm e q * (∏ l, monomialTerm e (g l) ^ (-m l).toNat) * algebraMap k K α =
              algebraMap k K β * ∏ l, monomialTerm e (g l) ^ (m l).toNat := by
            have hf := laurentMonomial_sum_smul_mul_prod_pow e (fun l => (g l).2) m
            rw [← hm] at hf
            have ht : ∀ q' : k × (Fin r → ℤ), monomialTerm e q' = algebraMap k K q'.1 * laurentMonomial e q'.2 := fun _ => rfl
            simp only [ht, hα, hβ, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
            linear_combination (algebraMap k K q.1 * (∏ l, algebraMap k K (g l).1 ^ (-m l).toNat) *
              ∏ l, algebraMap k K (g l).1 ^ (m l).toNat) * hf
          have hα' : algebraMap k K α ≠ 0 := (_root_.map_ne_zero _).2 hα0
          have hI' : monomialTerm e q * ∏ l, monomialTerm e (g l) ^ (-m l).toNat =
              algebraMap k K (β * α⁻¹) * ∏ l, monomialTerm e (g l) ^ (m l).toNat := by
            rw [map_mul, map_inv₀, mul_right_comm, ← hI, mul_assoc, mul_inv_cancel₀ hα', mul_one]
          have hV0 : ∏ l, monomialTerm e (g l) ^ (m l).toNat ≠ 0 :=
            Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hg l).2.1
          have hκ : algebraMap k K (β * α⁻¹) ∈ R := by
            have h6 : algebraMap k K (β * α⁻¹) = monomialTerm e q * (∏ l, monomialTerm e (g l) ^ (-m l).toNat) *
                ∏ l, (monomialTerm e (g l))⁻¹ ^ (m l).toNat := by
              rw [hI']
              simp only [inv_pow, Finset.prod_inv_distrib]
              rw [mul_inv_cancel_right₀ hV0]
            rw [h6]
            exact R.mul_mem (R.mul_mem hxR (Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (hg l).1 _))
              (Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (hg l).2.2 _)
          have heq : (⟨monomialTerm e q, hxR⟩ : R) * ∏ l, v l ^ (-m l).toNat =
              ⟨algebraMap k K (β * α⁻¹), hκ⟩ * ∏ l, v l ^ (m l).toNat := by
            apply Subtype.ext
            push_cast
            rw [map_mul, map_inv₀] at hI'
            exact hI'
          have h2 := congrArg (residue R) heq
          rw [map_mul, map_mul, map_prod, map_prod] at h2
          simp only [map_pow] at h2
          rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hv l)) h2]
          exact T.div_mem (T.mul_mem (residue_algebraMap_mem_of_residue_integer_mem T (fun c => hT _ _ (Subalgebra.algebraMap_mem _ c)) _ hκ)
            (T.prod_mem fun l _ => T.pow_mem (hT' l) _)) (T.prod_mem fun l _ => T.pow_mem (hT' l) _)
        · rw [(residue_eq_zero_iff _).2 ?_]
          · exact T.zero_mem
          rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
          exact hu
      · exact hT _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
      · exact hT _ _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    | algebraMap c => exact ⟨R.algebraMap_mem c, hT _ _ (Subalgebra.algebraMap_mem _ c)⟩
    | add x z _ _ hx hz =>
      obtain ⟨hx, hx'⟩ := hx
      obtain ⟨hz, hz'⟩ := hz
      refine ⟨R.add_mem hx hz, ?_⟩
      have : (⟨x + z, R.add_mem hx hz⟩ : R) = ⟨x, hx⟩ + ⟨z, hz⟩ := rfl
      rw [this, RingHom.map_add]
      exact T.add_mem hx' hz'
    | mul x z _ _ hx hz =>
      obtain ⟨hx, hx'⟩ := hx
      obtain ⟨hz, hz'⟩ := hz
      refine ⟨R.mul_mem hx hz, ?_⟩
      have : (⟨x * z, R.mul_mem hx hz⟩ : R) = ⟨x, hx⟩ * ⟨z, hz⟩ := rfl
      rw [this, map_mul]
      exact T.mul_mem hx' hz'
  obtain ⟨h, h'⟩ := key a a.2
  exact h'

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ResidueSeparability
