import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MuPowerGradings

section
variable {k K : Type*} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem eq_zero_of_iSupIndep_of_sum_eq_zero {ι : Type*} [DecidableEq ι] {p : ι → Submodule k K} (hp : iSupIndep p)
    (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, w i ∈ p i) (h0 : ∑ i ∈ s, w i = 0) :
    ∀ i ∈ s, w i = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h0
    have hrest : ∑ i ∈ s, w i ∈ ⨆ (j) (_ : j ≠ a), p j := by
      refine Submodule.sum_mem _ (fun j hj => ?_)
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      exact Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem hja (hw j (Finset.mem_insert_of_mem hj)))
    have hwa : w a = -∑ i ∈ s, w i := eq_neg_of_add_eq_zero_left h0
    have ha0 : w a = 0 := by
      have h1 : w a ∈ ⨆ (j) (_ : j ≠ a), p j := by
        rw [hwa]
        exact Submodule.neg_mem _ hrest
      exact (Submodule.disjoint_def.1 (hp a)) _ (hw a (Finset.mem_insert_self a s)) h1
    have hs0 : ∑ i ∈ s, w i = 0 := by
      rw [ha0, zero_add] at h0
      exact h0
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ha0
    · exact ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)) hs0 i hi

theorem mul_mem_iSup_of_mul_mem {ι : Type*} [Add ι] {p : ι → Submodule k K}
    (hmul : ∀ l l' x y, x ∈ p l → y ∈ p l' → x * y ∈ p (l + l')) :
    ∀ x y, x ∈ ⨆ l, p l → y ∈ ⨆ l, p l → x * y ∈ ⨆ l, p l := by
  intro x y hx hy
  induction hx using Submodule.iSup_induction' with
  | mem l x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem l' y hy => exact Submodule.mem_iSup_of_mem (l + l') (hmul l l' x y hx hy)
    | zero => simp
    | add y y' _ _ h h' =>
      rw [mul_add]
      exact Submodule.add_mem _ h h'
  | zero => simp
  | add x x' _ _ h h' =>
    rw [add_mul]
    exact Submodule.add_mem _ h h'

theorem exists_eq_div_of_adjoin_eq_top (S : Subalgebra vk.integer K) (T : Set K) (hT : IntermediateField.adjoin k T = ⊤)
    (hTS : T ⊆ Subfield.closure (S : Set K)) :
    ∀ x : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b := by
  intro x
  let E : IntermediateField k K := (Subfield.closure (S : Set K)).toIntermediateField (fun r => by
    rcases le_total (vk r) 1 with h | h
    · exact Subfield.subset_closure
        (S.algebraMap_mem (⟨r, (Valuation.mem_integer_iff _ _).2 h⟩ : vk.integer))
    · have h' : vk r⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h
      have hm := Subfield.inv_mem _ (Subfield.subset_closure
        (S.algebraMap_mem (⟨r⁻¹, (Valuation.mem_integer_iff _ _).2 h'⟩ : vk.integer)))
      have he : (algebraMap vk.integer K ⟨r⁻¹, (Valuation.mem_integer_iff _ _).2 h'⟩)⁻¹
          = algebraMap k K r := by
        change (algebraMap k K r⁻¹)⁻¹ = _
        rw [map_inv₀, inv_inv]
      rw [← he]
      exact hm)
  have hx : x ∈ E := by
    have : IntermediateField.adjoin k T ≤ E := IntermediateField.adjoin_le_iff.2 hTS
    exact this (hT ▸ IntermediateField.mem_top)
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hcl : ∀ w ∈ Subring.closure (S : Set K), w ∈ S := fun w hw =>
    (Subring.closure_le (t := S.toSubring)).2 (fun u hu => hu) hw
  by_cases hz0 : z = 0
  · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [hz0]⟩
  · exact ⟨y, hcl y hy, z, hcl z hz, hz0, rfl⟩
end

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem linearIndependent_zpow_of_transcendental (μ : K) (hμ : Transcendental F μ) : LinearIndependent F (fun n : ℤ => μ ^ n) := by
  classical
  have hμ0 : μ ≠ 0 := fun h => hμ (h ▸ isAlgebraic_zero)
  rw [linearIndependent_iff']
  intro s g hg i hi
  let m : ℕ := ∑ j ∈ s, j.natAbs
  have hm : ∀ j ∈ s, 0 ≤ j + m := by
    intro j hj
    have : (j.natAbs : ℤ) ≤ m := by
      exact_mod_cast Finset.single_le_sum (f := fun j : ℤ => j.natAbs) (fun _ _ => Nat.zero_le _) hj
    omega
  let φ : ℤ → ℕ := fun j => (j + m).toNat
  have hφ : ∀ j ∈ s, ((φ j : ℕ) : ℤ) = j + m := fun j hj => Int.toNat_of_nonneg (hm j hj)
  let P : Polynomial F := ∑ j ∈ s, Polynomial.monomial (φ j) (g j)
  have hP : Polynomial.aeval μ P = 0 := by
    have : Polynomial.aeval μ P = μ ^ (m : ℤ) * ∑ j ∈ s, g j • μ ^ j := by
      simp only [P, map_sum, Polynomial.aeval_monomial, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Algebra.smul_def, ← zpow_natCast, hφ j hj, zpow_add₀ hμ0]
      ring
    rw [this, hg, mul_zero]
  have hP0 : P = 0 := by
    by_contra hne
    exact hμ ⟨P, hne, hP⟩
  have hc := congrArg (fun q => Polynomial.coeff q (φ i)) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j hj hji
    have : φ j ≠ φ i := by
      intro h
      have h2 := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [hφ j hj, hφ i hi] at h2
      exact hji (by omega)
    simp [this]
  · intro h
    exact absurd hi h
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MuPowerGradings
