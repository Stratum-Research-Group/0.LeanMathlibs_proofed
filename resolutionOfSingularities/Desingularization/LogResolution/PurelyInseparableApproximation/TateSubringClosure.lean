import Desingularization.LogResolution.PurelyInseparableApproximation.TateBasisDecomposition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

open Polynomial

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma exists_div_of_mem_closure_tateSubring (hw : ∀ k, ‖w k‖ ≤ 1) {x : E} (hx : x ∈ Subfield.closure (tateSubring (K' := K') hw : Set E)) :
    ∃ y z, MemTateAlgebra K' w y ∧ MemTateAlgebra K' w z ∧ z ≠ 0 ∧ x = y / z := by
  rw [Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [Subring.closure_eq] at hy hz
  by_cases h : z = 0
  · exact ⟨0, 1, memTateAlgebra_zero, memTateAlgebra_one, one_ne_zero, by simp [h]⟩
  · exact ⟨y, z, hy, hz, h, rfl⟩

lemma mem_closure_tateSubring_of_memTateAlgebra (hw : ∀ k, ‖w k‖ ≤ 1) {x : E} (hx : MemTateAlgebra K' w x) :
    x ∈ Subfield.closure (tateSubring (K' := K') hw : Set E) := Subfield.subset_closure hx

lemma memTateAlgebra_pow (hw : ∀ k, ‖w k‖ ≤ 1) {x : E} (hx : MemTateAlgebra K' w x) (n : ℕ) : MemTateAlgebra K' w (x ^ n) :=
  (tateSubring (K' := K') hw).pow_mem hx n

lemma memTateAlgebra_prod (hw : ∀ k, ‖w k‖ ≤ 1) {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, MemTateAlgebra K' w (f i)) :
    MemTateAlgebra K' w (∏ i ∈ s, f i) := (tateSubring (K' := K') hw).prod_mem h

lemma exists_basisVarMonomial_decomposition_of_mem_closure (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ k, ‖w k‖ ≤ 1) (l : E)
    (hl : l ∈ Subfield.closure (tateSubring (K' := K') hw : Set E)) :
    ∃ c : (Fin j → Fin p) × (Fin m → Fin p) → E,
      (∀ α, c α ∈ Subfield.closure (tateSubring (K' := K') hw : Set E)) ∧ l = ∑ α, basisVarMonomial u w α * c α ^ p := by
  obtain ⟨y, z, hy, hz, hz0, rfl⟩ := exists_div_of_mem_closure_tateSubring hw hl
  obtain ⟨c, hc, hce⟩ := exists_basisVarMonomial_decomposition_of_memTateAlgebra hO hw (memTateAlgebra_mul hw hy (memTateAlgebra_pow hw hz (p - 1)))
  refine ⟨fun α => c α / z, fun α => (Subfield.closure _).div_mem (mem_closure_tateSubring_of_memTateAlgebra hw (hc α)) (mem_closure_tateSubring_of_memTateAlgebra hw hz), ?_⟩
  have hzp : z ^ p = z ^ (p - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  have : ∑ α, basisVarMonomial u w α * (c α / z) ^ p = (y * z ^ (p - 1)) / z ^ p := by
    rw [hce, Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ => by rw [div_pow, mul_div_assoc]
  rw [this, hzp]
  field_simp

lemma norm_le_of_mem_closure_tateSubring_of_norm_sum_le (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w) {ρ : (Fin j → Fin p) × (Fin m → Fin p) → E}
    (hρ : ∀ α, ρ α ∈ Subfield.closure (tateSubring (K' := K') hG.1 : Set E)) {B : ℝ} (hB : 0 ≤ B)
    (hS : ‖∑ α, basisVarMonomial u w α * ρ α ^ p‖ ≤ B ^ p) (α : (Fin j → Fin p) × (Fin m → Fin p)) : ‖ρ α‖ ≤ B := by
  classical
  have hw := hG.1
  choose y z hy hz hz0 hρe using fun α => exists_div_of_mem_closure_tateSubring hw (hρ α)
  set Z := ∏ β, z β
  have hZ0 : Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun β _ => hz0 β
  have hκ : ∀ β, MemTateAlgebra K' w (ρ β * Z) := by
    intro β
    have : ρ β * Z = y β * ∏ γ ∈ Finset.univ.erase β, z γ := by
      rw [hρe β, show Z = ∏ β, z β from rfl, ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ β)]
      field_simp [hz0 β]
    rw [this]; exact memTateAlgebra_mul hw (hy β) (memTateAlgebra_prod hw _ _ fun γ _ => hz γ)
  have hS' : ‖∑ β, basisVarMonomial u w β * (ρ β * Z) ^ p‖ ≤ (‖Z‖ * B) ^ p := by
    have : ∑ β, basisVarMonomial u w β * (ρ β * Z) ^ p = Z ^ p * ∑ β, basisVarMonomial u w β * ρ β ^ p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
    rw [this, norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have := norm_le_of_memTateAlgebra_of_norm_sum_le hO hG hκ (by positivity) hS' α
  rw [norm_mul, mul_comm] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 hZ0)

lemma adjoinVariables_le_closure_tateSubring (hw : ∀ k, ‖w k‖ ≤ 1) :
    adjoinVariables K' w ≤ Subfield.closure (tateSubring (K' := K') hw : Set E) := by
  refine sup_le (fun x hx => mem_closure_tateSubring_of_memTateAlgebra hw (memTateAlgebra_of_mem hx)) (Subfield.closure_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact mem_closure_tateSubring_of_memTateAlgebra hw ⟨1, memTateAlgebra_variable k⟩

lemma eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w) {Kc : Subfield E}
    (hKc : (Kc : Set E) = closure (adjoinVariables K' w : Set E))
    (κ : (Fin j → Fin p) × (Fin m → Fin p) → E) (hκ : ∀ α, κ α ∈ Kc)
    (h0 : ∑ α, basisVarMonomial u w α * κ α ^ p = 0) (α : (Fin j → Fin p) × (Fin m → Fin p)) : κ α = 0 := by
  classical
  have hw := hG.1
  have hsmall : ∀ ε : ℝ, 0 < ε → ‖κ α‖ ≤ ε := by
    intro ε hε
    have hcl : ∀ β, κ β ∈ closure (adjoinVariables K' w : Set E) := fun β => by rw [← hKc]; exact hκ β
    choose ρ hρR hρd using fun β => Metric.mem_closure_iff.1 (hcl β) ε hε
    have hρL : ∀ β, ρ β ∈ Subfield.closure (tateSubring (K' := K') hw : Set E) :=
      fun β => adjoinVariables_le_closure_tateSubring hw (hρR β)
    have hS : ‖∑ β, basisVarMonomial u w β * ρ β ^ p‖ ≤ ε ^ p := by
      have : ∑ β, basisVarMonomial u w β * ρ β ^ p = ∑ β, basisVarMonomial u w β * (ρ β - κ β) ^ p := by
        rw [← sub_zero (∑ β, basisVarMonomial u w β * ρ β ^ p), ← h0, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun β _ => by rw [sub_pow_char]; ring
      rw [this]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun β _ => ?_
      rw [norm_mul, norm_pow]
      have h1 : ‖ρ β - κ β‖ ≤ ε := by
        rw [← dist_eq_norm, dist_comm]; exact (hρd β).le
      calc ‖basisVarMonomial u w β‖ * ‖ρ β - κ β‖ ^ p ≤ 1 * ε ^ p :=
            mul_le_mul (norm_basisVarMonomial_le_one u hO hw β) (pow_le_pow_left₀ (norm_nonneg _) h1 p) (by positivity)
              zero_le_one
        _ = ε ^ p := one_mul _
    have h2 := norm_le_of_mem_closure_tateSubring_of_norm_sum_le hO hG hρL hε.le hS α
    have h3 : ‖κ α - ρ α‖ ≤ ε := by rw [← dist_eq_norm]; exact (hρd α).le
    have := IsUltrametricDist.norm_add_le_max (κ α - ρ α) (ρ α)
    rw [sub_add_cancel] at this
    exact this.trans (max_le h3 h2)
  by_contra hne
  have hpos : 0 < ‖κ α‖ := norm_pos_iff.2 hne
  have := hsmall (‖κ α‖ / 2) (by positivity)
  linarith

end

end Desingularization.LogResolution.DeckTransformations.TateSubring
