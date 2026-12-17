import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ModuleNorm
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {N : (Fin j → P) → ℝ}

lemma exists_not_mem_span {k : ℕ} (hk : k < j) (ω : Fin k → Fin j → P) :
    ∃ v : Fin j → P, ∀ c : Fin k → P, v ≠ ∑ i, c i • ω i := by
  by_contra hcon
  push Not at hcon
  have htop : Submodule.span P (Set.range ω) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := hcon v
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 := finrank_range_le_card (R := P) ω
  rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
  omega

lemma orthonormal_extend (hN : IsModuleNorm N) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    {k : ℕ} (hk : k < j) {ω : Fin k → Fin j → P} (hω : orthonormalBasis N ω) :
    ∃ ω' : Fin (k + 1) → Fin j → P, orthonormalBasis N ω' := by
  obtain ⟨v, hv⟩ := exists_not_mem_span hk ω
  obtain ⟨c₀, hc₀⟩ := exists_norm_sub_minimal hN hsph hω v
  set u := v - ∑ i, c₀ i • ω i with hu_def
  have hu : u ≠ 0 := fun h => hv c₀ (sub_eq_zero.1 h)
  have hr := hN.pos u hu
  obtain ⟨a, ha⟩ := honto (N u)⁻¹ (inv_nonneg.2 hr.le)
  refine ⟨Fin.snoc ω (a • u), fun c => ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set c' : Fin k → P := Fin.init c with hc'_def
  have hc' : ∀ i, c (Fin.castSucc i) = c' i := fun i => rfl
  simp only [hc']
  set w := ∑ i, c' i • ω i with hw_def
  set t := c (Fin.last k) * a with ht_def
  have e1 : c (Fin.last k) • (a • u) = t • u := by rw [smul_smul]
  rw [e1, norm_snoc_eq_max c]
  have hNt : N (t • u) = ‖c (Fin.last k)‖ := by
    rw [hN.smul, norm_mul, ha, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  have key : N (t • u) ≤ N (w + t • u) := by
    by_cases ht : t = 0
    · rw [ht, zero_smul, hN.zero]; exact hN.nonneg _
    · have e3 : v - ∑ i, (c₀ i - t⁻¹ * c' i) • ω i = u + t⁻¹ • w := by
        rw [sum_sub_sum]
        simp only [mul_smul, ← Finset.smul_sum]
        rw [hu_def, hw_def]; abel
      have e2 : w + t • u = t • (v - ∑ i, (c₀ i - t⁻¹ * c' i) • ω i) := by
        rw [e3, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
      rw [e2, hN.smul, hN.smul]
      exact mul_le_mul_of_nonneg_left (hc₀ _) (norm_nonneg _)
  have hw : N w = ‖c'‖ := hω c'
  apply le_antisymm
  · rw [← hw, ← hNt]; exact hN.add _ _
  · rw [← hw, ← hNt]
    refine max_le ?_ key
    calc N w = N ((w + t • u) - t • u) := by rw [add_sub_cancel_right]
      _ ≤ max (N (w + t • u)) (N (t • u)) := hN.sub _ _
      _ ≤ N (w + t • u) := max_le le_rfl key

lemma exists_orthonormal (hN : IsModuleNorm N) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) : ∀ k ≤ j, ∃ ω : Fin k → Fin j → P, orthonormalBasis N ω := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun c => ?_⟩
    rw [Subsingleton.elim c 0, norm_zero, Finset.univ_eq_empty, Finset.sum_empty, hN.zero]
  | succ k ih =>
    intro hk
    obtain ⟨ω, hω⟩ := ih (by omega)
    exact orthonormal_extend hN hsph honto (by omega) hω

lemma orthonormal_span (hN : IsModuleNorm N) {ω : Fin j → Fin j → P} (hω : orthonormalBasis N ω) (x : Fin j → P) :
    ∃ c : Fin j → P, x = ∑ i, c i • ω i := by
  have hli : LinearIndependent P ω := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h := hω g
    rw [hg, hN.zero] at h
    have h0 : g = 0 := norm_eq_zero.1 h.symm
    simp [h0]
  let b := basisOfLinearIndependentOfCardEqFinrank' ω hli (by simp)
  refine ⟨b.repr x, ?_⟩
  have := (b.sum_repr x).symm
  simpa [b] using this

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField
