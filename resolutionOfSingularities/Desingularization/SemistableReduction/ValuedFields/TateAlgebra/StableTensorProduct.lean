import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TensorValuationBound
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation

theorem tensorProductStable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    TensorProductStable k p := by
  intro K P _ _ _ _ _ η n n' j m T hfin _ D
  intro r x y hx hy c hc
  classical
  set L := η.fieldRange.toSubfield with hL
  set c₁ := Real.sqrt c
  have hc₁ : 1 < c₁ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hc
  have hcc : c₁ * c₁ = c := Real.mul_self_sqrt (by linarith)
  obtain ⟨g, hspan, hii⟩ := exists_tensor_representation (k := k) T.vc T.nK D hc₁
  have hbd := valuation_le_bound T D (by linarith) g hii
  have hAL : ∀ z ∈ power p D L, z ∈ L := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := mem_pow.1 hz; exact L.pow_mem hw _
  have hAN : ∀ z ∈ power p D L, z ∈ power p D T.KK := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := mem_pow.1 hz
    obtain ⟨h, rfl⟩ := mem_subfield.1 hw
    exact mem_pow.2 ⟨_, T.L_le h, rfl⟩
  set S := ‖∑ s, x s * y s‖ with hSdef
  have hy'mem : ∀ {r' : ℕ} (y' : Fin r' → P) (b : Fin r' → Fin r → P), (∀ s' s, b s' s ∈ power p D L) →
      (∀ s', y' s' = ∑ s, b s' s * y s) → ∀ s', y' s' ∈ power p D T.KK := fun y' b hb hyb s' => by
    rw [hyb s']
    exact Subfield.sum_mem _ fun s _ => Subfield.mul_mem _ (hAN _ (hb s' s)) (hy s)
  have hx'mem : ∀ {r' : ℕ} (a : Fin r → Fin r' → P), (∀ s s', a s s' ∈ power p D L) →
      ∀ s', ∑ s, a s s' * x s ∈ L := fun a ha s' =>
    Subfield.sum_mem _ fun s _ => Subfield.mul_mem _ (hAL _ (ha s s')) (hx s)
  have hswap : ∀ {r' : ℕ} (a : Fin r → Fin r' → P) (y' : Fin r' → P),
      ∑ s', (∑ s, a s s' * x s) * y' s' = ∑ s, x s * ∑ s', a s s' * y' s' := fun a y' => by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  by_cases hS : S = 0
  · obtain ⟨r', y', a, b, ha, hb, hyb, hyy, hind⟩ := linearIndependent_basis (power p D L) y
    refine ⟨r', y', a, hy'mem y' b hb hyb, ha, fun s => ?_, fun s' => ?_⟩
    · rw [← hyy s, sub_self, norm_zero, zero_mul, hS, mul_zero]
    · have h0 : ∑ s', (∑ s, a s s' * x s) * y' s' = 0 := by
        rw [hswap]
        simp only [← hyy]
        exact norm_eq_zero.1 hS
      rw [valuation_tensor_eq_zero T D g hspan hbd y' (hy'mem y' b hb hyb) _ (hx'mem a ha) hind h0 s', norm_zero, zero_mul,
        hS, mul_zero]
  · have hS0 : 0 < S := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS)
    set M := ∑ s, ‖x s‖ + 1
    have hM : 0 < M := by positivity
    have hxM : ∀ s, ‖x s‖ ≤ M := fun s => by
      have := Finset.single_le_sum (f := fun s => ‖x s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
      linarith
    obtain ⟨r', y', a, b, ha, hb, hyb, hδ, horth⟩ := exists_approximation (A := power p D L) y (div_pos hS0 hM) hc₁
    have hrem : ∀ s, ‖y s - ∑ s', a s s' * y' s'‖ * ‖x s‖ ≤ S := fun s => by
      calc ‖y s - ∑ s', a s s' * y' s'‖ * ‖x s‖ ≤ S / M * M := by
            gcongr
            · exact hδ s
            · exact hxM s
        _ = S := div_mul_cancel₀ _ hM.ne'
    refine ⟨r', y', a, hy'mem y' b hb hyb, ha, fun s => ?_, fun s' => ?_⟩
    · calc _ ≤ S := hrem s
        _ ≤ c * S := le_mul_of_one_le_left hS0.le (by linarith)
    · have hsum : ‖∑ s', (∑ s, a s s' * x s) * y' s'‖ ≤ S := by
        rw [hswap]
        have e : ∑ s, x s * ∑ s', a s s' * y' s' =
            ∑ s, x s * y s + -∑ s, x s * (y s - ∑ s', a s s' * y' s') := by
          simp only [mul_sub, Finset.sum_sub_distrib]; ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
        rw [norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hS0.le fun s _ => ?_
        rw [norm_mul, mul_comm]; exact hrem s
      have := valuation_tensor_eq T D (by linarith) (by linarith) g hspan hbd y' (hy'mem y' b hb hyb) _ (hx'mem a ha)
        horth s'
      calc _ ≤ c₁ * c₁ * ‖∑ s', (∑ s, a s s' * x s) * y' s'‖ := this
        _ ≤ c₁ * c₁ * S := by gcongr
        _ = c * S := by rw [hcc]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
