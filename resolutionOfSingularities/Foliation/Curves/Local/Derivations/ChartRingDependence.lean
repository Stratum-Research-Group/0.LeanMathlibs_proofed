import Foliation.Curves.Local.Derivations.MonomialIdealOrder
import Foliation.Curves.Local.Derivations.HenselisedBlockRing

namespace Foliation.Curves.Local.Derivations

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem TowerChart.R_eq_of_data_eq_lt (c c' : TowerChart F T) (hbase : c.toBaseChart = c'.toBaseChart) (j : ℕ)
    (hj : ∀ p : T.Index, p.1.val < j → c.center p = c'.center p ∧ c.radius p = c'.radius p) :
    ∀ i ≤ j, c.stageRing i = c'.stageRing i := by
  intro i
  induction i with
  | zero => intro _; simp only [stageRing, hbase]
  | succ i ih =>
    intro hi
    by_cases hJ : i < T.numBlocks
    · simp only [stageRing, dif_pos hJ]
      rw [ih (by omega)]
      congr 2
      ext v
      simp only [Set.mem_range]
      have hu : ∀ t, c.normalizedCoord ⟨⟨i, hJ⟩, t⟩ = c'.normalizedCoord ⟨⟨i, hJ⟩, t⟩ := by
        intro t
        obtain ⟨h1, h2⟩ := hj ⟨⟨i, hJ⟩, t⟩ (by simp; omega)
        simp only [normalizedCoord, h1, h2]
      simp only [hu]
    · simp only [stageRing, dif_neg hJ]
      exact ih (by omega)

theorem TowerChart.mem_Rx_of_xpow_mul_mem_R (hF : F.IsMonomialFrame) (c : TowerChart F T) (hb : c.IsBaseChart) {C : ℝ}
    (hC : C ∈ c.lattice) {a : Ω} {j : ℕ} (h : F.valuePow C * a ∈ c.stageRing j) : a ∈ c.ringLocalizedMonomial j := by
  obtain ⟨m, hm⟩ := (Foliation.Curves.Local.Derivations.mem_addSubgroupClosure_range_iff_exists_int_sum c.exponent C).1 hC
  have hgam : ∀ i, c.exponent i ∈ divisibleValueGroup K := hb.exponent_mem
  set n : ℕ := ∑ i, (m i).toNat with hn
  have hmle : ∀ i, m i ≤ n := by
    intro i
    have h1 : (m i).toNat ≤ n := Finset.single_le_sum (f := fun i => (m i).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨n, ?_⟩

  have hxprod : c.monomialProd = F.valuePow (∑ i, c.exponent i) := by
    rw [Foliation.Curves.Local.Derivations.valuePow_sum hF _ _ fun i _ => hgam i]; rfl
  have hsumG : ∑ i, c.exponent i ∈ divisibleValueGroup K := Submodule.sum_mem _ fun i _ => hgam i
  have hCG : C ∈ divisibleValueGroup K := BaseChart.lat_le_divisibleValueGroup hb hC
  set δ : ℝ := ∑ i, ((n - (m i)).toNat : ℝ) * c.exponent i with hδ
  have hδeq : (n : ℝ) * ∑ i, c.exponent i = δ + C := by
    rw [hδ, ← hm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (((n : ℤ) - m i).toNat : ℤ) = (n : ℤ) - m i := Int.toNat_of_nonneg (by linarith [hmle i])
    have : ((((n : ℤ) - m i).toNat : ℤ) : ℝ) = ((n : ℤ) : ℝ) - ((m i : ℤ) : ℝ) := by
      rw [this]; push_cast; ring
    push_cast at this ⊢
    rw [this]; ring
  have hδcl : δ ∈ AddSubmonoid.closure (Set.range c.exponent) := by
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    rw [← nsmul_eq_mul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  have hδG : δ ∈ divisibleValueGroup K := (nonneg_and_mem_divisibleValueGroup_of_mem_exponent_closure c.toBaseChart hb hδcl).2
  have e : c.monomialProd ^ n * a = F.valuePow δ * (F.valuePow C * a) := by
    rw [hxprod, ← valuePow_natCast_mul hF hsumG, hδeq, hF.valuePow_add _ hδG _ hCG]; ring
  rw [e]
  exact Subalgebra.mul_mem _ (c.chartRing_monotone (Nat.zero_le j) (xpow_mem_baseRing_of_mem_exponent_closure hF c.toBaseChart hb hδcl)) h

end

end Foliation.Curves.Local.Derivations
