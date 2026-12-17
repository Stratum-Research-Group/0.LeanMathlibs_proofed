import Foliation.Curves.Local.Derivations.PowerSeriesLocalMap
import Foliation.Curves.Local.Derivations.MonomialIndependence

namespace Foliation.Curves.Local.Derivations

open Polynomial

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem forall_exists_nat_eq_mul_of_pos_weighted_sums {r : ℕ} (N : ℕ) (hN : 0 < N) (m : Fin r → ℤ)
    (H : ∀ e : Fin r → ℕ, (∀ i, 1 ≤ e i) → ∃ t : ℕ, ∑ i, (e i : ℤ) * m i = N * t) :
    ∀ i, ∃ n : ℕ, m i = N * n := by
  intro i
  classical
  have hsum : ∀ L : ℕ, ∑ j, (((if j = i then L + 1 else 1 : ℕ)) : ℤ) * m j =
      (∑ j, m j) + L * m i := by
    intro L
    have : ∀ j, (((if j = i then L + 1 else 1 : ℕ)) : ℤ) * m j =
        m j + (if j = i then (L : ℤ) * m j else 0) := by
      intro j; split_ifs <;> push_cast <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have he : ∀ L : ℕ, ∀ j, 1 ≤ (if j = i then L + 1 else 1 : ℕ) := by
    intro L j; split_ifs <;> omega
  have hpos : ∀ L : ℕ, 0 ≤ (∑ j, m j) + L * m i := by
    intro L
    obtain ⟨t, ht⟩ := H _ (he L)
    rw [← hsum L, ht]; positivity
  have hmi : 0 ≤ m i := by
    by_contra hneg
    push Not at hneg
    have := hpos ((∑ j, m j).natAbs + 1)
    have h1 : ((((∑ j, m j).natAbs + 1 : ℕ)) : ℤ) * m i ≤ -(((∑ j, m j).natAbs + 1 : ℕ) : ℤ) := by
      have : m i ≤ -1 := by omega
      nlinarith
    have h2 : -(((∑ j, m j).natAbs : ℕ) : ℤ) ≤ ∑ j, m j := by
      rw [Int.natCast_natAbs]; exact neg_abs_le _
    have h3 : ∑ j, m j ≤ |∑ j, m j| := le_abs_self _
    push_cast at h1 h2 this
    linarith
  obtain ⟨t0, ht0⟩ := H (fun _ => 1) (fun _ => le_rfl)
  obtain ⟨t1, ht1⟩ := H _ (he 1)
  rw [hsum 1] at ht1
  simp only [Nat.cast_one, one_mul] at ht0 ht1
  have hdiv : (N : ℤ) ∣ m i := ⟨(t1 : ℤ) - t0, by rw [mul_sub, ← ht1, ← ht0]; push_cast; ring⟩
  obtain ⟨c, hc⟩ := hdiv
  have hc0 : 0 ≤ c := by
    have h0 : (0 : ℤ) ≤ N * c := hc ▸ hmi
    have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
    by_contra hneg
    have : (N : ℤ) * c < 0 := mul_neg_of_pos_of_neg hNpos (lt_of_not_ge hneg)
    linarith
  exact ⟨c.toNat, by rw [hc, Int.toNat_of_nonneg hc0]⟩

theorem exponent_mem_closure_of_xpow_mem_henselisation (hF : F.IsMonomialFrame) (b : BaseChart F) (hb : b.IsBaseChart)
    (hκ1 : ∀ c ∈ b.residueField, c ≠ 0 → ‖c‖ = 1)
    {ι : Type} (u : ι → Ω) (hu : ∀ i, ‖u i‖ < 1)
    (hind : AlgebraicIndependent b.residueField (Sum.elim b.monomial u))
    (U : Set Ω) (hU : U = Set.range u) (R : Subalgebra k Ω)
    (hR : IsHenselizationOf (Algebra.adjoin k ((b.residueField : Set Ω) ∪ Set.range b.monomial ∪ U)) R)
    {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hz : F.valuePow γ ∈ R) :
    γ ∈ AddSubmonoid.closure (Set.range b.exponent) := by
  classical
  obtain ⟨N, hN, m, hm⟩ := Foliation.Curves.Local.Derivations.exists_nat_mul_eq_int_sum_baseChart_exponent hF b hb hγ
  set z : Fin F.valueRank ⊕ ι → Ω := Sum.elim b.monomial u with hzdef
  have hxp1 : ∀ i, ‖b.monomial i‖ < 1 := by
    intro i
    have hne := hF.valuePow_ne_zero _ (hb.exponent_mem i)
    have hv := hF.addValReal_valuePow _ (hb.exponent_mem i)
    have hpos := hb.exponent_pos i
    unfold addValReal at hv
    have h0 : 0 < ‖F.valuePow (b.exponent i)‖ := norm_pos_iff.2 hne
    have : Real.log ‖F.valuePow (b.exponent i)‖ < 0 := by linarith
    exact (Real.log_neg_iff h0).1 this
  have hz1 : ∀ i, ‖z i‖ < 1 := by
    intro i; cases i with
    | inl i => exact hxp1 i
    | inr i => exact hu i
  set S := Algebra.adjoin k ((b.residueField : Set Ω) ∪ Set.range b.monomial ∪ U) with hSdef
  have hS : ∀ s ∈ S, ∃ P : MvPolynomial (Fin F.valueRank ⊕ ι) b.residueField, MvPolynomial.aeval z P = s := by
    intro s hs
    have hle : S ≤ ((MvPolynomial.aeval z : MvPolynomial (Fin F.valueRank ⊕ ι) b.residueField →ₐ[b.residueField] Ω).restrictScalars k).range := by
      rw [hSdef, Algebra.adjoin_le_iff]
      rintro x ((hx | ⟨i, rfl⟩) | hx)
      · exact ⟨MvPolynomial.C ⟨x, hx⟩, by simp [IntermediateField.algebraMap_apply]⟩
      · exact ⟨MvPolynomial.X (Sum.inl i), by simp [z]⟩
      · rw [hU] at hx
        obtain ⟨i, rfl⟩ := hx
        exact ⟨MvPolynomial.X (Sum.inr i), by simp [z]⟩
    obtain ⟨P, hP⟩ := hle hs
    exact ⟨P, hP⟩

  have key : ∀ e : Fin F.valueRank → ℕ, (∀ i, 1 ≤ e i) → ∃ t : ℕ, ∑ i, (e i : ℤ) * m i = N * t := by
    intro e he
    let g : Fin F.valueRank ⊕ ι → PowerSeries b.residueField :=
      Sum.elim (fun i => PowerSeries.X ^ (e i)) (fun _ => 0)
    have hg : ∀ i, PowerSeries.constantCoeff (g i) = 0 := by
      intro i; cases i with
      | inl i =>
        simp only [g, Sum.elim_inl, _root_.map_pow, PowerSeries.constantCoeff_X]
        exact zero_pow (by have := he i; omega)
      | inr i => simp [g]
    obtain ⟨φ, hφloc, hφ⟩ := exists_localAlgHom_powerSeries_of_norm_lt_one b.residueField hκ1 z hz1 hind g hg S hS
    let _ := powerSeries_henselian b.residueField
    obtain ⟨ψ, ⟨_, hψ⟩, _⟩ := hR.2.2 (PowerSeries b.residueField) φ hφloc

    have hxpS : ∀ i, b.monomial i ∈ S := fun i =>
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    let W : R := ⟨F.valuePow γ, hz⟩
    let Xr : Fin F.valueRank → R := fun i => ⟨b.monomial i, hR.1 (hxpS i)⟩
    have hψX : ∀ i, ψ (Xr i) = PowerSeries.X ^ (e i) := by
      intro i
      rw [hψ ⟨b.monomial i, hxpS i⟩ (Xr i) rfl, hφ ⟨b.monomial i, hxpS i⟩ (MvPolynomial.X (Sum.inl i))
        (by simp [z])]
      simp [g]
    let am : Fin F.valueRank → ℕ := fun i => (m i).toNat
    let bm : Fin F.valueRank → ℕ := fun i => (-m i).toNat
    have hab : ∀ i, (am i : ℤ) = m i + bm i := by
      intro i; simp only [am, bm]; omega

    have hGN : (N : ℝ) * γ ∈ divisibleValueGroup K := natCast_mul_mem_divisibleValueGroup hγ N
    have hid : F.valuePow γ ^ N * ∏ i, b.monomial i ^ bm i = ∏ i, b.monomial i ^ am i := by
      rw [BaseChart.prod_xp_pow hF hb, BaseChart.prod_xp_pow hF hb, ← valuePow_natCast_mul hF hγ, hm,
        ← hF.valuePow_add]
      · congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hab i
        have : ((am i : ℤ) : ℝ) = ((m i : ℤ) : ℝ) + ((bm i : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢
        rw [this]; ring
      · exact Submodule.sum_mem _ fun i _ => intCast_mul_mem_divisibleValueGroup (hb.exponent_mem i) _
      · exact Submodule.sum_mem _ fun i _ => natCast_mul_mem_divisibleValueGroup (hb.exponent_mem i) _
    have hidR : W ^ N * ∏ i, Xr i ^ bm i = ∏ i, Xr i ^ am i := by
      apply Subtype.ext
      simpa [W, Xr] using hid
    have hps := congrArg ψ hidR
    simp only [_root_.map_mul, _root_.map_pow, _root_.map_prod, hψX, ← pow_mul] at hps
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hps
    have hWne : ψ W ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega), zero_mul] at hps
      exact pow_ne_zero _ PowerSeries.X_ne_zero hps.symm
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (ψ W).order = t := by
      have : (ψ W).order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
      exact ENat.ne_top_iff_exists.1 this |>.imp fun t ht => ht.symm
    have hord := congrArg PowerSeries.order hps
    rw [PowerSeries.order_mul, PowerSeries.order_pow, PowerSeries.order_X_pow,
      PowerSeries.order_X_pow, ht] at hord
    have hnat : N * t + ∑ i, e i * bm i = ∑ i, e i * am i := by
      have : ((N * t + ∑ i, e i * bm i : ℕ) : ℕ∞) = ((∑ i, e i * am i : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, Nat.cast_mul, ← hord, nsmul_eq_mul]
      exact_mod_cast this
    refine ⟨t, ?_⟩
    have : ((N * t + ∑ i, e i * bm i : ℕ) : ℤ) = ((∑ i, e i * am i : ℕ) : ℤ) := by rw [hnat]
    push_cast at this
    have h2 : ∑ i, (e i : ℤ) * (am i : ℤ) = ∑ i, (e i : ℤ) * m i + ∑ i, (e i : ℤ) * (bm i : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hab i]; ring
    linarith
  obtain ⟨n, hn⟩ := Classical.axiomOfChoice (forall_exists_nat_eq_mul_of_pos_weighted_sums N hN m key)
  have hγeq : γ = ∑ i, (n i : ℝ) * b.exponent i := by
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_left_cancel₀ hNne
    rw [hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hn i]; push_cast; ring
  rw [hγeq]
  refine AddSubmonoid.sum_mem _ fun i _ => ?_
  rw [← nsmul_eq_mul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

end

end Foliation.Curves.Local.Derivations
