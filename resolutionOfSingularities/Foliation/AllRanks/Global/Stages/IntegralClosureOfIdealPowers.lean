import Foliation.AllRanks.Global.Stages.NextChartFractionsReduction

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem span_pow_div_pow_mem {C L : Subalgebra k E} (hCL : C ≤ L) {G : Set E} {d : E}
    (hG : ∀ y ∈ G, y / d ∈ L) : ∀ (i : ℕ), ∀ w ∈ ((Submodule.span C G) ^ i : Submodule C E), w / d ^ i ∈ L := by
  intro i
  induction i with
  | zero =>
    intro w hw
    rw [pow_zero] at hw
    rw [pow_zero, div_one]
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hw
    exact hCL y.2
  | succ m ih =>
    intro w hw
    rw [pow_succ] at hw
    exact Submodule.mul_induction_on (C := fun w => w / d ^ (m + 1) ∈ L) hw
      (fun a ha b hb => by
        have h1 := ih a ha
        have h2 : b / d ∈ L := div_mem_of_mem_spanIn hCL hb hG
        show a * b / d ^ (m + 1) ∈ L
        rw [pow_succ, ← div_mul_div_comm]
        exact L.mul_mem h1 h2)
      (fun a b ha hb => by
        show (a + b) / d ^ (m + 1) ∈ L
        rw [add_div]; exact L.add_mem ha hb)

theorem isIntegral_div_of_mem_icl {C L : Subalgebra k E} {G : Set E} {d z : E} (hd : d ≠ 0) (hz : z ∈ integralClosureIdeal C G)
    (hpow : ∀ (i : ℕ), ∀ w ∈ ((Submodule.span C G) ^ i : Submodule C E), w / d ^ i ∈ L) :
    IsIntegral L (z / d) := by
  obtain ⟨n, cf, hn, hcf, heq⟩ := hz
  let a : ℕ → L := fun i => ⟨cf (n - i) / d ^ (n - i), hpow _ _ (hcf _)⟩
  have hdeg : Polynomial.degree (∑ i ∈ Finset.range n, Polynomial.C (a i) * Polynomial.X ^ i : Polynomial L) <
      (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 (fun i hi => ?_)
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  refine ⟨(Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (a i) * Polynomial.X ^ i : Polynomial L),
    Polynomial.monic_X_pow_add hdeg, ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have hval : ∀ i, algebraMap L E (a i) = cf (n - i) / d ^ (n - i) := fun _ => rfl
  simp only [hval]
  have key : d ^ n * ((z / d) ^ n + ∑ i ∈ Finset.range n, cf (n - i) / d ^ (n - i) * (z / d) ^ i) =
      z ^ n + ∑ i ∈ Finset.range n, cf (n - i) * z ^ i := by
    rw [mul_add, Finset.mul_sum, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hd)]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hle : i ≤ n := (Finset.mem_range.1 hi).le
    have hdn : d ^ n = d ^ (n - i) * d ^ i := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hdn, div_pow]
    field_simp
  rw [heq] at key
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (pow_ne_zero _ hd)
  · exact h

theorem mem_icl_of_mem_span {C : Subalgebra k E} {G : Set E} {y : E} (hy : y ∈ Submodule.span C G) : y ∈ integralClosureIdeal C G := by
  classical
  refine ⟨1, fun i => if i = 1 then -y else 0, one_pos, fun i => ?_, ?_⟩
  · by_cases h : i = 1
    · subst h
      simp only [if_true, pow_one]
      exact Submodule.neg_mem _ hy
    · simp only [h, if_false]
      exact Submodule.zero_mem _
  · simp

section Loc

variable (O S1 : Subalgebra k E) (hS1O : S1 ≤ O) (M : Ideal S1) (hM : M.IsPrime)
  (hnotM : ∀ y : S1, y ∉ M ↔ ((y : E) ≠ 0 ∧ (y : E)⁻¹ ∈ O))

include hM in
theorem mem_locE_iff_exists_div_of_not_mem (y : E) : y ∈ locE S1 M ↔ ∃ t w : S1, w ∉ M ∧ y = (t : E) / (w : E) := by
  rw [show locE S1 M = localizationAt S1 M from rfl, localizationAt_inverses_eq_localizationAt_fractions S1 M hM]
  exact Local.Slicing.mem_localizationAt_iff S1 M hM y

theorem integralClosure_le_locE : S1 ≤ locE S1 M := fun x hx => Algebra.subset_adjoin (Or.inl hx)

include hnotM in
theorem inv_mem_locE_of_inv_mem {w : S1} (hw0 : (w : E) ≠ 0) (hwO : (w : E)⁻¹ ∈ O) : (w : E)⁻¹ ∈ locE S1 M :=
  Algebra.subset_adjoin (Or.inr ⟨w, (hnotM w).2 ⟨hw0, hwO⟩, rfl⟩)

include hS1O hnotM in
theorem locE_integralClosure_le : locE S1 M ≤ O := by
  refine Algebra.adjoin_le (Set.union_subset hS1O ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact ((hnotM y).1 hy).2

include hM hnotM hS1O in

theorem inv_mem_locE_of_mem_locE_of_inv_mem {y : E} (hy : y ∈ locE S1 M) (hy0 : y ≠ 0) (hyO : y⁻¹ ∈ O) : y⁻¹ ∈ locE S1 M := by
  obtain ⟨t, w, hwM, rfl⟩ := (mem_locE_iff_exists_div_of_not_mem S1 M hM y).1 hy
  obtain ⟨hw0, hwO⟩ := (hnotM w).1 hwM
  have ht0 : (t : E) ≠ 0 := by intro h; apply hy0; rw [h, zero_div]
  have htO : (t : E)⁻¹ ∈ O := by
    have e1 : (t : E)⁻¹ = ((t : E) / (w : E))⁻¹ * (w : E)⁻¹ := by
      field_simp
    rw [e1]; exact O.mul_mem hyO hwO
  rw [inv_div, div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (integralClosure_le_locE S1 M w.2) (inv_mem_locE_of_inv_mem O S1 M hnotM ht0 htO)

include hM hnotM in

theorem mem_locE_of_isIntegral_of_mem_field (L : IntermediateField k E) (R1 : Subalgebra k E) (hR1S1 : R1 ≤ S1)
    (hS1def : S1 = (integralClosure R1 E).restrictScalars k ⊓ L.toSubalgebra) {y : E} (hyL : y ∈ L)
    (hyi : IsIntegral (locE S1 M) y) : y ∈ locE S1 M := by
  have heqL : locE S1 M = Statement.RationalCharts.localizationAt S1 M := localizationAt_inverses_eq_localizationAt_fractions S1 M hM
  rw [heqL] at hyi ⊢
  let _ : Algebra S1 (Statement.RationalCharts.localizationAt S1 M) := (Subalgebra.inclusion (Local.Slicing.le_localizationAt S1 M hM)).toRingHom.toAlgebra
  have := Local.Slicing.isLocalization_localizationAt S1 M hM
  have : IsScalarTower S1 (Statement.RationalCharts.localizationAt S1 M) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨w, hw⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M.primeCompl y hyi
  have hsm : ((⟨w, hw⟩ : M.primeCompl) • y) = (w : E) * y := by
    rw [Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [hsm] at hm
  have hint : ∀ z ∈ S1, IsIntegral R1 z := by
    intro z hz; rw [hS1def] at hz; exact hz.1
  have hsubL : ∀ z ∈ S1, z ∈ L := by
    intro z hz; rw [hS1def] at hz; exact hz.2
  have hmem : ∀ z : E, IsIntegral R1 z → z ∈ L → z ∈ S1 := by
    intro z h1 h2; rw [hS1def]; exact ⟨h1, h2⟩
  have hwL : (w : E) ∈ L := hsubL _ w.2
  have hwy : (w : E) * y ∈ S1 :=
    hmem _ (isIntegral_trans_subalgebra hR1S1 hint hm) (L.mul_mem hwL hyL)
  have hw0 : (w : E) ≠ 0 := ((hnotM w).1 hw).1
  refine (Local.Slicing.mem_localizationAt_iff S1 M hM y).2 ⟨⟨_, hwy⟩, w, hw, ?_⟩
  show y = (w : E) * y / (w : E)
  field_simp

end Loc

end

end Foliation.AllRanks.Global.Stages

end
