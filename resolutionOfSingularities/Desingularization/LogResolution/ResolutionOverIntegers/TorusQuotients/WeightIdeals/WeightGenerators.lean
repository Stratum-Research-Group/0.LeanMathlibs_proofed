import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpecComap
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension LaurentPolynomial
universe u
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type*} [Fintype ι]

theorem prod_zpow_eq_zpow_sum {x : K'} (hx : x ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ t ∈ s, x ^ e t = x ^ (∑ t ∈ s, e t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

theorem prod_pow_eq_map_prod_mul_pow (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (a : ι → ℕ) :
    ∏ t, h t ^ a t = i (∏ t, η t ^ a t) * μ ^ (∑ t, (a t : ℤ) * d t) := by
  simp_rw [hh, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  congr 1
  rw [← prod_zpow_eq_zpow_sum hμ]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

def weightZeroRatio (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (t : ι) : K' := h t ^ M * u ^ (-d t)

def weightGenerators (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (l : ℤ) : Set K' :=
  {x | ∃ r : ι → ℕ, (∀ t, r t < M) ∧ (M : ℤ) ∣ l - ∑ t, (r t : ℤ) * d t ∧
    x = u ^ ((l - ∑ t, (r t : ℤ) * d t) / M) * ∏ t, h t ^ r t}

theorem weightGenerators_finite (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (l : ℤ) : (weightGenerators h d u M l).Finite := by
  classical
  refine (Set.finite_range fun r : ι → Fin M =>
    u ^ ((l - ∑ t, ((r t : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (r t : ℕ)).subset ?_
  rintro x ⟨r, hr, -, rfl⟩
  exact ⟨fun t => ⟨r t, hr t⟩, rfl⟩

theorem prod_pow_eq_prod_weightZeroRatio_mul {h : ι → K'} {d : ι → ℤ} {u : K'} (hu0 : u ≠ 0) {M : ℕ} (hM : 0 < M) (α : ι → ℕ) (l : ℤ)
    (hw : ∑ t, (α t : ℤ) * d t = l) :
    (M : ℤ) ∣ l - ∑ t, ((α t % M : ℕ) : ℤ) * d t ∧
    ∏ t, h t ^ α t = (∏ t, weightZeroRatio h d u M t ^ (α t / M)) *
      (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M)) := by
  have key : l - ∑ t, ((α t % M : ℕ) : ℤ) * d t = M * ∑ t, ((α t / M : ℕ) : ℤ) * d t := by
    rw [← hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : ((α t : ℕ) : ℤ) = M * ((α t / M : ℕ) : ℤ) + ((α t % M : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (α t) M).symm
    rw [h1]; ring
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨⟨_, key⟩, ?_⟩
  rw [key, Int.mul_ediv_cancel_left _ hM']
  have ht : ∀ t, h t ^ α t = weightZeroRatio h d u M t ^ (α t / M) * u ^ (((α t / M : ℕ) : ℤ) * d t) *
      h t ^ (α t % M) := by
    intro t
    have e1 : weightZeroRatio h d u M t * u ^ d t = h t ^ M := by
      rw [weightZeroRatio, mul_assoc, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
    conv_lhs => rw [← Nat.div_add_mod (α t) M]
    rw [pow_add, pow_mul, ← e1, mul_pow, ← zpow_natCast (u ^ d t), ← zpow_mul, mul_comm (d t)]
  simp_rw [ht, Finset.prod_mul_distrib]
  rw [prod_zpow_eq_zpow_sum hu0]
  ring

theorem mem_span_weightGenerators (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : IsTranscendentalOverImage i μ)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    {M : ℕ} (hM : 0 < M) {u : K'} (hu0 : u ≠ 0) (l : ℤ) (F : K)
    (hf : i F * μ ^ l ∈ Algebra.adjoin k (Set.range h)) (B : Subalgebra k K')
    (hB : ∀ t, weightZeroRatio h d u M t ∈ B) : i F * μ ^ l ∈ Submodule.span B (weightGenerators h d u M l) := by
  classical
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨p, hp⟩ := hf
  let w : (ι →₀ ℕ) → ℤ := fun α => ∑ t, (α t : ℤ) * d t
  let g : (ι →₀ ℕ) → K := fun α => algebraMap k K (p.coeff α) * ∏ t, η t ^ α t
  have hterm : ∀ α : ι →₀ ℕ, algebraMap k K' (p.coeff α) * ∏ t, h t ^ α t = i (g α) * μ ^ (w α) := by
    intro α
    rw [prod_pow_eq_map_prod_mul_pow i hμ hh, map_mul, AlgHom.commutes]
    ring
  have hsum : laurentEval i μ hμ (∑ α ∈ p.support, AddMonoidAlgebra.single (w α) (g α)) =
      laurentEval i μ hμ (AddMonoidAlgebra.single l F) := by
    rw [map_sum, laurentEval_single]
    simp_rw [laurentEval_single]
    rw [← hp]
    change _ = MvPolynomial.eval₂ (algebraMap k K') h p
    rw [MvPolynomial.eval₂_eq']
    exact Finset.sum_congr rfl fun α _ => (hterm α).symm
  have heq := laurentEval_injective i μ hμ ht hsum
  have hF : F = ∑ α ∈ p.support, if w α = l then g α else 0 := by
    have := congrArg (fun x : K[T;T⁻¹] => x.coeff l) heq
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at this
    rw [this, if_pos trivial]
  have hval : i F * μ ^ l = ∑ α ∈ p.support,
      if w α = l then algebraMap k K' (p.coeff α) * ∏ t, h t ^ α t else 0 := by
    rw [hF, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with hα
    · rw [hterm, hα]
    · simp
  rw [hval]
  refine Submodule.sum_mem _ fun α _ => ?_
  split_ifs with hα
  · obtain ⟨hdvd, hfac⟩ := prod_pow_eq_prod_weightZeroRatio_mul (h := h) hu0 hM α l hα
    rw [hfac]
    have hP : algebraMap k K' (p.coeff α) * ∏ t, weightZeroRatio h d u M t ^ (α t / M) ∈ B :=
      B.mul_mem (B.algebraMap_mem _) (Subalgebra.prod_mem _ fun t _ => B.pow_mem (hB t) _)
    have e : algebraMap k K' (p.coeff α) * ((∏ t, weightZeroRatio h d u M t ^ (α t / M)) *
        (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M))) =
        (⟨_, hP⟩ : B) • (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M)) := by
      rw [Subalgebra.smul_def]; simp only; ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fun t => α t % M, fun t => Nat.mod_lt _ hM, hdvd, rfl⟩)
  · exact Submodule.zero_mem _

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
