import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealValuation
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def spanQuotients (R : Subalgebra k K) (I : Set K) (f : K) : Submodule R K := Submodule.span R ((fun x => x / f) '' I)

def affineBlowupPositivePart (R : Subalgebra k K) (I : Set K) (f : K) : Submodule R K := ⨆ i : ℕ, spanQuotients R I f ^ (i + 1)

def affineBlowup (R : Subalgebra k K) (I : Set K) (f : K) : Subalgebra k K :=
  Algebra.adjoin k ((R : Set K) ∪ (fun x => x / f) '' I)

theorem pow_mul_mem_span_pow_of_mem_spanQuotients_pow {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ≠ 0) :
    ∀ m : ℕ, ∀ x ∈ spanQuotients R I f ^ m, f ^ m * x ∈ (Submodule.span R I ^ m : Submodule R K) := by
  intro m
  induction m with
  | zero => intro x hx; simpa using hx
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    have h1 : spanQuotients R I f ≤ (Submodule.span R I).comap (LinearMap.mulLeft R f) :=
      Submodule.span_le.2 fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        show f * (x / f) ∈ Submodule.span R I
        rw [mul_div_cancel₀ _ hf]; exact Submodule.subset_span hx
    have h2 : spanQuotients R I f ^ m * spanQuotients R I f ≤
        (Submodule.span R I ^ (m + 1)).comap (LinearMap.mulLeft R (f ^ (m + 1))) :=
      Submodule.mul_le.2 fun a ha b hb => by
        show f ^ (m + 1) * (a * b) ∈ (Submodule.span R I ^ (m + 1) : Submodule R K)
        have e : f ^ (m + 1) * (a * b) = (f ^ m * a) * (f * b) := by ring
        rw [e, pow_succ]
        exact Submodule.mul_mem_mul (ih a ha) (h1 hb)
    exact h2 hx

theorem spanQuotients_le_affineBlowupPositivePart (R : Subalgebra k K) (I : Set K) (f : K) : spanQuotients R I f ≤ affineBlowupPositivePart R I f := by
  have := le_iSup (fun i : ℕ => spanQuotients R I f ^ (i + 1)) 0
  unfold affineBlowupPositivePart; simpa using this

theorem affineBlowupPositivePart_mul_self_le (R : Subalgebra k K) (I : Set K) (f : K) : affineBlowupPositivePart R I f * affineBlowupPositivePart R I f ≤ affineBlowupPositivePart R I f := by
  unfold affineBlowupPositivePart
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [← pow_add]
  exact le_iSup_of_le (i + j + 1) (by rw [show i + 1 + (j + 1) = i + j + 1 + 1 by omega])

theorem one_sup_mul_sup_affineBlowupPositivePart_le (R : Subalgebra k K) (I : Set K) (f : K) {N : Submodule R K} (hN : N ≤ 1) :
    (1 ⊔ affineBlowupPositivePart R I f) * (N ⊔ affineBlowupPositivePart R I f) ≤ N ⊔ affineBlowupPositivePart R I f := by
  rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup, one_mul, one_mul]
  refine sup_le le_rfl (sup_le ?_ ((affineBlowupPositivePart_mul_self_le R I f).trans le_sup_right))
  exact (mul_le_mul' le_rfl hN).trans (by rw [mul_one]; exact le_sup_right)

theorem mem_one_sup_affineBlowupPositivePart {R : Subalgebra k K} {I : Set K} {f : K} {y : K} (hy : y ∈ affineBlowup R I f) :
    y ∈ (1 ⊔ affineBlowupPositivePart R I f : Submodule R K) := by
  have h1 : ∀ x ∈ R, x ∈ (1 ⊔ affineBlowupPositivePart R I f : Submodule R K) := fun x hx =>
    Submodule.mem_sup_left (Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩)
  have TT' := one_sup_mul_sup_affineBlowupPositivePart_le R I f (N := 1) le_rfl
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact h1 x hx
    · exact Submodule.mem_sup_right (spanQuotients_le_affineBlowupPositivePart R I f (Submodule.subset_span hx))
  | algebraMap c => exact h1 _ (R.algebraMap_mem c)
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact TT' (Submodule.mul_mem_mul hx hy)

def affineBlowupIdeal (R : Subalgebra k K) (I : Set K) (f : K) (N : Set K) : Ideal (affineBlowup R I f) :=
  Ideal.span {y : affineBlowup R I f | (y : K) ∈ (fun x => x / f) '' I ∪ N}

theorem mem_span_sup_affineBlowupPositivePart {R : Subalgebra k K} {I : Set K} {f : K} {N : Set K} (hN : N ⊆ (R : Set K)) {y : affineBlowup R I f}
    (hy : y ∈ affineBlowupIdeal R I f N) : (y : K) ∈ (Submodule.span R N ⊔ affineBlowupPositivePart R I f : Submodule R K) := by
  have hN1 : Submodule.span R N ≤ 1 :=
    Submodule.span_le.2 fun x hx => Submodule.mem_one.2 ⟨⟨x, hN hx⟩, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases (hx : (x : K) ∈ (fun x => x / f) '' I ∪ N) with hx | hx
    · exact Submodule.mem_sup_right (spanQuotients_le_affineBlowupPositivePart R I f (Submodule.subset_span hx))
    · exact Submodule.mem_sup_left (Submodule.subset_span hx)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    show (a : K) * (x : K) ∈ _
    exact one_sup_mul_sup_affineBlowupPositivePart_le R I f hN1 (Submodule.mul_mem_mul (mem_one_sup_affineBlowupPositivePart a.2) hx)

theorem exists_pow_mul_eq_sum_of_mem_positivePart {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ≠ 0) {q : K} (hq : q ∈ affineBlowupPositivePart R I f) :
    ∃ n : ℕ, ∃ c : ℕ → K, (∀ i, c i ∈ (Submodule.span R I ^ i : Submodule R K)) ∧
      f ^ n * q = ∑ i ∈ Finset.range n, c (n - i) * f ^ i := by
  have hP : ∃ n : ℕ, ∃ g : ℕ → K, (∀ i, g i ∈ spanQuotients R I f ^ (i + 1)) ∧ (∀ i, n ≤ i → g i = 0) ∧
      q = ∑ i ∈ Finset.range n, g i := by
    refine Submodule.iSup_induction (fun i : ℕ => spanQuotients R I f ^ (i + 1))
      (motive := fun q => ∃ n : ℕ, ∃ g : ℕ → K, (∀ i, g i ∈ spanQuotients R I f ^ (i + 1)) ∧ (∀ i, n ≤ i → g i = 0) ∧
        q = ∑ i ∈ Finset.range n, g i) hq ?_ ?_ ?_
    · intro m x hx
      refine ⟨m + 1, fun i => if i = m then x else 0, fun i => ?_, fun i hi => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · subst h; exact hx
        · exact Submodule.zero_mem _
      · dsimp only; rw [if_neg (by omega)]
      · simp
    · exact ⟨0, fun _ => 0, fun _ => Submodule.zero_mem _, fun _ _ => rfl, by simp⟩
    · rintro x y ⟨n1, g1, a1, b1, rfl⟩ ⟨n2, g2, a2, b2, rfl⟩
      refine ⟨max n1 n2, g1 + g2, fun i => Submodule.add_mem _ (a1 i) (a2 i), fun i hi => ?_, ?_⟩
      · simp [b1 i (by omega), b2 i (by omega)]
      · rw [Pi.add_def, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi =>
            b1 i (by simpa using hi)
        · exact Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi =>
            b2 i (by simpa using hi)
  obtain ⟨n, g, hg, -, rfl⟩ := hP
  refine ⟨n, fun j => if j = 0 then 0 else f ^ j * g (j - 1), fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact Submodule.zero_mem _
    · have h' := hg (j - 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at h'
      exact pow_mul_mem_span_pow_of_mem_spanQuotients_pow hf j _ h'
  · rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    dsimp only
    rw [if_neg (by omega), show n - i - 1 = n - 1 - i by omega]
    rw [show f ^ n = f ^ (n - i) * f ^ i by rw [← pow_add, Nat.sub_add_cancel hi'.le]]
    ring

theorem zero_mem_integralClosureIdeal (R : Subalgebra k K) (I : Set K) : (0 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I :=
  ⟨1, fun _ => 0, one_pos, fun _ => Submodule.zero_mem _, by simp⟩

theorem affineBlowupIdeal_ne_top_of_not_mem {R : Subalgebra k K} {I : Set K} {f : K} {N : Set K} (hN : N ⊆ (R : Set K))
    (hu : ∀ e ∈ Submodule.span R N, IsUnitIn R (1 - e)) (hf : f ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) : affineBlowupIdeal R I f N ≠ ⊤ := by
  intro hJ
  have f0 : f ≠ 0 := fun e => hf (e ▸ zero_mem_integralClosureIdeal R I)
  have h1 := mem_span_sup_affineBlowupPositivePart hN (hJ ▸ Submodule.mem_top : (1 : affineBlowup R I f) ∈ affineBlowupIdeal R I f N)
  obtain ⟨e, he, q, hq, hsum⟩ := Submodule.mem_sup.1 h1
  have hsum' : e + q = 1 := by simpa using hsum
  have hU := hu e he
  have hqe : q = 1 - e := by linear_combination hsum'
  obtain ⟨n, c, hc, heq⟩ := exists_pow_mul_eq_sum_of_mem_positivePart f0 hq
  apply hf
  have u0 : (1 - e) ≠ 0 := hU.2.1
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty] at heq
      exact absurd (hqe ▸ heq) u0
    · exact h
  refine ⟨n, fun j => -((1 - e)⁻¹ * c j), n0, fun j => ?_, ?_⟩
  · have := Submodule.smul_mem _ (⟨(1 - e)⁻¹, hU.2.2⟩ : R) (hc j)
    exact Submodule.neg_mem _ this
  · have : ∑ i ∈ Finset.range n, -((1 - e)⁻¹ * c (n - i)) * f ^ i = -((1 - e)⁻¹ * (f ^ n * q)) := by
      rw [heq, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hqe, mul_comm (f ^ n), ← mul_assoc, inv_mul_cancel₀ u0, one_mul]
    ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
