import Foliation.AllRanks.Global.Stages.ChartLocalFiniteness
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification

universe u

namespace BasicOpenIdeals

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem zero_mem_idealSet {B : Subalgebra k E} (I : Ideal B) : (0 : E) ∈ idealSet I :=
  ⟨0, I.zero_mem, rfl⟩

theorem add_mem_idealSet {B : Subalgebra k E} (I : Ideal B) {x y : E} (hx : x ∈ idealSet I) (hy : y ∈ idealSet I) :
    x + y ∈ idealSet I := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, I.add_mem ha hb, rfl⟩

theorem mul_mem_idealSet {B : Subalgebra k E} (I : Ideal B) {c x : E} (hc : c ∈ B) (hx : x ∈ idealSet I) :
    c * x ∈ idealSet I := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨⟨c, hc⟩ * a, I.mul_mem_left _ ha, rfl⟩

theorem spanIn_subset_idealSet {B : Subalgebra k E} (I : Ideal B) {S : Set E} (hS : S ⊆ idealSet I) :
    spanIn B S ⊆ idealSet I := by
  intro x hx
  have hx' : x ∈ Submodule.span B S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact BasicOpenIdeals.zero_mem_idealSet I
  | add a b _ _ ha hb => exact add_mem_idealSet I ha hb
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact BasicOpenIdeals.mul_mem_idealSet I c.2 ha

theorem exists_pow_mul_mem_idealSet_of_mem_spanIn_awayE {A : Subalgebra k E} {g : E} (hgA : g ∈ A) (hg0 : g ≠ 0)
    {B : Subalgebra k E} (hAB : A ≤ B) (I : Ideal B) {z : E}
    (hz : z ∈ spanIn (awayE A g) (idealSet I)) : ∃ m : ℕ, g ^ m * z ∈ idealSet I := by
  have hz' : z ∈ Submodule.span (awayE A g) (idealSet I) := hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem y hy => exact ⟨0, by rw [pow_zero, one_mul]; exact hy⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact BasicOpenIdeals.zero_mem_idealSet I⟩
  | add a b _ _ ha hb =>
    obtain ⟨m1, h1⟩ := ha
    obtain ⟨m2, h2⟩ := hb
    refine ⟨m1 + m2, ?_⟩
    have e : g ^ (m1 + m2) * (a + b) = g ^ m2 * (g ^ m1 * a) + g ^ m1 * (g ^ m2 * b) := by ring
    rw [e]
    exact add_mem_idealSet I (BasicOpenIdeals.mul_mem_idealSet I (hAB (A.pow_mem hgA _)) h1) (BasicOpenIdeals.mul_mem_idealSet I (hAB (A.pow_mem hgA _)) h2)
  | smul c a _ ha =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨b, hb, m0, hc⟩ := exists_mul_inv_pow_of_mem_awayE hgA hg0 c.2
    refine ⟨m0 + m, ?_⟩
    have e1 : g ^ m0 * g⁻¹ ^ m0 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hg0, one_pow]
    have e : g ^ (m0 + m) * (c • a) = b * (g ^ m * a) := by
      rw [Subalgebra.smul_def, smul_eq_mul, hc, pow_add]
      calc g ^ m0 * g ^ m * (b * g⁻¹ ^ m0 * a) = (g ^ m0 * g⁻¹ ^ m0) * (b * (g ^ m * a)) := by ring
        _ = b * (g ^ m * a) := by rw [e1, one_mul]
    rw [e]
    exact BasicOpenIdeals.mul_mem_idealSet I (hAB hb) hm

end BasicOpenIdeals

open BasicOpenIdeals in

theorem idealGluing : IdealGluing.{u} := by
  intro k E _ _ _ A ι _ h hA h0 _h1 I hI hc i
  obtain ⟨Ii, hIi⟩ := hI i
  have hAle : ∀ g : E, A ≤ awayE A g := fun g z hz => Algebra.subset_adjoin (Or.inl hz)
  have hinvmem : ∀ g : E, g⁻¹ ∈ awayE A g := fun g => Algebra.subset_adjoin (Or.inr rfl)
  apply Set.Subset.antisymm
  · have hsub : {x | x ∈ A ∧ ∀ i', x ∈ I i'} ⊆ idealSet Ii := fun x hx => by rw [← hIi]; exact hx.2 i
    rw [hIi]
    exact BasicOpenIdeals.spanIn_subset_idealSet Ii hsub
  · intro x hx
    rw [hIi] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a, haA, n, hxa⟩ := exists_mul_inv_pow_of_mem_awayE (hA i) (h0 i) y.2

    have haI : a ∈ I i := by
      have e1 : h i ^ n * (h i)⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ (h0 i), one_pow]
      have ea : a = h i ^ n * (y : E) := by
        rw [hxa]
        calc a = (h i ^ n * (h i)⁻¹ ^ n) * a := by rw [e1, one_mul]
          _ = h i ^ n * (a * (h i)⁻¹ ^ n) := by ring
      rw [hIi, ea]
      exact BasicOpenIdeals.mul_mem_idealSet Ii ((awayE A (h i)).pow_mem (hAle _ (hA i)) n) ⟨y, hy, rfl⟩

    have hj : ∀ j, ∃ m : ℕ, h i ^ m * a ∈ I j := by
      intro j
      obtain ⟨Ij, hIj⟩ := hI j
      have hmem : a ∈ spanIn (awayE A (h i * h j)) (I j) := by
        rw [← hc i j]; exact Submodule.subset_span haI
      rw [hIj] at hmem
      obtain ⟨m, hm⟩ := BasicOpenIdeals.exists_pow_mul_mem_idealSet_of_mem_spanIn_awayE (A.mul_mem (hA i) (hA j)) (mul_ne_zero (h0 i) (h0 j))
        (hAle (h j)) Ij hmem
      refine ⟨m, ?_⟩
      rw [hIj]
      have hinv : (h j)⁻¹ ^ m ∈ awayE A (h j) := (awayE A (h j)).pow_mem (hinvmem _) m
      have e1 : (h j)⁻¹ ^ m * h j ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ (h0 j), one_pow]
      have e : h i ^ m * a = (h j)⁻¹ ^ m * ((h i * h j) ^ m * a) := by
        calc h i ^ m * a = ((h j)⁻¹ ^ m * h j ^ m) * (h i ^ m * a) := by rw [e1, one_mul]
          _ = (h j)⁻¹ ^ m * ((h i * h j) ^ m * a) := by rw [mul_pow]; ring
      rw [e]
      exact BasicOpenIdeals.mul_mem_idealSet Ij hinv hm
    choose m hm using hj
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ∑ j, m j := ⟨_, rfl⟩
    have hyJ : h i ^ M * a ∈ {x | x ∈ A ∧ ∀ i', x ∈ I i'} := by
      refine ⟨A.mul_mem (A.pow_mem (hA i) M) haA, fun j => ?_⟩
      have hle : m j ≤ M := by
        rw [hM]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      obtain ⟨Ij, hIj⟩ := hI j
      have hmj := hm j
      rw [hIj] at hmj ⊢
      have e : h i ^ M * a = h i ^ (M - m j) * (h i ^ m j * a) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [e]
      exact BasicOpenIdeals.mul_mem_idealSet Ij ((awayE A (h j)).pow_mem (hAle _ (hA i)) _) hmj
    have ex : (y : E) = (h i)⁻¹ ^ (M + n) * (h i ^ M * a) := by
      rw [hxa]
      have e1 : (h i)⁻¹ ^ M * h i ^ M = 1 := by rw [← mul_pow, inv_mul_cancel₀ (h0 i), one_pow]
      calc a * (h i)⁻¹ ^ n = ((h i)⁻¹ ^ M * h i ^ M) * (a * (h i)⁻¹ ^ n) := by rw [e1, one_mul]
        _ = (h i)⁻¹ ^ (M + n) * (h i ^ M * a) := by rw [pow_add]; ring
    have hc' : (h i)⁻¹ ^ (M + n) ∈ awayE A (h i) := (awayE A (h i)).pow_mem (hinvmem _) _
    have hs := Submodule.smul_mem (Submodule.span (awayE A (h i)) {x | x ∈ A ∧ ∀ i', x ∈ I i'})
      (⟨_, hc'⟩ : awayE A (h i)) (Submodule.subset_span hyJ)
    rw [Subalgebra.smul_def, smul_eq_mul] at hs
    show (y : E) ∈ (Submodule.span (awayE A (h i)) {x | x ∈ A ∧ ∀ i', x ∈ I i'} : Set E)
    rw [ex]
    exact hs

end Foliation.AllRanks.Global.Stages

end
