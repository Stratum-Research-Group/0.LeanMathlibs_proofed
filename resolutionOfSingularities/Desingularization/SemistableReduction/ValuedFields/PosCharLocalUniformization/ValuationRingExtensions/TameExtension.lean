import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.CyclicExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def UniformizerCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s N : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (x' : Fin r → Ω)
    (θ' : Ω) (F F' : IntermediateField C Ω), IsSemistableShape w C x W θ → IsTamelyRamified p N w C x W θ x' θ' →
      (F : Set Ω) = henselization w (grothendieckGroup C x W θ) → (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') →
      ∃ (m : ℕ) (e : Fin (m + 1) → Ω), e 0 = 1 ∧ (∀ i, e i ∈ F') ∧ (∀ i, e i ≠ 0) ∧
        (∀ b ∈ F', ∃ c : Fin (m + 1) → Ω, (∀ i, c i ∈ F) ∧ b = ∑ i, c i * e i) ∧
        ∀ c : Fin (m + 1) → Ω, (∀ i, c i ∈ F) →
          w (∑ i, c i * e i) = Finset.univ.sup fun i => w (c i * e i)

theorem degree_le_of_isTame {p N : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
    {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} {x' : Fin r → Ω} {θ' : Ω} {F F' : IntermediateField C Ω}
    (hT : IsTamelyRamified p N w C x W θ x' θ') (hF : (F : Set Ω) = henselization w (grothendieckGroup C x W θ))
    (hF' : (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ')) : F ≤ F' := by
  intro a ha
  have h1 : a ∈ (F : Set Ω) := ha
  rw [hF] at h1
  have h2 : a ∈ (F' : Set Ω) := by rw [hF']; exact hT.2.2.2.2 h1
  exact h2

theorem extension_of_basis (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (ht : UniformizerCompatible p w C) : BaseChangeCompatible p w C := by
  classical
  intro hp hS r s N x W θ x' θ' F F' hsh hT hF hF' z hz himm b hb hb0
  obtain ⟨m, e, -, heF, hene, hspan, hortho⟩ := ht hp hS r s N x W θ x' θ' F F' hsh hT hF hF'
  have hFF' : F ≤ F' := degree_le_of_isTame hT hF hF'
  obtain ⟨q, hq⟩ := exists_polynomial_eq (isAlgebraic_of_le hFF' hz) hb
  choose c hcF hc using fun k => hspan _ (q.coeff k).2
  set n := q.natDegree + 1
  set M : Fin (m + 1) → Ω := fun i => ∑ k ∈ Finset.range n, c k i * z ^ k with hMdef
  have hMb : b = ∑ i, M i * e i := by
    rw [hq, aeval_eq_sum_range]
    simp only [Algebra.smul_def]
    rw [Finset.sum_congr rfl fun k _ => by
      rw [show algebraMap F' Ω (q.coeff k) = ((q.coeff k : F') : Ω) from rfl, hc k]]
    simp only [hMdef, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hMmem : ∀ i, M i ∈ adjoin F ({z} : Set Ω) := fun i =>
    sum_mem fun k _ => mul_mem ((adjoin F ({z} : Set Ω)).algebraMap_mem ⟨c k i, hcF k i⟩)
      (pow_mem (mem_adjoin_simple_self F z) k)
  have happ : ∀ i, ∃ f ∈ F, (M i = 0 → f = 0) ∧ (M i ≠ 0 → w (M i - f) < w (M i)) := by
    intro i
    by_cases h : M i = 0
    · exact ⟨0, F.zero_mem, fun _ => rfl, fun h' => absurd h h'⟩
    · obtain ⟨f, hf, hlt⟩ := himm (M i) (hMmem i) h
      exact ⟨f, hf, fun h' => absurd h' h, fun _ => hlt⟩
  choose f hfF hf0 hflt using happ
  refine ⟨∑ i, f i * e i, sum_mem fun i _ => mul_mem (hFF' (hfF i)) (heF i), ?_⟩
  have hwf : ∀ i, w (f i) = w (M i) := by
    intro i
    by_cases h : M i = 0
    · rw [hf0 i h, h]
    · exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hflt i h)
  set S := Finset.univ.sup fun i => w (M i * e i) with hSdef
  have hle : ∀ i, w (M i * e i) ≤ S := fun i =>
    Finset.le_sup (f := fun i => w (M i * e i)) (Finset.mem_univ i)
  have hbf : w (∑ i, f i * e i) = S := by
    rw [hortho f hfF, hSdef]
    congr 1
    funext i
    rw [map_mul, map_mul, hwf]
  have hdiff : b - ∑ i, f i * e i = ∑ i, (M i - f i) * e i := by
    rw [hMb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS0 : S ≠ 0 := by
    intro h0
    apply hb0
    rw [hMb]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := hle i
    rw [h0] at h1
    exact (Valuation.zero_iff w).1 (le_antisymm h1 zero_le)
  have hlt : w (∑ i, (M i - f i) * e i) < S := by
    refine w.map_sum_lt hS0 fun i _ => ?_
    by_cases h : M i = 0
    · rw [h, hf0 i h, sub_zero, zero_mul, map_zero]; exact pos_iff_ne_zero.2 hS0
    · rw [map_mul]
      calc w (M i - f i) * w (e i) < w (M i) * w (e i) :=
            mul_lt_mul_of_pos_right (hflt i h) (pos_iff_ne_zero.2 ((w.ne_zero_iff).2 (hene i)))
        _ = w (M i * e i) := (map_mul _ _ _).symm
        _ ≤ S := hle i
  have hbS : w b = S := by
    have e1 : b = ∑ i, f i * e i + (b - ∑ i, f i * e i) := by ring
    rw [e1, Valuation.map_add_eq_of_lt_left w (by rw [hdiff, hbf]; exact hlt), hbf]
  rw [hdiff, hbS]
  exact hlt

theorem extension_of_degree (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (ht : UniformizerCompatible p w C) : DegreeCompatible p w C := by
  classical
  intro hp hS r s N x W θ x' θ' F F' hsh hT hF hF' b hb himm
  obtain ⟨m, e, he0, -, -, hspan, hortho⟩ := ht hp hS r s N x W θ x' θ' F F' hsh hT hF hF'
  obtain ⟨c, hcF, hbc⟩ := hspan b hb
  by_contra hbF
  have hb1 : b - c 0 ≠ 0 := fun h => hbF (by rw [sub_eq_zero.1 h]; exact hcF 0)
  have hb1m : b - c 0 ∈ adjoin F ({b} : Set Ω) :=
    sub_mem (mem_adjoin_simple_self F b) ((adjoin F ({b} : Set Ω)).algebraMap_mem ⟨c 0, hcF 0⟩)
  obtain ⟨f, hf, hlt⟩ := himm (b - c 0) hb1m hb1
  obtain ⟨c1, hc1⟩ : ∃ c1 : Fin (m + 1) → Ω, c1 = Function.update c 0 0 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : Fin (m + 1) → Ω, c2 = Function.update c 0 (-f) := ⟨_, rfl⟩
  have hz1 : c1 0 = 0 := by rw [hc1, Function.update_self]
  have hz2 : c2 0 = -f := by rw [hc2, Function.update_self]
  have hsucc1 : ∀ i : Fin m, c1 i.succ = c i.succ := fun i => by
    rw [hc1]; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
  have hsucc2 : ∀ i : Fin m, c2 i.succ = c i.succ := fun i => by
    rw [hc2]; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
  have h1 : b - c 0 = ∑ i, c1 i * e i := by
    rw [hbc, Fin.sum_univ_succ, Fin.sum_univ_succ, he0, hz1]
    simp only [hsucc1]
    ring
  have h2 : b - c 0 - f = ∑ i, c2 i * e i := by
    rw [hbc, Fin.sum_univ_succ, Fin.sum_univ_succ, he0, hz2]
    simp only [hsucc2]
    ring
  have hm1 : ∀ i, c1 i ∈ F := by
    intro i
    rcases eq_or_ne i 0 with rfl | h
    · rw [hc1, Function.update_self]; exact F.zero_mem
    · rw [hc1, Function.update_of_ne h]; exact hcF i
  have hm2 : ∀ i, c2 i ∈ F := by
    intro i
    rcases eq_or_ne i 0 with rfl | h
    · rw [hc2, Function.update_self]; exact F.neg_mem hf
    · rw [hc2, Function.update_of_ne h]; exact hcF i
  have hle : w (b - c 0) ≤ w (b - c 0 - f) := by
    rw [h2, h1, hortho c1 hm1, hortho c2 hm2]
    refine Finset.sup_mono_fun fun i _ => ?_
    rcases eq_or_ne i 0 with rfl | h
    · rw [hc1, Function.update_self, zero_mul, map_zero]; exact zero_le
    · rw [hc1, hc2, Function.update_of_ne h, Function.update_of_ne h]
  exact absurd hlt (not_lt.2 hle)

theorem extension_of_tame (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (ht : UniformizerCompatible p w C) (hr : ResidueFieldCompatible p w C) (hg : WildInertiaTrivial p w C) : linkEulerCharacteristic p w C :=
  extension_of_generators p w C (extension_of_basis p w C ht) (extension_of_cyclic p w C (extension_of_degree p w C ht) hr hg)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
