import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum

theorem exists_denominator_mul_mem_of_mem_adjoinSubfield {E : Type u} [Field E] (K' : Subfield E) {m : ℕ} (w : Fin m → E) (S : Subring E)
    (hK'S : ∀ c ∈ K', c ∈ S) (hwS : ∀ i, w i ∈ S) {r : E} (hr : r ∈ adjoinSubfield K' w) :
    ∃ q, q ∈ S ∧ q ∈ adjoinSubfield K' w ∧ q ≠ 0 ∧ q * r ∈ S := by
  have hR : adjoinSubfield K' w = Subfield.closure ((K' : Set E) ∪ Set.range w) := by
    rw [Subfield.closure_union, Subfield.closure_eq]; rfl
  rw [hR] at hr
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.mp hr
  have hsub : Subring.closure ((K' : Set E) ∪ Set.range w) ≤ S := by
    rw [Subring.closure_le]
    rintro x (hx | ⟨i, rfl⟩)
    · exact hK'S x hx
    · exact hwS i
  by_cases h0 : z = 0
  · refine ⟨1, S.one_mem, (adjoinSubfield K' w).one_mem, one_ne_zero, ?_⟩
    simp [h0]
  · refine ⟨z, hsub hz, ?_, h0, ?_⟩
    · rw [hR]; exact Subfield.subring_closure_le _ hz
    · have hzy : z * (y / z) = y := by field_simp
      rw [hzy]; exact hsub hy

theorem adjoinSubfield_le_fieldClosure {E : Type u} [Field E] (K' : Subfield E) {m : ℕ} (w : Fin m → E) (S : Subring E)
    (hK'S : ∀ c ∈ K', c ∈ S) (hwS : ∀ i, w i ∈ S) :
    adjoinSubfield K' w ≤ Subfield.closure (S : Set E) := by
  intro r hr
  obtain ⟨q, hqS, -, hq0, hqr⟩ := exists_denominator_mul_mem_of_mem_adjoinSubfield K' w S hK'S hwS hr
  have hrq : r = (q * r) / q := by field_simp
  rw [hrq]
  exact div_mem (Subfield.subset_closure hqr) (Subfield.subset_closure hqS)

theorem exists_adjoinSubfield_mul_mem_of_mem_fieldClosure {E : Type u} [Field E] (K' : Subfield E) {m : ℕ} (w : Fin m → E) (S : Subring E)
    (hK'S : ∀ c ∈ K', c ∈ S) (hwS : ∀ i, w i ∈ S) {D : ℕ} (θ : Fin D → E)
    (hθ : ∀ z ∈ Subfield.closure (S : Set E), z ∈ Submodule.span (adjoinSubfield K' w) (Set.range θ))
    {f : E} (hf : f ∈ Subfield.closure (S : Set E)) :
    ∃ q, q ∈ adjoinSubfield K' w ∧ q ≠ 0 ∧ q * f ∈ S := by
  have hRS := adjoinSubfield_le_fieldClosure K' w S hK'S hwS
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.mp hf
  rw [Subring.closure_eq] at hy hz
  have hadj : ∀ x ∈ Algebra.adjoin (adjoinSubfield K' w) {z}, x ∈ Subfield.closure (S : Set E) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact Subfield.subset_closure hz
    | algebraMap r => exact hRS r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have : FiniteDimensional (adjoinSubfield K' w) (Submodule.span (adjoinSubfield K' w) (Set.range θ)) :=
    FiniteDimensional.span_of_finite (adjoinSubfield K' w) (Set.finite_range θ)
  have hle : Subalgebra.toSubmodule (Algebra.adjoin (adjoinSubfield K' w) {z}) ≤
      Submodule.span (adjoinSubfield K' w) (Set.range θ) := fun x hx => hθ x (hadj x hx)
  have hint : IsIntegral (adjoinSubfield K' w) z :=
    isIntegral_of_submodule_noetherian _ (isNoetherian_of_le hle) z (Algebra.subset_adjoin rfl)
  have hinv := hint.inv_mem_adjoin
  have key : ∀ x ∈ Algebra.adjoin (adjoinSubfield K' w) {z},
      ∃ q, q ∈ S ∧ q ∈ adjoinSubfield K' w ∧ q ≠ 0 ∧ q * x ∈ S := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨1, S.one_mem, (adjoinSubfield K' w).one_mem, one_ne_zero, ?_⟩
      rw [Set.mem_singleton_iff.mp hx, one_mul]; exact hz
    | algebraMap r => exact exists_denominator_mul_mem_of_mem_adjoinSubfield K' w S hK'S hwS r.2
    | add x y _ _ hx hy =>
      obtain ⟨q1, h1S, h1R, h10, h1⟩ := hx
      obtain ⟨q2, h2S, h2R, h20, h2⟩ := hy
      refine ⟨q1 * q2, S.mul_mem h1S h2S, (adjoinSubfield K' w).mul_mem h1R h2R, mul_ne_zero h10 h20, ?_⟩
      have e : q1 * q2 * (x + y) = q2 * (q1 * x) + q1 * (q2 * y) := by ring
      rw [e]; exact S.add_mem (S.mul_mem h2S h1) (S.mul_mem h1S h2)
    | mul x y _ _ hx hy =>
      obtain ⟨q1, h1S, h1R, h10, h1⟩ := hx
      obtain ⟨q2, h2S, h2R, h20, h2⟩ := hy
      refine ⟨q1 * q2, S.mul_mem h1S h2S, (adjoinSubfield K' w).mul_mem h1R h2R, mul_ne_zero h10 h20, ?_⟩
      have e : q1 * q2 * (x * y) = (q1 * x) * (q2 * y) := by ring
      rw [e]; exact S.mul_mem h1 h2
  obtain ⟨q, -, hqR, hq0, hq⟩ := key _ hinv
  refine ⟨q, hqR, hq0, ?_⟩
  have e : q * (y / z) = y * (q * z⁻¹) := by rw [div_eq_mul_inv]; ring
  rw [e]; exact S.mul_mem hy hq

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
