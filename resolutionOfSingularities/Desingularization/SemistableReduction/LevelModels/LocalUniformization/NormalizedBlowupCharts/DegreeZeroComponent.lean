import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.MonomialWeights
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] [DecidableEq ι] {j j' : ℕ}

theorem exists_eq_mul_monomial_of_mem_component (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hv : ∀ a, v a ≠ 0) (hV : IsPurelyTranscendentalBy i v)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    {x : K'} {w : Fin j' → ℤ} (hx : x ∈ G'.pc w) (hx0 : x ≠ 0) :
    ∃ l e g, g ∈ G.pc l ∧ x = i g * monomial v e ∧ weight σ l e = w := by
  classical
  have hw' : ∀ p : (Fin j → ℤ) × (ι → ℤ), ∀ f ∈ G.pc p.1, i f * monomial v p.2 ∈ G'.pc (weight σ p.1 p.2) :=
    fun p f hf => hwt p.1 p.2 f hf
  obtain ⟨l₀, e₀, hw⟩ := exists_weight_eq σ w
  subst hw
  obtain ⟨r, hr, s, hs, rfl⟩ := exists_mem_span_homogeneousMonomials_div G i v hv hV x
  have hs0 : s ≠ 0 := by rintro rfl; simp at hx0
  obtain ⟨S, c, hc, hc0, rfl⟩ := isFiniteSumOfMonomials_of_mem_span G i v hs
  obtain ⟨S', c', hc', hc0', rfl⟩ := isFiniteSumOfMonomials_of_mem_span G i v hr
  set x := (∑ p ∈ S', i (c' p) * monomial v p.2) / ∑ p ∈ S, i (c p) * monomial v p.2 with hxdef
  set p₀ : (Fin j → ℤ) × (ι → ℤ) := (l₀, e₀)
  let f : (Fin j → ℤ) × (ι → ℤ) → K' := fun q => x * (i (c (q - p₀)) * monomial v (q - p₀).2)
  let g : (Fin j → ℤ) × (ι → ℤ) → K' := fun q => i (c' q) * monomial v q.2
  have hf : ∀ q, f q ∈ G'.pc (weight σ q.1 q.2) := by
    intro q
    have h1 := G'.mul _ _ _ _ hx (hw' (q - p₀) _ (hc (q - p₀)))
    have e : weight σ l₀ e₀ + weight σ (q - p₀).1 (q - p₀).2 = weight σ q.1 q.2 := by
      rw [← weight_add]; congr 1 <;> simp [p₀]
    rw [e] at h1; exact h1
  have hg : ∀ q, g q ∈ G'.pc (weight σ q.1 q.2) := fun q => hw' q _ (hc' q)
  let U := S.map (Equiv.addRight p₀).toEmbedding ∪ S'
  have hsum : ∑ q ∈ U, f q = ∑ q ∈ U, g q := by
    have h1 : ∑ q ∈ U, f q = ∑ q ∈ S.map (Equiv.addRight p₀).toEmbedding, f q := by
      refine (Finset.sum_subset Finset.subset_union_left fun q _ hq => ?_).symm
      have : q - p₀ ∉ S := by
        intro h; apply hq; refine Finset.mem_map.2 ⟨q - p₀, h, by simp⟩
      simp [f, hc0 _ this]
    have h2 : ∑ q ∈ U, g q = ∑ q ∈ S', g q :=
      (Finset.sum_subset Finset.subset_union_right fun q _ hq => by simp [g, hc0' q hq]).symm
    rw [h1, h2, Finset.sum_map]
    simp only [f, g, Equiv.coe_toEmbedding, Equiv.coe_addRight, add_sub_cancel_right]
    rw [← Finset.mul_sum, hxdef, div_mul_cancel₀ _ hs0]
  have heq := eq_of_sum_eq_of_mem_component_weight σ U f g hf hg hsum
  obtain ⟨p₁, hp₁, hc1⟩ : ∃ p₁ ∈ S, c p₁ ≠ 0 := by
    by_contra h; push Not at h; apply hs0
    exact Finset.sum_eq_zero fun p hp => by simp [h p hp]
  have hU : p₁ + p₀ ∈ U := Finset.mem_union_left _ (Finset.mem_map.2 ⟨p₁, hp₁, by simp⟩)
  have h := heq _ hU
  simp only [f, g, add_sub_cancel_right] at h
  have hm : monomial v (p₁ + p₀).2 = monomial v p₁.2 * monomial v e₀ := by
    rw [Prod.snd_add, monomial_add hv]
  refine ⟨l₀, e₀, c' (p₁ + p₀) * (c p₁)⁻¹, ?_, ?_, rfl⟩
  · have := G.mul _ _ _ _ (hc' (p₁ + p₀)) (G.inv _ _ (hc p₁))
    have e : (p₁ + p₀).1 + -p₁.1 = l₀ := by simp [p₀]
    rw [e] at this; exact this
  · have hi : i (c p₁) ≠ 0 := by simpa using hc1
    have hmo := monomial_ne_zero hv p₁.2
    rw [hm] at h
    clear_value x
    rw [map_mul, map_inv₀]
    apply mul_right_cancel₀ (mul_ne_zero hi hmo)
    rw [h]; field_simp

theorem exists_eq_of_mem_component_zero (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hv : ∀ a, v a ≠ 0) (hV : IsPurelyTranscendentalBy i v)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    {x : K'} (hx : x ∈ G'.pc 0) : ∃ g ∈ G.pc 0, x = i g := by
  by_cases hx0 : x = 0
  · exact ⟨0, zero_mem _, by simp [hx0]⟩
  obtain ⟨l, e, g, hg, rfl, hw⟩ := exists_eq_mul_monomial_of_mem_component G G' σ i v hv hV hwt hx hx0
  rw [← weight_zero σ] at hw
  obtain ⟨rfl, rfl⟩ := weight_inj σ hw
  exact ⟨g, hg, by simp [monomial_zero]⟩

theorem map_mem_component_zero (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    {g : K} (hg : g ∈ G.pc 0) : i g ∈ G'.pc 0 := by
  have := hwt 0 0 g hg
  have e : (fun b => Sum.elim (0 : Fin j → ℤ) (0 : ι → ℤ) (σ b)) = 0 := weight_zero σ
  rw [e] at this; simpa using this

theorem coe_component_zero_eq_image (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hv : ∀ a, v a ≠ 0) (hV : IsPurelyTranscendentalBy i v)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b))) :
    (G'.pc 0 : Set K') = i '' (G.pc 0 : Set K) := by
  ext x; constructor
  · intro hx; obtain ⟨g, hg, rfl⟩ := exists_eq_of_mem_component_zero G G' σ i v hv hV hwt hx; exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact map_mem_component_zero G G' σ i v hwt hg

theorem trdeg_adjoin_component_zero_eq_degreeZeroTrdeg (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hv : ∀ a, v a ≠ 0) (hV : IsPurelyTranscendentalBy i v)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b))) :
    Algebra.trdeg k (IntermediateField.adjoin k (G'.pc 0 : Set K')) = G.degreeZeroTrdeg := by
  have e1 : IntermediateField.adjoin k (G'.pc 0 : Set K') =
      (IntermediateField.adjoin k (G.pc 0 : Set K)).map i := by
    rw [IntermediateField.adjoin_map, coe_component_zero_eq_image G G' σ i v hv hV hwt]
  rw [e1, TorusGrading.degreeZeroTrdeg]
  exact (AlgEquiv.trdeg_eq (IntermediateField.equivMap _ i)).symm
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
