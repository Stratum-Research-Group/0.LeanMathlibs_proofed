import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueFromFiniteSet
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

namespace CoefficientNormBounds

theorem norm_le_one_of_mem_closure (R : Subring Ω) (hR : ∀ x ∈ R, ‖x‖ ≤ 1) {N : ℕ} (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∀ x ∈ Subring.closure ((R : Set Ω) ∪ Set.range a), ‖x‖ ≤ 1 := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · exact hR x hx
    · exact ha i
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact norm_add_le_of_norm_le hx hy
  | neg x _ hx => simpa using hx
  | mul x y _ _ hx hy => simpa using norm_mul_le_mul_of_norm_le hx hy

theorem norm_le_one_of_mem_localizationAtNormOne (R : Subring Ω) (hR : ∀ x ∈ R, ‖x‖ ≤ 1) {N : ℕ} (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∀ x ∈ localizationAtNormOne R a, ‖x‖ ≤ 1 := by
  rintro _ ⟨g, hg, h, -, h1, rfl⟩
  rw [norm_div, h1, div_one]; exact norm_le_one_of_mem_closure R hR a ha g hg

omit [IsUltrametricDist Ω] in
theorem eval₂_mem_closure_of_coeff_mem (K : Subfield Ω) (R : Subring Ω) {N : ℕ} (a : Fin N → Ω) (P : MvPolynomial (Fin N) K)
    (h : ∀ d ∈ P.support, ((P.coeff d : K) : Ω) ∈ R) :
    eval₂ K.subtype a P ∈ Subring.closure ((R : Set Ω) ∪ Set.range a) := by
  rw [eval₂_eq]
  refine sum_mem fun d hd => mul_mem (Subring.subset_closure (Or.inl (h d hd))) (prod_mem fun i _ => pow_mem ?_ _)
  exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem exists_finset_mem_localizationAtNormOne (K : Subfield Ω) {N : ℕ} (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hG : ∀ (P : MvPolynomial (Fin N) K) d, ‖((P.coeff d : K) : Ω)‖ ≤ ‖eval₂ K.subtype a P‖) (x : Ω)
    (hx : x ∈ Subfield.closure ((K : Set Ω) ∪ Set.range a)) (hx1 : ‖x‖ ≤ 1) :
    ∃ S : Finset Ω, (∀ y ∈ S, y ∈ K ∧ ‖y‖ ≤ 1) ∧ ∀ R : Subring Ω, (↑S : Set Ω) ⊆ R → x ∈ localizationAtNormOne R a := by
  classical
  have hrng : ∀ g ∈ Subring.closure ((K : Set Ω) ∪ Set.range a), ∃ P : MvPolynomial (Fin N) K, eval₂ K.subtype a P = g := by
    intro g hg
    have : Subring.closure ((K : Set Ω) ∪ Set.range a) ≤ (eval₂Hom K.subtype a).range := by
      rw [Subring.closure_le]
      rintro y (hy | ⟨i, rfl⟩)
      · exact ⟨C ⟨y, hy⟩, by simp⟩
      · exact ⟨X i, by simp⟩
    exact this hg
  obtain ⟨g, hg, h, hh, rfl⟩ := Subfield.mem_closure_iff.1 hx
  obtain ⟨P, rfl⟩ := hrng g hg
  obtain ⟨Q, rfl⟩ := hrng h hh
  by_cases hQ : Q = 0
  · exact ⟨∅, by simp, fun R _ => by rw [hQ]; simpa using zero_mem (_root_.Desingularization.LogResolution.ThickLocalUniformization.localizationAtNormOne R a)⟩
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Q.support (fun d => ‖((Q.coeff d : K) : Ω)‖)
    (support_nonempty.2 hQ)
  set c : K := Q.coeff d₀ with hc
  have hc0 : c ≠ 0 := mem_support_iff.1 hd₀
  have hc0' : (c : Ω) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hcn : 0 < ‖(c : Ω)‖ := norm_pos_iff.2 hc0'
  let P' : MvPolynomial (Fin N) K := C c⁻¹ * P
  let Q' : MvPolynomial (Fin N) K := C c⁻¹ * Q
  have hQ'c : ∀ d, ‖((Q'.coeff d : K) : Ω)‖ ≤ 1 := fun d => by
    have : ‖((Q.coeff d : K) : Ω)‖ ≤ ‖(c : Ω)‖ := by
      by_cases hd : d ∈ Q.support
      · exact hmax d hd
      · rw [notMem_support_iff.1 hd]; simp
    simp only [Q', coeff_C_mul]
    push_cast
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hcn, mul_one]; exact this
  have hQ'1 : ‖eval₂ K.subtype a Q'‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [eval₂_eq]
      refine norm_sum_le_of_forall_norm_le _ _ zero_le_one fun d _ => ?_
      have : ‖∏ i ∈ d.support, a i ^ d i‖ ≤ 1 := by
        rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)
      simpa using norm_mul_le_mul_of_norm_le (hQ'c d) this
    · have := hG Q' d₀
      simp only [Q', coeff_C_mul, ← hc, inv_mul_cancel₀ hc0] at this
      simpa [Q'] using this
  have hxe : eval₂ K.subtype a P / eval₂ K.subtype a Q = eval₂ K.subtype a P' / eval₂ K.subtype a Q' := by
    simp only [P', Q', eval₂_mul, eval₂_C]
    rw [mul_div_mul_left]
    simpa using hc0
  have hP'c : ∀ d, ‖((P'.coeff d : K) : Ω)‖ ≤ 1 := fun d => by
    refine (hG P' d).trans ?_
    rwa [hxe, norm_div, hQ'1, div_one] at hx1
  refine ⟨P'.support.image (fun d => ((P'.coeff d : K) : Ω)) ∪ Q'.support.image (fun d => ((Q'.coeff d : K) : Ω)),
    fun y hy => ?_, fun R hR => ⟨_, eval₂_mem_closure_of_coeff_mem K R a P' fun d hd => hR ?_, _, eval₂_mem_closure_of_coeff_mem K R a Q' fun d hd => hR ?_,
      hQ'1, hxe⟩⟩
  · simp only [Finset.mem_union, Finset.mem_image] at hy
    rcases hy with ⟨d, -, rfl⟩ | ⟨d, -, rfl⟩
    · exact ⟨(P'.coeff d).2, hP'c d⟩
    · exact ⟨(Q'.coeff d).2, hQ'c d⟩
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd))
  · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd))

end CoefficientNormBounds

theorem sharpClosureValueGaussTuple : SharpClosureValueGaussTuple.{u} := by
  classical
  rintro Ω _ _ _ κ K hκK hsol hc ⟨x, hxK, hx0, hx1⟩ N a ha hG z hz hz1
  have hKL : K ≤ Subfield.closure ((K : Set Ω) ∪ Set.range a) := fun y hy => Subfield.subset_closure (Or.inl hy)
  obtain ⟨T, hT, hB⟩ := sharpClosureValueFromFiniteSet Ω κ _ (hκK.trans hKL) hsol hc ⟨x, hKL hxK, hx0, hx1⟩ z hz hz1
  choose S hS1 hS2 using fun w : T => exists_finset_mem_localizationAtNormOne K a ha hG w (hT w w.2).1 (hT w w.2).2
  refine ⟨Finset.univ.biUnion S, fun y hy => ?_, fun R hR hR1 _ hκ => hB _ hκ (norm_le_one_of_mem_localizationAtNormOne R hR1 a ha) fun w hw => ?_⟩
  · obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 hy
    exact hS1 w y hw
  · exact hS2 ⟨w, hw⟩ R fun y hy => hR (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_univ _, hy⟩))

end Desingularization.LogResolution.ThickLocalUniformization
