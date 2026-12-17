import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AevalSubstitution
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LowWeightComposition

theorem exists_representation : CoordinateRepresentation := by
  intro κ _ M I Cb F _
  obtain ⟨l, hl1, hl2⟩ := exists_linearForm F
  refine ⟨l, ?_⟩
  intro R _ φ₁ φ₂ g hg H1 H2 Θ
  letI : Module κ R := Module.compHom R φ₁
  have hs : ∀ (c : κ) (r : R), c • r = φ₁ c * r := fun _ _ => rfl
  let B := Module.Basis.ofVectorSpace κ R
  choose e he0 hei heI heL using fun i b => comp_eq_of_weight_lt F l hl1 hl2 φ₁ φ₂ hs B hg i (H2 i) b
  have hΘ : ∀ i i' b, B.repr (Θ i i') b = e i b i' := by
    intro i i' b
    simp only [Θ, Matrix.of_apply]
    rw [exists_repr_pair φ₁ hs, heL]
  have tri : IsTriangular Θ := fun i i' h => B.ext_elem fun b => by
    rw [hΘ, he0 i b i' h, map_zero, Finsupp.zero_apply]
  have diag : ∀ i, Θ i i = ∏ a, g a a ^ F.α i a := fun i => B.ext_elem fun b => by
    rw [hΘ, hei]; rfl
  have cong : ∀ i, substitution g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈
      I.map (map φ₁) := by
    intro i
    apply mem_map_of_comp φ₁ hs B
    intro b
    rw [map_sub, map_sum]
    simp only [comp_C_mul_map φ₁ hs, hΘ, smul_eq_C_mul]
    exact heI i b
  refine ⟨tri, diag, cong, ?_⟩
  have key2 : ∀ Q₀ ∈ F.ideal, substitution Θ (map φ₂ Q₀) ∈ extension φ₁ F.ideal := by
    intro Q₀ hQ₀
    apply mem_span_of_comp φ₁ hs B
    intro b
    refine ⟨totalDegree_le_iff.mpr fun s hs' => ?_, ?_⟩
    · obtain ⟨β, hβ, hsβ⟩ := exists_mem_support_of_mem_support_substitution Θ _ s (support_comp B b _ hs')
      exact ((lowWeight_le (lowWeight_monomial tri 0 β) s hsβ).1).trans
        (totalDegree_le_iff.mp hQ₀.1 β (support_map_subset _ _ hβ))
    · rw [← comp_aeval_eq φ₁ hs B b]
      apply comp_mem_ideal φ₁ hs B b
      rw [aeval_substitution]
      have h1 := aeval_congr (R := R) (I.map (map φ₁))
        (fun a => ∑ l, C (Θ a l) * map φ₁ (F.y l)) (fun a => substitution g (map φ₂ (F.y a)))
        (fun a => by rw [← neg_sub]; exact neg_mem (cong a)) (map φ₂ Q₀)
      rw [aeval_map_substitution] at h1
      have h2 := H1 _ hQ₀.2
      simpa using add_mem h1 h2
  intro Q hQ
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q₀, hQ₀, rfl⟩ := hx
    exact key2 Q₀ hQ₀
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
