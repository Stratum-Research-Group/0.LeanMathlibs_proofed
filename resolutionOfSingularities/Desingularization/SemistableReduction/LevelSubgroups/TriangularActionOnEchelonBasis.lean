import Desingularization.SemistableReduction.LevelSubgroups.LinearSubstitutionEvaluation
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames.DiagonalLeadingTerm

theorem weightEchelonBasis_triangular_action : TriangularSubstActsOnEchelonBasis := by
  intro κ _ M I Cb F _
  obtain ⟨l, hl1, hl2⟩ := exists_coeffFunctional_vanish_ideal_eq_dual F
  refine ⟨l, ?_⟩
  intro R _ φ₁ φ₂ g hg H1 H2 Θ
  letI : Module κ R := Module.compHom R φ₁
  have hs : ∀ (c : κ) (r : R), c • r = φ₁ c * r := fun _ _ => rfl
  let B := Module.Basis.ofVectorSpace κ R
  choose e he0 hei heI heL using fun i b => exists_triangular_expansion_basisCoeffComponent_linearSubst F l hl1 hl2 φ₁ φ₂ hs B hg i (H2 i) b
  have hΘ : ∀ i i' b, B.repr (Θ i i') b = e i b i' := by
    intro i i' b
    simp only [Θ, Matrix.of_apply]
    rw [basis_repr_coeffPairing φ₁ hs, heL]
  have tri : IsLowerTriangular Θ := fun i i' h => B.ext_elem fun b => by
    rw [hΘ, he0 i b i' h, map_zero, Finsupp.zero_apply]
  have diag : ∀ i, Θ i i = ∏ a, g a a ^ F.α i a := fun i => B.ext_elem fun b => by
    rw [hΘ, hei]; rfl
  have cong : ∀ i, linearSubst g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈
      I.map (map φ₁) := by
    intro i
    apply mem_map_of_forall_basisCoeffComponent_mem φ₁ hs B
    intro b
    rw [map_sub, map_sum]
    simp only [basisCoeffComponent_C_mul_map φ₁ hs, hΘ, smul_eq_C_mul]
    exact heI i b
  refine ⟨tri, diag, cong, ?_⟩
  have key2 : ∀ Q₀ ∈ F.boundedRelations, linearSubst Θ (map φ₂ Q₀) ∈ spanMap φ₁ F.boundedRelations := by
    intro Q₀ hQ₀
    apply mem_span_map_of_forall_basisCoeffComponent_mem φ₁ hs B
    intro b
    refine ⟨totalDegree_le_iff_forall_degree_le.mpr fun s hs' => ?_, ?_⟩
    · obtain ⟨β, hβ, hsβ⟩ := exists_mem_support_of_mem_support_linearSubst Θ _ s (support_basisCoeffComponent_subset B b _ hs')
      exact ((degree_le_and_weight_le_of_hasDiagonalLeadingTerm (hasDiagonalLeadingTerm_linearSubst_monomial tri 0 β) s hsβ).1).trans
        (totalDegree_le_iff_forall_degree_le.mp hQ₀.1 β (support_map_subset _ _ hβ))
    · rw [← basisCoeffComponent_aeval_map φ₁ hs B b]
      apply basisCoeffComponent_mem_of_mem_map φ₁ hs B b
      rw [aeval_linearSubst]
      have h1 := aeval_sub_aeval_mem_of_sub_mem (R := R) (I.map (map φ₁))
        (fun a => ∑ l, C (Θ a l) * map φ₁ (F.y l)) (fun a => linearSubst g (map φ₂ (F.y a)))
        (fun a => by rw [← neg_sub]; exact neg_mem (cong a)) (map φ₂ Q₀)
      rw [aeval_linearSubst_map_map] at h1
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

end Desingularization.SemistableReduction.AnalyticFrames
