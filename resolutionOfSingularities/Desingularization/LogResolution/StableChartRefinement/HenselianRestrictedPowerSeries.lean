import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.LimitHenselianFunction
open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.PushedBall.TateAlgebraHensel

theorem henselianFunctionIsRestrictedPowerSeries : HenselianFunctionIsRestrictedPowerSeries.{u} := by
  intro A _ I F _ _ _ e f b₀ hf
  classical
  obtain ⟨p, z, hz, hfz⟩ := hf
  obtain ⟨u, hu⟩ := p.hJ
  set G' := jacobianNormalizedSystem p.G p.y₀ u with hG'
  have hG'I : ∀ i, aeval p.y₀ (G' i) ∈ I.map (C : A →+* MvPolynomial (Fin e) A) :=
    aeval_jacobianNormalizedSystem_mem _ p.G p.y₀ u p.hG
  have hjacI := aeval_pderiv_jacobianNormalizedSystem_sub_mem (I.map (C : A →+* MvPolynomial (Fin e) A)) p.G p.y₀ u hu
  have hdetI := det_jacobian_jacobianNormalizedSystem_sub_one_mem (I.map (C : A →+* MvPolynomial (Fin e) A)) p.G p.y₀ u hu
  let s : Finset A := (Finset.univ.biUnion fun i => (aeval p.y₀ (G' i)).support.image
      fun d => coeff d (aeval p.y₀ (G' i))) ∪
    ((Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1).support.image fun d => coeff d ((Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1)
  let I₀ : Ideal A := Ideal.span (s : Set A)
  have hsI : ∀ g ∈ s, g ∈ I := by
    intro g hg
    simp only [s, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hg
    rcases hg with ⟨i, -, d, -, rfl⟩ | ⟨d, -, rfl⟩
    · exact mem_map_C_iff.1 (hG'I i) d
    · exact mem_map_C_iff.1 hdetI d
  have hG'0 : ∀ i, aeval p.y₀ (G' i) ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A) := fun i =>
    mem_map_C_of_coeff_mem _ _ fun d hd => Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩)))
  have hdet0 : (Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1 ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A) :=
    mem_map_C_of_coeff_mem _ _ fun d hd => Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hd)))
  obtain ⟨Y, hY⟩ :=
    Desingularization.HenselianFunctions.HenselLemma.exists_newton_sequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) G' 1 isUnit_one p.y₀ hdet0 hG'0
  have hθ : ∀ (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π), ∃ θ : ℝ, ∃ h0 : 0 ≤ θ,
      θ < 1 ∧ I₀ ≤ closedBallIdeal π hπ.1 θ h0 :=
    fun π hπ => exists_span_le_closedBallIdeal I s hsI π hπ
  let p' : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot (MvPolynomial (Fin e) A) (I.map (C : A →+* MvPolynomial (Fin e) A)) :=
    { m := p.m, G := G', y₀ := p.y₀, hG := hG'I, hJ := ⟨1, by rw [one_mul]; exact hdetI⟩ }
  have huniq : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ →
      ∀ y y', (∀ i, eval₂ ρ y (G' i) = 0) → (∀ i, ‖y i - ρ (p.y₀ i)‖ < 1) →
      (∀ i, eval₂ ρ y' (G' i) = 0) → (∀ i, ‖y' i - ρ (p.y₀ i)‖ < 1) → y = y' := by
    intro ρ hρ y y' h1 h2 h3 h4
    obtain ⟨w, -, hw⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p' ρ hρ
    exact (hw y ⟨h1, h2⟩).trans (hw y' ⟨h3, h4⟩).symm
  have hex : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∃ y,
      (∀ i, eval₂ ρ y (p.G i) = 0) ∧ ∀ i, ‖y i - ρ (p.y₀ i)‖ < 1 := fun ρ hρ =>
    (Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p ρ hρ).exists
  refine ⟨fun π d => limUnder atTop fun n => π (coeff d (aeval (Y n) z)),
    fun d => isHenselianFunctionWithResidue_limUnder_coeff I I₀ hθ G' p.y₀ z b₀ hG'I hjacI hz Y hY d, fun π hπ => ?_⟩
  obtain ⟨θ, h0, hθ1, hb⟩ := hθ π hπ
  have hP : ∀ n, aeval (Y (n + 1)) z - aeval (Y n) z ∈
      (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1) :=
    fun n => Desingularization.HenselianFunctions.HenselLemma.aeval_sub_aeval_mem _ (Y n) (Y (n + 1)) (hY n).2.2 z
  have hcl := fun d => tendsto_coeff_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb (fun n => aeval (Y n) z) hP d
  have hbd : ∀ n d, ‖(limUnder atTop fun n => π (coeff d (aeval (Y n) z))) -
      π (coeff d (aeval (Y n) z))‖ ≤ θ ^ (n + 1) := fun n d => (hcl d).2 n
  refine ⟨fun d => ?_, tendsto_cofinite_zero_of_norm_sub_coeff_le π _ _ θ hθ1 hbd h0, fun σ hσ => ?_⟩
  · have h1 := hbd 0 d
    have h2 := hπ.1 (coeff d (aeval (Y 0) z))
    have e0 := IsUltrametricDist.norm_add_le_max
      ((limUnder atTop fun n => π (coeff d (aeval (Y n) z))) - π (coeff d (aeval (Y 0) z)))
      (π (coeff d (aeval (Y 0) z)))
    rw [sub_add_cancel] at e0
    refine e0.trans (max_le (h1.trans ?_) h2)
    rw [zero_add, pow_one]; exact hθ1.le
  · exact hasSum_of_tendsto_eval₂Hom π σ hσ _ _ θ h0 hθ1 hbd _
      (tendsto_eval₂Hom_aeval_of_approximateSolutions I I₀ f p.G G' p.y₀ z (fun ρ hρ y hy => hfz ρ hρ y hy) hex
        (fun ρ y h => eval₂_jacobianNormalizedSystem_eq_zero ρ p.G p.y₀ u y h) huniq Y hY π hπ θ h0 hθ1 hb σ hσ)

end Desingularization.LogResolution.PushedBall
