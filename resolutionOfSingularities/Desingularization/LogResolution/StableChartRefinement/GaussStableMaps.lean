import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.CompatibleAutomorphism
import Desingularization.LogResolution.StableChartRefinement.InvariantHenselizationExistence
import Desingularization.LogResolution.StableChartRefinement.PointExtensionNear
import Desingularization.LogResolution.StableChartRefinement.RestrictToAdjoin
import Desingularization.LogResolution.StableChartRefinement.LiesOverThetaMap
import Desingularization.LogResolution.StableChartRefinement.GenericDynamics
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

variable {g : Ω ≃ₐ[k] Ω}

theorem symm_apply_eq_of_apply_eq {g : Ω ≃ₐ[k] Ω} {z : Ω} (h : g z = z) : g.symm z = z := by
  rw [AlgEquiv.symm_apply_eq]
  exact h.symm

theorem gaussStableMapsInto_of_isCompatibleAutomorphism (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAutomorphism Z g) : GaussStableDynamics.GaussStableMapsInto Z := by
  obtain ⟨E⟩ := nonempty_invariantHenselization hB Z g hg
  intro Q c c' Q' hQ hc hcc hb
  obtain ⟨j, hj, hja, ho⟩ := hQ
  have hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) := isCentredPoint_comp_of_isometry hB Y Z.R₁ j hj
  obtain ⟨σ₀, h₀, hr₀, hc₀⟩ := exists_isPoint_restrictToAdjoin_eq_comp hB E j hj hja Q ho c hc
  have key : ∃ π', IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π' ∧ LiesOver Z π' Q' ∧
      IsInUnitBallOf Z.R₁.x ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) π' := by
    rcases hb with rfl | ⟨π₁, π₁', hπ₁, ho₁, ho₁', hs⟩
    · exact ⟨_, hπ, ho, isInUnitBallOf_refl _ hπ⟩
    · have e : π₁ = (j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val := Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics.eq_of_liesOver Z π₁ _ hπ₁.2 Q ho₁ ho
      subst e
      exact ⟨π₁', isCentredPoint_of_isInUnitBallOf hπ₁ hs, ho₁', hs⟩
  obtain ⟨π', hπ', ho', hs'⟩ := key
  have hr₀' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₀) := hr₀ ▸ hπ
  have hc1 : ∀ i, ‖c i * Q.2 0‖ ≤ 1 := hc.2.1
  obtain ⟨σ₁, h₁, hr₁, hc₁, hcl⟩ := exists_isPoint_extension_near hB E σ₀ h₀ hr₀' π' (hr₀ ▸ hs') (fun i => c' i * Q'.2 0)
    (fun i => by rw [hc₀ i]; exact norm_mul_sub_mul_lt_one_of_isInUnitBallOf _ π' hπ hs' Q Q' ho ho' c c' hc1 hcc i)
  have hgc' : IsGenericParam Z Q c' := isGenericParam_of_sub_mem_normMulLtOneSubgroup Z Q c c' hc hcc
  refine Or.inr ⟨E.restrictToAdjoin (E.compAutomorphism g E.gS σ₀), E.restrictToAdjoin (E.compAutomorphism g E.gS σ₁),
    isCenteredPoint_restrictToAdjoin_compAutomorphism E g E.gS hg.1 (movesBoundaryByUnits_of_isCompatibleAutomorphism hg E) σ₀ h₀ hr₀', ?_, ?_,
    isInUnitBallOf_compAutomorphism E g E.gS (movesBoundaryByUnits_of_isCompatibleAutomorphism hg E) σ₀ σ₁ h₀ h₁ hr₀' (by rw [hr₀, hr₁]; exact hs') hcl⟩
  · exact liesOver_compAutomorphism_thetaMap hB hGaussTupleAdjoin hGQ hg E σ₀ h₀ hr₀' Q (hr₀ ▸ ho) c hc₀ (mem_closedBallSubgroup_of_isGenericParam Z Q c hc)
  · exact liesOver_compAutomorphism_thetaMap hB hGaussTupleAdjoin hGQ hg E σ₁ h₁ (hr₁ ▸ hπ') Q' (hr₁ ▸ ho') c' hc₁ (mem_closedBallSubgroup_of_isGenericParam Z Q c' hgc')

theorem gaussStableMapsOnto_of_isCompatibleAutomorphism (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAutomorphism Z g) : GaussStableDynamics.GaussStableMapsOnto Z := by
  obtain ⟨E⟩ := nonempty_invariantHenselization hB Z g hg
  intro Q c c' Q'' hQ hc hcc hb
  obtain ⟨j, hj, hja, ho⟩ := hQ
  have hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) := isCentredPoint_comp_of_isometry hB Y Z.R₁ j hj
  obtain ⟨σ₀, h₀, hr₀, hc₀⟩ := exists_isPoint_restrictToAdjoin_eq_comp hB E j hj hja Q ho c hc
  have hr₀' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₀) := hr₀ ▸ hπ
  have hgc' : IsGenericParam Z Q c' := isGenericParam_of_sub_mem_normMulLtOneSubgroup Z Q c c' hc hcc
  have hρ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin (E.compAutomorphism g E.gS σ₀)) :=
    isCenteredPoint_restrictToAdjoin_compAutomorphism E g E.gS hg.1 (movesBoundaryByUnits_of_isCompatibleAutomorphism hg E) σ₀ h₀ hr₀'
  have hoρ : LiesOver Z (E.restrictToAdjoin (E.compAutomorphism g E.gS σ₀)) (thetaMap Z true c Q) :=
    liesOver_compAutomorphism_thetaMap hB hGaussTupleAdjoin hGQ hg E σ₀ h₀ hr₀' Q (hr₀ ▸ ho) c hc₀ (mem_closedBallSubgroup_of_isGenericParam Z Q c hc)
  have key : ∃ ρ'', IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x ρ'' ∧ LiesOver Z ρ'' Q'' ∧
      IsInUnitBallOf Z.R₁.x (E.restrictToAdjoin (E.compAutomorphism g E.gS σ₀)) ρ'' := by
    rcases hb with rfl | ⟨π₁, π₁', hπ₁, ho₁, ho₁', hs⟩
    · exact ⟨_, hρ, hoρ, isInUnitBallOf_refl _ hρ⟩
    · have e : π₁ = E.restrictToAdjoin (E.compAutomorphism g E.gS σ₀) := Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics.eq_of_liesOver Z π₁ _ hπ₁.2 _ ho₁ hoρ
      subst e
      exact ⟨π₁', isCentredPoint_of_isInUnitBallOf hπ₁ hs, ho₁', hs⟩
  obtain ⟨ρ'', hρ'', ho'', hs''⟩ := key
  have hτ₀ : E.IsPoint (E.compAutomorphism g E.gS σ₀) := isPoint_compAutomorphism E g E.gS hg.1 σ₀ h₀
  have hτc : ∀ i, E.compAutomorphism g E.gS σ₀ (E.parameter i) = c i * (thetaMap Z true c Q).2 0 := by
    intro i
    rw [InvariantHenselization.compAutomorphism_apply]
    show _ = c i * Q.2 0
    rw [← hc₀ i]
    exact congrArg σ₀ (Subtype.ext (apply_familyParams_eq_of_isCompatibleAutomorphism hg i))
  obtain ⟨τ, hτ, hrτ, hcτ, hclτ⟩ := exists_isPoint_extension_near hB E _ hτ₀ hρ ρ'' hs'' (fun i => c' i * Q''.2 0)
    (fun i => by rw [hτc i]; exact norm_mul_sub_mul_lt_one_of_isInUnitBallOf _ ρ'' hρ hs'' _ Q'' hoρ ho'' c c' hc.2.1 hcc i)
  have hsiso : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by rw [← hg.1 (g.symm y), AlgEquiv.apply_symm_apply]
  have hσs : E.IsPoint (E.compAutomorphism g.symm E.gS' τ) := isPoint_compAutomorphism E g.symm E.gS' hsiso τ hτ
  have hπs : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin (E.compAutomorphism g.symm E.gS' τ)) :=
    isCenteredPoint_restrictToAdjoin_compAutomorphism E g.symm E.gS' hsiso (movesBoundaryByUnits_symm_of_isCompatibleAutomorphism hg E) τ hτ (hrτ ▸ hρ'')
  obtain ⟨Ps, hPs⟩ := exists_liesOver hB hGaussTupleAdjoin hGQ _ hπs
  have h1 : E.compAutomorphism g.symm E.gS' (E.compAutomorphism g E.gS σ₀) = σ₀ := by
    ext f; simp only [InvariantHenselization.compAutomorphism_apply]; exact congrArg σ₀ (Subtype.ext (AlgEquiv.apply_symm_apply g _))
  have hsame : IsInUnitBallOf Z.R₁.x ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) (E.restrictToAdjoin (E.compAutomorphism g.symm E.gS' τ)) := by
    have := isInUnitBallOf_compAutomorphism E g.symm E.gS' (movesBoundaryByUnits_symm_of_isCompatibleAutomorphism hg E) _ τ hτ₀ hτ hρ (by rw [hrτ]; exact hs'') hclτ
    rwa [h1, hr₀] at this
  have hu : Ps.2 0 = Q''.2 0 := by
    rw [← hPs.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl, ← ho''.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl, ← hrτ]
    simp only [InvariantHenselization.restrictToAdjoin_apply, InvariantHenselization.compAutomorphism_apply]
    exact congrArg τ (Subtype.ext (by simp only [variables_zero]; exact symm_apply_eq_of_apply_eq (apply_gaussVariable_eq_of_isCompatibleAutomorphism hg)))
  have hcs : ∀ i, E.compAutomorphism g.symm E.gS' τ (E.parameter i) = c' i * Ps.2 0 := by
    intro i
    rw [InvariantHenselization.compAutomorphism_apply, hu, ← hcτ i]
    exact congrArg τ (Subtype.ext (symm_apply_eq_of_apply_eq (apply_familyParams_eq_of_isCompatibleAutomorphism hg i)))
  have hov := liesOver_compAutomorphism_thetaMap hB hGaussTupleAdjoin hGQ hg E _ hσs hπs Ps hPs c' hcs (mem_closedBallSubgroup_of_isGenericParam Z Q c' hgc')
  have h2 : E.compAutomorphism g E.gS (E.compAutomorphism g.symm E.gS' τ) = τ := by
    ext f; simp only [InvariantHenselization.compAutomorphism_apply]; exact congrArg τ (Subtype.ext (AlgEquiv.symm_apply_apply g _))
  rw [h2, hrτ] at hov
  exact ⟨Ps, Or.inr ⟨_, _, hπ, ho, hPs, hsame⟩, eq_of_liesOver ρ'' _ _ hov ho''⟩

theorem gaussStableMapsInto_of_exists_automorphism (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) : GaussStableDynamics.GaussStableMapsInto Z := by
  obtain ⟨g, hg⟩ := hg
  exact gaussStableMapsInto_of_isCompatibleAutomorphism hB Z hGaussTupleAdjoin hGQ g hg

theorem gaussStableMapsOnto_of_exists_automorphism (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) : GaussStableDynamics.GaussStableMapsOnto Z := by
  obtain ⟨g, hg⟩ := hg
  exact gaussStableMapsOnto_of_isCompatibleAutomorphism hB Z hGaussTupleAdjoin hGQ g hg

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
