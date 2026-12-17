import Desingularization.LogResolution.HahnFieldEmbeddings.ShiftedParameter
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem apply_variables_of_isCompatibleAutomorphism (Z : GaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g) (i : Fin (Z.m + 1)) : g (allGaussVars Z i) = allGaussVars Z i := by
  rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩ <;> rw [h]
  · rw [hg.2.1 _ (gaussVariable_mem_adjoinTuple_embedding_fieldRange Y)]; exact Y.pushedFamilies_apply_gaussVariable_eq.2
  · exact hg.2.2.1 l

theorem mem_firstChart_centerRing_of_mem_affineModel (Z : GaussExtension Y) {f : Ω} (hf : f ∈ Z.A₁) : f ∈ X.C₁.R := by
  show f ∈ (X.C₁.R : Set Ω); rw [Z.hA₁.2]
  exact ⟨f, hf, 1, one_mem _, by simp, by simp⟩

variable {A : Subalgebra k Ω}

theorem apply_centerRingHom_eq_of_isLiftedPoint (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (ψ : A →ₐ[k] Ω)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1) :
    ∀ r : centerSubring X.C₂, ψ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
  refine ringHom_eq_of_isCentredPoint_of_eqOn_firstChart π₂ hπ₂ ((ψ : A →+* Ω).comp (centerRingHom hA)) (fun r hr => ?_)
  show ψ (centerRingHom hA r) = _
  rw [hψQb ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ (centerRingHom hA r) (by rw [← secondChartRingHom_eq_extendedPoint Z r]; rfl)]
  have e1 := hP₀.1 ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ ⟨_, centerRing_firstChart_le_centerSubalgebraAdjoin X hr⟩ ⟨_, hϑS ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ hr⟩ hr rfl rfl
  rw [← hπ₂P] at e1
  exact e1.symm

theorem algHom_eq_of_mem_chart_centerRing_of_isLiftedPoint [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, allGaussVars Z i ∈ S)
    (hA : ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A) (ψ : A →ₐ[k] Ω)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀))
    {Hs : Set Ω} (Γ : Algebra.adjoin k Hs →ₐ[k] Ω)
    (hΓ : ∀ (h : Algebra.adjoin k Hs) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h → F (ψ : A →+* Ω) = Γ h)
    (hHs1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Algebra.adjoin k Hs)
    (hHsv : ∀ i, allGaussVars Z i ∈ Algebra.adjoin k Hs)
    {t : Ω} (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k Hs) : Γ ⟨t, htH⟩ = π₁ ⟨t, centerRing_chart_le_centerSubalgebraAdjoin Z ht⟩ := by
  set B : Subalgebra k Ω := Algebra.adjoin k Hs ⊓ centerSubalgebraSupAdjoin Z.R₁ a with hBdef
  let πΓ : B →ₐ[k] Ω := Γ.comp (Subalgebra.inclusion inf_le_left)
  let π' : B →ₐ[k] Ω := π₁.comp (Subalgebra.inclusion inf_le_right)
  have h1 := apply_centerRingHom_eq_of_isLiftedPoint Z hA ϑ S hϑS ψ hψQb P₀ hP₀ π₂ hπ₂ hπ₂P
  have hs := nnnorm_shiftedParameter_le_radius hB Z hj c
  have huA : Y.u ∈ A := by have := hvA 0; rwa [variables_zero] at this
  have h2 := apply_letterVarValue_eq_secondScale_mul_shiftedParameter Z hA c ϑ hTh ψ huA hψQb hψd π₂ h1
  have hC1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → Z.Qb f ∈ Algebra.adjoin k Hs →
      Z.Qb f ∈ equalizerSubalgebra πΓ π' := by
    intro f hf hm
    have hmR : Z.Qb f ∈ Z.R₁.R := extendedPoint_mem_centerRing_chart Z (firstChart_centerRing_le_thirdChart X hf)
    refine (mem_equalizerSubalgebra πΓ π').2 ⟨⟨hm, centerRing_chart_le_centerSubalgebraAdjoin Z hmR⟩, ?_⟩
    show Γ ⟨Z.Qb f, hm⟩ = π₁ ⟨Z.Qb f, centerRing_chart_le_centerSubalgebraAdjoin Z hmR⟩
    rw [algHom_extendedPoint_eq_letterMove_of_mem_firstChart Z hA g hg.2.1 Γ (ψ : A →+* Ω) hΓ π₂ hπ₂ (shiftedParameter Z j c) hs h1 h2 f hf hm, hπ₂P]
    exact ho₁.1.1 f ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ ⟨Z.Qb f, centerRing_chart_le_centerSubalgebraAdjoin Z hmR⟩ hf rfl rfl
  have hv : ∀ i, allGaussVars Z i ∈ equalizerSubalgebra πΓ π' := by
    intro i
    refine (mem_equalizerSubalgebra πΓ π').2 ⟨⟨hHsv i, variables_mem_centerSubalgebraAdjoin Z i⟩, ?_⟩
    show Γ ⟨allGaussVars Z i, hHsv i⟩ = π₁ ⟨allGaussVars Z i, variables_mem_centerSubalgebraAdjoin Z i⟩
    have e := hΓ ⟨allGaussVars Z i, hHsv i⟩ (fun χ => χ ⟨allGaussVars Z i, hvA i⟩) ⟨_, IsPresentedFunction.const _⟩
      (by show allGaussVars Z i = g (allGaussVars Z i); rw [apply_variables_of_isCompatibleAutomorphism Z hg])
    rw [← e]
    show ψ ⟨allGaussVars Z i, hvA i⟩ = _
    rw [hψQb ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩ _ (extendedPoint_variables Z i).symm, hTh.2 i _ rfl, ho₁.2 i _ rfl]
    exact (hP₀.2.2 i ⟨allGaussVars Z i, hvS i⟩ rfl).symm
  have hD : denominatorRing Z ≤ equalizerSubalgebra πΓ π' := by
    refine denominatorRing_le_equalizerSubalgebra Z πΓ π' (fun f hf => hC1 f (mem_firstChart_centerRing_of_mem_affineModel Z hf) (hHs1 f hf)) ?_ (fun i => ?_)
    · have := hv 0; rwa [variables_zero] at this
    · have := hv i.succ; rwa [variables_succ] at this
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra πΓ π').1 (mem_equalizerSubalgebra_of_mem_chart_centerRing Z inf_le_right πΓ π' π₁ hπ₁.2 (fun f => rfl) hD ht ⟨htH, centerRing_chart_le_centerSubalgebraAdjoin Z ht⟩)
  exact e

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
