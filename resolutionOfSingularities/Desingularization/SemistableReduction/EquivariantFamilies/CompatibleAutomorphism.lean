import Desingularization.SemistableReduction.EquivariantFamilies.ShiftedParameterRadius
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem apply_variables_of_isCompatibleAut (Z : LaterGaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g) (i : Fin (Z.m + 1)) : g (parameterAndGaussVariables Z i) = parameterAndGaussVariables Z i := by
  rcases variables_eq_parameter_or_gaussVariables Z i with h | ⟨l, h⟩ <;> rw [h]
  · rw [hg.2.1 _ (parameter_mem_adjoinTuple_fieldRange Y)]; exact Y.families_apply_generator_eq.2
  · exact hg.2.2.1 l

theorem mem_firstChart_localRing_of_mem_affineModel (Z : LaterGaussExtension Y) {f : Ω} (hf : f ∈ Z.A₁) : f ∈ X.C₁.R := by
  show f ∈ (X.C₁.R : Set Ω); rw [Z.hA₁.2]
  exact ⟨f, hf, 1, one_mem _, by simp, by simp⟩

variable {A : Subalgebra k Ω}

theorem apply_chartSubringHom_eq_of_isPointOverComp (Z : LaterGaussExtension Y) (hA : ContainsPushedGenerators Y A) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (ψ : A →ₐ[k] Ω)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) = P₀.1) :
    ∀ r : chartSubring X.C₂, ψ (chartSubringHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩ := by
  refine apply_eq_centredPoint_of_eq_on_firstChart π₂ hπ₂ ((ψ : A →+* Ω).comp (chartSubringHom hA)) (fun r hr => ?_)
  show ψ (chartSubringHom hA r) = _
  rw [hψQb ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ (chartSubringHom hA r) (by rw [← secondChartRingHom_eq_extendedEmbedding Z r]; rfl)]
  have e1 := hP₀.1 ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ ⟨_, firstChart_le_productChartRing X hr⟩ ⟨_, hϑS ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ hr⟩ hr rfl rfl
  rw [← hπ₂P] at e1
  exact e1.symm

theorem hom_apply_eq_liesOver_of_mem_chart_localRing [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, parameterAndGaussVariables Z i ∈ S)
    (hA : ContainsPushedGenerators Y A) (hvA : ∀ i, parameterAndGaussVariables Z i ∈ A) (ψ : A →ₐ[k] Ω)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = parameterValues Y (polynomialConstants Z j c) i)
    (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) = P₀.1)
    (π₁ : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (actParameter Z true (shiftedParam Z j c) P₀))
    {Hs : Set Ω} (Γ : Algebra.adjoin k Hs →ₐ[k] Ω)
    (hΓ : ∀ (h : Algebra.adjoin k Hs) F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F → F (A.val : A →+* Ω) = g h → F (ψ : A →+* Ω) = Γ h)
    (hHs1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Algebra.adjoin k Hs)
    (hHsv : ∀ i, parameterAndGaussVariables Z i ∈ Algebra.adjoin k Hs)
    {t : Ω} (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k Hs) : Γ ⟨t, htH⟩ = π₁ ⟨t, chart_le_productChartRing Z ht⟩ := by
  set B : Subalgebra k Ω := Algebra.adjoin k Hs ⊓ productChartRing Z.R₁ a with hBdef
  let πΓ : B →ₐ[k] Ω := Γ.comp (Subalgebra.inclusion inf_le_left)
  let π' : B →ₐ[k] Ω := π₁.comp (Subalgebra.inclusion inf_le_right)
  have h1 := apply_chartSubringHom_eq_of_isPointOverComp Z hA ϑ S hϑS ψ hψQb P₀ hP₀ π₂ hπ₂ hπ₂P
  have hs := nnnorm_shiftedParam_le_radius hB Z hj c
  have huA : Y.u ∈ A := by have := hvA 0; rwa [variables_zero] at this
  have h2 := apply_scaledTranslation_of_isSpecializationMap Z hA c ϑ hTh ψ huA hψQb hψd π₂ h1
  have hC1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → Z.Qb f ∈ Algebra.adjoin k Hs →
      Z.Qb f ∈ equalizerSubalgebra πΓ π' := by
    intro f hf hm
    have hmR : Z.Qb f ∈ Z.R₁.R := extendedEmbedding_mem_chart_localRing Z (firstChart_localRing_le_thirdChart X hf)
    refine (mem_equalizerSubalgebra πΓ π').2 ⟨⟨hm, chart_le_productChartRing Z hmR⟩, ?_⟩
    show Γ ⟨Z.Qb f, hm⟩ = π₁ ⟨Z.Qb f, chart_le_productChartRing Z hmR⟩
    rw [hom_extendedEmbedding_eq_letterMove Z hA g hg.2.1 Γ (ψ : A →+* Ω) hΓ π₂ hπ₂ (shiftedParam Z j c) hs h1 h2 f hf hm, hπ₂P]
    exact ho₁.1.1 f ⟨f, firstChart_le_productChartRing X hf⟩ ⟨Z.Qb f, chart_le_productChartRing Z hmR⟩ hf rfl rfl
  have hv : ∀ i, parameterAndGaussVariables Z i ∈ equalizerSubalgebra πΓ π' := by
    intro i
    refine (mem_equalizerSubalgebra πΓ π').2 ⟨⟨hHsv i, variables_mem_productChartRing Z i⟩, ?_⟩
    show Γ ⟨parameterAndGaussVariables Z i, hHsv i⟩ = π₁ ⟨parameterAndGaussVariables Z i, variables_mem_productChartRing Z i⟩
    have e := hΓ ⟨parameterAndGaussVariables Z i, hHsv i⟩ (fun χ => χ ⟨parameterAndGaussVariables Z i, hvA i⟩) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩
      (by show parameterAndGaussVariables Z i = g (parameterAndGaussVariables Z i); rw [apply_variables_of_isCompatibleAut Z hg])
    rw [← e]
    show ψ ⟨parameterAndGaussVariables Z i, hvA i⟩ = _
    rw [hψQb ⟨parameterAndGaussVariables Z i, variables_mem_adjoinTuple Z i⟩ _ (extendedEmbedding_variables Z i).symm, hTh.2 i _ rfl, ho₁.2 i _ rfl]
    exact (hP₀.2.2 i ⟨parameterAndGaussVariables Z i, hvS i⟩ rfl).symm
  have hD : denominatorRing Z ≤ equalizerSubalgebra πΓ π' := by
    refine denominatorRing_le_equalizerSubalgebra Z πΓ π' (fun f hf => hC1 f (mem_firstChart_localRing_of_mem_affineModel Z hf) (hHs1 f hf)) ?_ (fun i => ?_)
    · have := hv 0; rwa [variables_zero] at this
    · have := hv i.succ; rwa [variables_succ] at this
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra πΓ π').1 (mem_equalizerSubalgebra_of_mem_chart_localRing Z inf_le_right πΓ π' π₁ hπ₁.2 (fun f => rfl) hD ht ⟨htH, chart_le_productChartRing Z ht⟩)
  exact e

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
