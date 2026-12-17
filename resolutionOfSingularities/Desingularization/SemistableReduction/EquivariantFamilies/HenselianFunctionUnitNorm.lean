import Desingularization.SemistableReduction.EquivariantFamilies.GeneratorSet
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

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  have e : x = (x - y) + y := by ring
  rw [e, ← hy]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hy]; exact h.ne) |>.trans
    (max_eq_right (by rw [hy]; exact h.le))

variable {A : Subalgebra k Ω}

theorem norm_apply_eq_one_of_isHenselianFunctionWithResidue [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (hGH : ExistsHomOfHenselianRepresentation k Ω)
    (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, parameterAndGaussVariables Z i ∈ S)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : IsIntegrallyClosed A) (hA : ContainsPushedGenerators Y A) (hvA : ∀ i, parameterAndGaussVariables Z i ∈ A)
    (hdA : ∀ i, Fin.append a Y.c i ∈ A) (ψ : A →ₐ[k] Ω) (hAdm : Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (ψ : A →+* Ω))
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = parameterValues Y (polynomialConstants Z j c) i)
    (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) = P₀.1)
    (π₁ : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (actParameter Z true (shiftedParam Z j c) P₀))
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁) (hT : T ⊆ Z.R₁.R)
    (hTrep : ∀ t ∈ T, ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g t)
    {q : Ω} (hq : q ∈ Algebra.adjoin k (T ∪ Set.range (Fin.append a Y.c)))
    (Fq : (A →+* Ω) → Ω) (z₀ : A) (hFq : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) Fq z₀) (hFqv : Fq (A.val : A →+* Ω) = g q)
    (hz₀ : ‖ψ z₀‖ = 1)
    (B : Subalgebra k Ω) (σ : B →ₐ[k] Ω)
    (hBdef : B = Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)))
    (hσ1 : ∀ (f : B) (f' : productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f')
    (hσd : ∀ i (f : B), (f : Ω) = Fin.append a Y.c i → σ f = parameterValues Y (polynomialConstants Z j c) i)
    (f : B) (hf : (f : Ω) = q) : ‖σ f‖ = 1 := by
  obtain ⟨Γ, hΓ⟩ := hGH A hA1 hIC g (generatorSet Z G₁ T) (exists_isHenselianFunction_of_mem_generatorSet Z hg hA hvA hdA hG₁ hTrep) ψ hAdm
  have hΓu : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F → F (A.val : A →+* Ω) = g h →
      F (ψ : A →+* Ω) = Γ h := fun h F hF e => (hΓ h).2 F hF e
  have hR : ∀ t (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k (generatorSet Z G₁ T)),
      Γ ⟨t, htH⟩ = π₁ ⟨t, chart_le_productChartRing Z ht⟩ := fun t ht htH =>
    hom_apply_eq_liesOver_of_mem_chart_localRing hB Z hj hg c ϑ hTh S hϑS hvS hA hvA ψ hψQb hψd P₀ hP₀ π₂ hπ₂ hπ₂P π₁ hπ₁ ho₁ Γ hΓu
      (extendedEmbedding_mem_adjoin_generatorSet Z hG₁) (variables_mem_adjoin_generatorSet Z G₁ T) ht htH
  have hd : ∀ i, Γ ⟨_, append_mem_adjoin_generatorSet Z G₁ T i⟩ = parameterValues Y (polynomialConstants Z j c) i := by
    intro i
    have e := hΓu ⟨_, append_mem_adjoin_generatorSet Z G₁ T i⟩ (fun χ => χ ⟨_, hdA i⟩) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩ (apply_append_eq_of_isCompatibleAut hg i).symm
    rw [← e]
    exact hψd i _ rfl
  set B' : Subalgebra k Ω := B ⊓ Algebra.adjoin k (generatorSet Z G₁ T)
  let πσ : B' →ₐ[k] Ω := σ.comp (Subalgebra.inclusion inf_le_left)
  let πΓ : B' →ₐ[k] Ω := Γ.comp (Subalgebra.inclusion inf_le_right)
  have hRB : Z.R₁.R ≤ B := by rw [hBdef]; exact le_sup_left
  have hdB : ∀ i, Fin.append a Y.c i ∈ B := fun i => by
    rw [hBdef]; exact (le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hgen : T ∪ Set.range (Fin.append a Y.c) ⊆ equalizerSubalgebra πσ πΓ := by
    rintro t (ht | ⟨i, rfl⟩)
    · refine (mem_equalizerSubalgebra πσ πΓ).2 ⟨⟨hRB (hT ht), mem_adjoin_generatorSet_of_mem Z G₁ T ht⟩, ?_⟩
      show σ ⟨t, hRB (hT ht)⟩ = Γ ⟨t, mem_adjoin_generatorSet_of_mem Z G₁ T ht⟩
      rw [hσ1 ⟨t, hRB (hT ht)⟩ ⟨t, chart_le_productChartRing Z (hT ht)⟩ (hT ht) rfl, hR t (hT ht)]
    · refine (mem_equalizerSubalgebra πσ πΓ).2 ⟨⟨hdB i, append_mem_adjoin_generatorSet Z G₁ T i⟩, ?_⟩
      show σ ⟨_, hdB i⟩ = Γ ⟨_, append_mem_adjoin_generatorSet Z G₁ T i⟩
      rw [hσd i _ rfl, hd i]
  obtain ⟨hqB', eq⟩ := (mem_equalizerSubalgebra πσ πΓ).1 (Algebra.adjoin_le hgen hq)
  have ef : f = ⟨q, hqB'.1⟩ := Subtype.ext hf
  rw [ef]
  change σ ⟨q, hqB'.1⟩ = Γ ⟨q, hqB'.2⟩ at eq
  rw [eq, ← hΓu ⟨q, hqB'.2⟩ Fq ⟨_, hFq⟩ hFqv]
  exact norm_eq_one_of_norm_sub_lt_one hz₀ (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hFq (ψ : A →+* Ω) hAdm).1

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
