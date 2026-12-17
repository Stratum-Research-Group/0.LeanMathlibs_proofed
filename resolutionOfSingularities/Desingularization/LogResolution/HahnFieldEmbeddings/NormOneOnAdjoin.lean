import Desingularization.LogResolution.HahnFieldEmbeddings.ChartGeneratorSet
import Desingularization.LogResolution.StableChartRefinement.UniformNearIdentity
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

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  have e : x = (x - y) + y := by ring
  rw [e, ← hy]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hy]; exact h.ne) |>.trans
    (max_eq_right (by rw [hy]; exact h.le))

variable {A : Subalgebra k Ω}

theorem norm_apply_eq_one_of_mem_adjoin_union_range [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hGH : ExistsRingHomOfPresentedFunctions k Ω)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, allGaussVars Z i ∈ S)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : HasIdentityPrinciple Y.pushedGround A) (hA : ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A)
    (hdA : ∀ i, Fin.append a Y.c i ∈ A) (ψ : A →ₐ[k] Ω) (hAdm : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω))
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀))
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁) (hκG : (κg : Set Ω) ⊆ G₁) (hT : T ⊆ Z.R₁.R)
    (hTrep : ∀ t ∈ T, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t)
    {q : Ω} (hq : q ∈ Algebra.adjoin k (T ∪ Set.range (Fin.append a Y.c)))
    (Fq : (A →+* Ω) → Ω) (z₀ : A) (hFq : IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) Fq z₀) (hFqv : Fq (A.val : A →+* Ω) = g q)
    (hz₀ : ‖ψ z₀‖ = 1)
    (B : Subalgebra k Ω) (σ : B →ₐ[k] Ω)
    (hBdef : B = Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)))
    (hσ1 : ∀ (f : B) (f' : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f')
    (hσd : ∀ i (f : B), (f : Ω) = Fin.append a Y.c i → σ f = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (f : B) (hf : (f : Ω) = q) : ‖σ f‖ = 1 := by
  have hsub : (Y.pushedGround : Set Ω) ⊆ generatorSet Z G₁ T := fun y hy => by
    obtain ⟨f, hf, rfl⟩ := (UniformNearness.mem_groundField_iff_exists_extendedPoint Z).1 hy
    exact Or.inl (Or.inl (Or.inl ⟨f, hκG hf, rfl⟩))
  obtain ⟨Γ, -, hΓ⟩ := hGH Y.pushedGround A hA1 hIC g (generatorSet Z G₁ T) (UniformNearness.isUniformlyNearId_of_isCompatibleAutomorphism hg) hsub
    (exists_isPresentedFunction_of_mem_generatorSet Z hg hA hvA hdA hG₁ hTrep) ψ hAdm
  have hΓu : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h →
      F (ψ : A →+* Ω) = Γ h := fun h F hF e => (hΓ h).2 F hF e
  have hR : ∀ t (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k (generatorSet Z G₁ T)),
      Γ ⟨t, htH⟩ = π₁ ⟨t, centerRing_chart_le_centerSubalgebraAdjoin Z ht⟩ := fun t ht htH =>
    algHom_eq_of_mem_chart_centerRing_of_isLiftedPoint hB Z hj hg c ϑ hTh S hϑS hvS hA hvA ψ hψQb hψd P₀ hP₀ π₂ hπ₂ hπ₂P π₁ hπ₁ ho₁ Γ hΓu
      (extendedPoint_mem_adjoin_generatorSet Z hG₁) (variables_mem_adjoin_generatorSet Z G₁ T) ht htH
  have hd : ∀ i, Γ ⟨_, append_familyParams_mem_adjoin_generatorSet Z G₁ T i⟩ = arrowParameterValues Y (constantsAtRatio Z j c) i := by
    intro i
    have e := hΓu ⟨_, append_familyParams_mem_adjoin_generatorSet Z G₁ T i⟩ (fun χ => χ ⟨_, hdA i⟩) ⟨_, IsPresentedFunction.const _⟩
      (show g (Fin.append a Y.c i) = Fin.append a Y.c i by
      rw [hg.2.1 _ ((le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩))]
      exact Y.Θp.apply_param_eq i).symm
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
      rw [hσ1 ⟨t, hRB (hT ht)⟩ ⟨t, centerRing_chart_le_centerSubalgebraAdjoin Z (hT ht)⟩ (hT ht) rfl, hR t (hT ht)]
    · refine (mem_equalizerSubalgebra πσ πΓ).2 ⟨⟨hdB i, append_familyParams_mem_adjoin_generatorSet Z G₁ T i⟩, ?_⟩
      show σ ⟨_, hdB i⟩ = Γ ⟨_, append_familyParams_mem_adjoin_generatorSet Z G₁ T i⟩
      rw [hσd i _ rfl, hd i]
  obtain ⟨hqB', eq⟩ := (mem_equalizerSubalgebra πσ πΓ).1 (Algebra.adjoin_le hgen hq)
  have ef : f = ⟨q, hqB'.1⟩ := Subtype.ext hf
  rw [ef]
  change σ ⟨q, hqB'.1⟩ = Γ ⟨q, hqB'.2⟩ at eq
  rw [eq, ← hΓu ⟨q, hqB'.2⟩ Fq ⟨_, hFq⟩ hFqv]
  exact norm_eq_one_of_norm_sub_lt_one hz₀ (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hFq (ψ : A →+* Ω) hAdm).1

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
