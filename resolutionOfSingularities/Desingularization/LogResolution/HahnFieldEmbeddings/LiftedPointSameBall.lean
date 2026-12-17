import Desingularization.LogResolution.HahnFieldEmbeddings.GenericSpecialization
import Desingularization.LogResolution.HahnFieldEmbeddings.CenterRingHomAgreement
import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraNearExtension
import Desingularization.LogResolution.HahnFieldEmbeddings.PresentedValue
import Desingularization.LogResolution.StableChartRefinement.HenselianFunctionsMapBall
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

variable {A : Subalgebra k Ω}

theorem letterMove_apply_eq_of_coe_eq (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (Q : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂) (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = Q)
    (i : Fin N) (f : centerSubalgebraSupAdjoin X.C₁ a) (hf : (f : Ω) = a i) : X.mΘ true (shiftedParameter Z j c) Q f = Q f :=
  (X.moves_apply_eq_of_mem_pointLevel_one _ (IdentityBallPoint.mem_pointLevel_one_of_isRestrictionSecondChart ⟨centerSubalgebraAdjoin_firstChart_le_secondChart, π₂, hπ₂, hπ₂P⟩) i f hf).1 true _ (nnnorm_shiftedParameter_le_radius hB Z hj c)

theorem isAdmissible_of_norm_sub_lt_one (χ ψ : A →ₐ[k] Ω) (hψ : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω)) (h : ∀ f, ‖χ f - ψ f‖ < 1) :
    Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (χ : A →+* Ω) := by
  refine LocalizationAtNormOne.isAdmissible_normLtOneIdeal_of_norm_le_one A χ (fun f => ?_) (fun f hf => ?_)
  · exact SecondChartExtension.norm_le_one_of_norm_sub_lt_one (hψ.1 f) (h f)
  · have h1 : ‖ψ f‖ < 1 := hψ.2 f (Ideal.subset_span hf)
    have e : χ f = (χ f - ψ f) + ψ f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h f) h1)

theorem exists_liesOver_sameBall_of_isLiftedPoint [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hGH : ExistsRingHomOfPresentedFunctions k Ω)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, allGaussVars Z i ∈ S)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : HasIdentityPrinciple Y.pushedGround A) (hA : ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A)
    (hdA : ∀ i, Fin.append a Y.c i ∈ A) (ψ : A →ₐ[k] Ω) (hAdm : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω))
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1)
    (hP₀a : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₀.1 f = a i)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀))
    (π : S →ₐ[k] Ω) (P : Point Z) (hP : IsLiftedPoint Z ϑ S π P) (π₂' : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω)
    (hπ₂' : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂') (hπ₂'P : π₂'.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P.1)
    (χ : A →ₐ[k] Ω) (hχψu : ∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖χ f - ψ f‖ ≤ θu)
    (hχQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A) (z : S), (f' : Ω) = Z.Qb f → (z : Ω) = ϑ f → χ f' = π z)
    (hχa : ∀ i (f' : A), (f' : Ω) = a i → χ f' = P.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩)
    (hχc : ∀ i (f' : A), (f' : Ω) = Y.c i → χ f' = shiftedParameter Z j c i * P.2 0) (hPu : ‖P.2 0 - Y.u‖ < ‖Y.u‖)
    (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁) (hκG : (κg : Set Ω) ⊆ G₁) (hT : T ⊆ Z.R₁.R)
    (hTrep : ∀ t ∈ T, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t)
    (hTH : ∀ h ∈ H₀, Z.Qb h ∈ T) (hTx : ∀ j, Z.R₁.x j ∈ T)
    (hxj : ∀ j, ∃ (hx : Z.R₁.x j ∈ A) (w : Ω) (W : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      g (Z.R₁.x j) = Z.R₁.x j * w ∧ IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W ⟨z₀, hz₀⟩ ∧ W (A.val : A →+* Ω) = w ∧ ‖w - z₀‖ < 1 ∧
      ‖w‖ = 1 ∧ z₀⁻¹ ∈ A ∧ ‖χ ⟨_, hx⟩ - ψ ⟨_, hx⟩‖ < ‖ψ ⟨_, hx⟩‖) :
    ∃ π₁' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, LiesOver Z π₁' (thetaMap Z true (shiftedParameter Z j c) P) ∧ IsInUnitBallOf Z.R₁.x π₁ π₁' := by
  classical
  have hχψ : ∀ f, ‖χ f - ψ f‖ < 1 := fun f => let ⟨_, h1, h2⟩ := hχψu; (h2 f).trans_lt h1
  have hκH : (Y.pushedGround : Set Ω) ⊆ generatorSet Z G₁ T := fun y hy => by
    obtain ⟨f, hf, e⟩ := (UniformNearness.mem_groundField_iff_exists_extendedPoint Z).1 hy
    exact Or.inl (Or.inl (Or.inl ⟨f, hκG hf, e⟩))
  have hrep := exists_isPresentedFunction_of_mem_generatorSet Z hg hA hvA hdA hG₁ hTrep
  have hAdmχ := isAdmissible_of_norm_sub_lt_one χ ψ hAdm hχψ
  obtain ⟨Γ₀, hl₀, hΓ₀⟩ := hGH Y.pushedGround A hA1 hIC g (generatorSet Z G₁ T) (UniformNearness.isUniformlyNearId_of_isCompatibleAutomorphism hg) hκH hrep ψ hAdm
  obtain ⟨Γ, hl, hΓ⟩ := hGH Y.pushedGround A hA1 hIC g (generatorSet Z G₁ T) (UniformNearness.isUniformlyNearId_of_isCompatibleAutomorphism hg) hκH hrep χ hAdmχ
  have hΓ₀u : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h →
      F (ψ : A →+* Ω) = Γ₀ h := fun h F hF e => (hΓ₀ h).2 F hF e
  have hΓu : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h →
      F (χ : A →+* Ω) = Γ h := fun h F hF e => (hΓ h).2 F hF e
  have hR : ∀ t (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k (generatorSet Z G₁ T)),
      Γ₀ ⟨t, htH⟩ = π₁ ⟨t, centerRing_chart_le_centerSubalgebraAdjoin Z ht⟩ := fun t ht htH =>
    algHom_eq_of_mem_chart_centerRing_of_isLiftedPoint hB Z hj hg c ϑ hTh S hϑS hvS hA hvA ψ hψQb hψd P₀ hP₀ π₂ hπ₂ hπ₂P π₁ hπ₁ ho₁ Γ₀ hΓ₀u
      (extendedPoint_mem_adjoin_generatorSet Z hG₁) (variables_mem_adjoin_generatorSet Z G₁ T) ht htH
  have haA : ∀ i, a i ∈ A := fun i => by
    have := hdA (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have haH : ∀ i, a i ∈ Algebra.adjoin k (generatorSet Z G₁ T) := fun i => by
    have := append_familyParams_mem_adjoin_generatorSet Z G₁ T (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have hψa : ∀ i, ψ ⟨a i, haA i⟩ = a i := fun i => by
    rw [hψd (Fin.castAdd X.e i) _ (by rw [Fin.append_left])]
    simp [arrowParameterValues]
  have hΓa : ∀ i, Γ ⟨a i, haH i⟩ = χ ⟨a i, haA i⟩ ∧ Γ₀ ⟨a i, haH i⟩ = ψ ⟨a i, haA i⟩ := by
    intro i
    have hF : PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) (fun χ' : A →+* Ω => χ' ⟨a i, haA i⟩) := ⟨_, IsPresentedFunction.const _⟩
    have hv : (fun χ' : A →+* Ω => χ' ⟨a i, haA i⟩) (A.val : A →+* Ω) = g (a i) := (apply_tuple_eq_of_isCompatibleAutomorphism hg i).symm
    exact ⟨(hΓu ⟨a i, haH i⟩ _ hF hv).symm, (hΓ₀u ⟨a i, haH i⟩ _ hF hv).symm⟩
  have hvval : ∀ i, Γ ⟨_, variables_mem_adjoin_generatorSet Z G₁ T i⟩ = χ ⟨_, hvA i⟩ := fun i =>
    (hΓu ⟨_, variables_mem_adjoin_generatorSet Z G₁ T i⟩ (fun χ' : A →+* Ω => χ' ⟨_, hvA i⟩) ⟨_, IsPresentedFunction.const _⟩ (apply_variables_of_isCompatibleAutomorphism Z hg i).symm).symm
  have hπ₁a : ∀ i (ht : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a), π₁ ⟨a i, ht⟩ = a i := by
    intro i ht
    have e := ho₁.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, ht⟩ rfl rfl
    rw [← e]
    show X.mΘ true (shiftedParameter Z j c) P₀.1 ⟨a i, _⟩ = a i
    rw [letterMove_apply_eq_of_coe_eq hB Z hj c P₀.1 π₂ hπ₂ hπ₂P i _ rfl]
    exact hP₀a i _ rfl
  have hHsH : ∀ h ∈ Desingularization.LogResolution.PushedBall.groundUnion κg H₀, Z.Qb h ∈ Algebra.adjoin k (generatorSet Z G₁ T) := by
    rintro h (hh | hh)
    · exact Algebra.subset_adjoin (hκH ((UniformNearness.mem_groundField_iff_exists_extendedPoint Z).2 ⟨h, hh, rfl⟩))
    · exact mem_adjoin_generatorSet_of_mem Z G₁ T (hTH h hh)
  have hHR : ∀ h ∈ Desingularization.LogResolution.PushedBall.groundUnion κg H₀, Z.Qb h ∈ Z.R₁.R := fun h hh => by
    rw [← SetLike.mem_coe, hH₀]; exact le_centerSubalgebra (w := normValuation Ω) _ (Algebra.subset_adjoin ⟨h, hh, rfl⟩)
  obtain ⟨π₁', hnear, hval⟩ := exists_near_eq_on_centerSubalgebraAdjoin_chart Z H₀ hH₀ hHsH haH Γ Γ₀ π₁ hπ₁
    (fun h hh ht htH => by rw [hR _ (hHR h hh) htH])
    (fun i ht htH => by rw [(hΓa i).2, hψa, hπ₁a i ht])
    (fun h => (LocalizationAtNormOne.norm_sub_lt_one_and_norm_le_one_of_near A χ ψ hAdmχ hAdm hχψ _ g Γ Γ₀ hΓ hΓ₀ h).1)
  have hP1R : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂' ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ :=
    apply_centerRingHom_eq_of_comp_inclusion_eq Z hA χ P.1 (fun f f' hf e => (hχQb f f' ⟨ϑ f, hϑS f hf⟩ e rfl).trans
      (hP.1 f ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ ⟨ϑ f, hϑS f hf⟩ hf rfl rfl).symm) π₂' hπ₂' hπ₂'P
  have huA : Y.u ∈ A := by have := hvA 0; rwa [variables_zero] at this
  have hχu : χ ⟨Y.u, huA⟩ = P.2 0 := by
    rw [hχQb ⟨allGaussVars Z 0, variables_mem_adjoinTuple Z 0⟩ ⟨Y.u, huA⟩ ⟨allGaussVars Z 0, hvS 0⟩ (by rw [extendedPoint_variables, variables_zero]) (hTh.2 0 _ rfl).symm]
    exact (hP.2.2 0 _ rfl).symm
  have hPu0 : P.2 0 ≠ 0 := by
    intro h0
    have := SecondChartExtension.norm_eq_of_norm_sub_lt hPu
    rw [h0, norm_zero] at this
    exact gaussVariable_ne_zero Y (norm_eq_zero.1 this.symm)
  have h2 := apply_letterVarValue_eq_mul_shiftedParameter Z hA j c χ huA (P.2 0) hPu0 hχu (fun i => hχc i _ rfl) π₂' hP1R
  have hgen : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → X.mΘ true (shiftedParameter Z j c) P.1 f₀ = π₁' f₁ := by
    intro f f₀ f₁ hf h0 h1
    have hm := extendedPoint_mem_adjoin_generatorSet Z (T := T) hG₁ f hf
    have hmR : Z.Qb f ∈ centerSubalgebraSupAdjoin Z.R₁ a := by rw [← h1]; exact f₁.2
    have ef : f₁ = ⟨Z.Qb f, hmR⟩ := Subtype.ext h1
    rw [ef, hval _ hmR hm, algHom_extendedPoint_eq_letterMove_of_mem_firstChart Z hA g hg.2.1 Γ (χ : A →+* Ω) hΓu π₂' hπ₂' (shiftedParameter Z j c) (nnnorm_shiftedParameter_le_radius hB Z hj c) hP1R h2 f
      (mem_firstChart_centerRing_of_mem_affineModel Z hf) hm, hπ₂'P]
    congr 1
    exact Subtype.ext h0.symm
  have ha' : ∀ i (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f₀ : Ω) = a i → (f₁ : Ω) = a i →
      X.mΘ true (shiftedParameter Z j c) P.1 f₀ = π₁' f₁ := by
    intro i f₀ f₁ h0 h1
    rw [letterMove_apply_eq_of_coe_eq hB Z hj c P.1 π₂' hπ₂' hπ₂'P i f₀ h0]
    have hmR : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a := by rw [← h1]; exact f₁.2
    have ef : f₁ = ⟨a i, hmR⟩ := Subtype.ext h1
    have ef0 : f₀ = ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ := Subtype.ext h0
    rw [ef, ef0, hval (a i) hmR (haH i), (hΓa i).1, hχa i _ rfl]
  have hvars : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = allGaussVars Z i → π₁' f = P.2 i := by
    intro i f hf
    have hmR : allGaussVars Z i ∈ centerSubalgebraSupAdjoin Z.R₁ a := by rw [← hf]; exact f.2
    have ef : f = ⟨allGaussVars Z i, hmR⟩ := Subtype.ext hf
    rw [ef, hval _ hmR (variables_mem_adjoin_generatorSet Z G₁ T i), hvval i,
      hχQb ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩ ⟨_, hvA i⟩ ⟨allGaussVars Z i, hvS i⟩ (extendedPoint_variables Z i).symm (hTh.2 i _ rfl).symm]
    exact (hP.2.2 i _ rfl).symm
  have hunif : ∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖π₁' f - π₁ f‖ ≤ θu := by
    obtain ⟨θ₁, h1, k1⟩ := hl
    obtain ⟨θ₂, h2', k2⟩ := hχψu
    obtain ⟨θ₃, h3, k3⟩ := hl₀
    obtain ⟨θ, h0, hθ, hb⟩ := UniformNearness.exists_lt_one_norm_sub_le_on_union_finite π₁ π₁' hnear (κ := (Y.pushedGround : Set Ω))
      ⟨max θ₁ (max θ₂ θ₃), max_lt h1 (max_lt h2' h3), fun f hf => by
        have hfH : (f : Ω) ∈ Algebra.adjoin k (generatorSet Z G₁ T) := Algebra.subset_adjoin (hκH hf)
        obtain ⟨y, hy, ey⟩ := (UniformNearness.mem_groundField_iff_exists_extendedPoint Z).1 hf
        have hfR : (f : Ω) ∈ Z.R₁.R := ey ▸ hHR y (Or.inl hy)
        have e1 : π₁' f = Γ ⟨f, hfH⟩ := hval _ f.2 hfH
        have e2 : π₁ f = Γ₀ ⟨f, hfH⟩ := (hR _ hfR hfH).symm
        let fA : A := ⟨f, hIC.1 _ hf⟩
        have e3 : π₁' f - π₁ f = (Γ ⟨f, hfH⟩ - χ fA) + ((χ fA - ψ fA) + -(Γ₀ ⟨f, hfH⟩ - ψ fA)) := by
          rw [e1, e2]; ring
        rw [e3]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (k1 _ fA hf rfl) ?_)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (k2 fA) ?_)
        rw [norm_neg]; exact k3 _ fA hf rfl⟩
      (F := ((fun f => Z.Qb f) '' (H₀ : Set _)) ∪ Set.range a) ((H₀.finite_toSet.image _).union (Set.finite_range a))
    refine ⟨θ, hθ, UniformNearness.norm_sub_le_on_centerSubalgebra (centerSubalgebraAdjoin_chart_eq_centerSubalgebra Z H₀ hH₀) π₁ π₁' (fun f => (hπ₁.1 f).1)
      (fun f => SecondChartExtension.norm_le_one_of_norm_sub_lt_one (hπ₁.1 f).1 (hnear f)) h0 fun f hf => hb f ?_⟩
    rcases hf with ⟨h, hh | hh, e⟩ | hf
    · exact Or.inl ((UniformNearness.mem_groundField_iff_exists_extendedPoint Z).2 ⟨h, hh, e⟩)
    · exact Or.inr (Or.inl ⟨h, hh, e⟩)
    · exact Or.inr (Or.inr hf)
  refine ⟨π₁', ⟨⟨eq_on_firstChart_of_eq_on_affineModel Z _ π₁' hgen, ha'⟩, hvars⟩, hunif, fun j f hf => ?_⟩
  obtain ⟨hx, w, W, z₀, hz₀, hw, hW, hWv, hwz, hw1, hzi, hrel⟩ := hxj j
  have hxH : Z.R₁.x j ∈ Algebra.adjoin k (generatorSet Z G₁ T) := mem_adjoin_generatorSet_of_mem Z G₁ T (hTx j)
  have hxR : Z.R₁.x j ∈ Z.R₁.R := hT (hTx j)
  have ef : f = ⟨Z.R₁.x j, centerRing_chart_le_centerSubalgebraAdjoin Z hxR⟩ := Subtype.ext hf
  obtain ⟨-, -, hlt⟩ := LocalizationAtNormOne.isPresentedValueAt_eq_mul_and_norm_sub_lt A χ ψ hAdmχ hAdm hχψ _ g Γ Γ₀ hΓ hΓ₀ ⟨_, hxH⟩ hx w hw W z₀ hz₀ hW
    hWv hwz hw1 hzi hrel
  rw [ef, hval _ _ hxH, ← hR _ hxR hxH]
  exact hlt

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
