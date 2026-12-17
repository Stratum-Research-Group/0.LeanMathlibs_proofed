import Desingularization.LogResolution.HahnFieldEmbeddings.CenteredPointInclusion
import Desingularization.LogResolution.StableChartRefinement.ShiftedDynamics
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem nnnorm_specializedParameter_le_radius (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (Q : Point Z) (h0 : ‖Q.2 0‖ = ‖Y.u‖) (hb : ‖Q.2 j.succ‖ = ‖Z.b j‖) :
    ∀ i, ‖specializedParameter Z j c Q i‖₊ ≤ X.ρ := by
  intro i
  have hru : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have h2 : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
  have h1 : ‖specializedParameter Z j c Q i‖ ≤ 1 / Y.ru := by
    rw [← norm_gaussVariable]; exact norm_specializedParameter_le hB.triv Z hj c Q h0 hb i
  have h3 : (1 : ℝ) / Y.ru ≤ X.ρ := by rw [div_le_iff₀ hru]; linarith
  have : (‖specializedParameter Z j c Q i‖₊ : ℝ) ≤ X.ρ := by rw [coe_nnnorm]; exact h1.trans h3
  exact_mod_cast this

theorem isLiftedPoint_thetaMap [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange)
    (hOK : IsLinkedThickChart κg ϑ C')
    (S : Subalgebra k Ω) (hTh : IsSpecialisationAt Z j c ϑ) (hS : (S : Set Ω) = localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R)
    (hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) (hνS : ((X.ν₂ : K) : Ω) / Y.u ∈ S)
    (hvl : ∀ i, allGaussVars Z i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R)
    (hvm : ∀ i, ∃ e : Fin C'.r → ℤ, allGaussVars Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖allGaussVars Z i / ∏ l, C'.x l ^ e l‖ = 1)
    (Q : Point Z) (π : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π)
    (hP1 : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1)
    (hP2 : ∀ i (z : S), (z : Ω) = allGaussVars Z i → Q.2 i = π z) (hPt : SecondChartExtension.IsRestrictionSecondChart X Q.1) :
    IsLiftedPoint Z ϑ S π (thetaMap Z true (specializedParameter Z j c Q) Q) := by
  have hC2S : X.C₂.R ≤ S := fun f hf => mem_of_coe_eq_localHenselization C' S hS (hC2 f hf)
  have hπ1 : ∀ f : S, ‖π f - f‖ < 1 := SecondChartExtension.norm_sub_lt_one_of_isInUnitBall hπ
  have huS : Y.u ∈ S := mem_of_coe_eq_localHenselization C' S hS (hvl 0)
  let uS : S := ⟨Y.u, huS⟩
  have hQu : Q.2 0 = π uS := hP2 0 uS rfl
  have hnu : ‖π uS‖ = ‖Y.u‖ := by
    obtain ⟨e, he, he1⟩ := hvm 0
    exact SecondChartExtension.norm_apply_eq_of_isInUnitBall C' S hS π hπ uS e he he1
  have hQ0 : Q.2 0 ≠ 0 := by
    rw [hQu]; intro h0; rw [h0, norm_zero] at hnu; exact gaussVariable_ne_zero Y (norm_eq_zero.1 hnu.symm)
  have hbS : Z.b j ∈ S := mem_of_coe_eq_localHenselization C' S hS (hvl j.succ)
  let bS : S := ⟨Z.b j, hbS⟩
  have hQb : Q.2 j.succ = π bS := hP2 j.succ bS (by simp [bS, ChartDynamics.allGaussVars])
  have hnb : ‖π bS‖ = ‖Z.b j‖ := by
    obtain ⟨e, he, he1⟩ := hvm j.succ
    exact SecondChartExtension.norm_apply_eq_of_isInUnitBall C' S hS π hπ bS e he he1
  let ωS : S := ⟨Z.b j / Y.u, gaussVars_div_mem_localHenselization Z hj C' S hS hvm⟩
  have hωπ : π ωS * π uS = π bS := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    show Z.b j / Y.u * Y.u = Z.b j
    rw [div_mul_cancel₀ _ (gaussVariable_ne_zero Y)]
  have hsρ := nnnorm_specializedParameter_le_radius hB Z hj c Q (by rw [hQu, hnu]) (by rw [hQb, hnb])
  set s := specializedParameter Z j c Q with hs
  obtain ⟨h, π₂, hπ₂, hcomp⟩ := hPt
  have hlev1 : Q.1 ∈ X.Lev 1 := by
    have h6 := X.lev_top h π₂ hπ₂
    rw [hcomp] at h6
    exact X.lev_anti 1 (X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 h6))))
  refine ⟨fun f f₀ z hf hf₀ hz => ?_, fun i f₀ hf₀ => ?_, fun i z hz => hP2 i z hz⟩
  swap
  · show ‖X.mΘ true s Q.1 f₀ - a i‖ < 1
    rw [(X.moves_apply_eq_of_mem_pointLevel_one Q.1 hlev1 i f₀ hf₀).1 true s hsρ]; exact hPa i f₀ hf₀
  show X.mΘ true s Q.1 f₀ = π z
  have hfK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
  let bK : centerSubring X.C₁ := ⟨⟨f, hfK⟩, hf⟩
  have h₁ : X.C₁.R ≤ centerSubalgebraSupAdjoin X.C₁ a := MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a
  have h₂ : X.C₂.R ≤ centerSubalgebraSupAdjoin X.C₂ a := MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a
  have hmeq := (X.mΘ_eq h h₁ h₂ π₂ hπ₂).1 true s hsρ
  rw [hcomp] at hmeq
  have hL1 : X.mΘ true s Q.1 f₀ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ h₂ π₂) fun i => restrictToCenterSubring X.C₂ h₂ π₂ X.ν₂ * s i) bK := by
    rw [← hmeq]
    show _ = X.mΘ true s Q.1 ⟨_, _⟩
    exact congrArg _ (Subtype.ext hf₀.symm)
  have hR1 := hTh.1 (restrictPoint K.val (centerSubring X.C₂)) (fun _ => rfl) bK f rfl
  let ι : centerSubring X.C₂ →+* S :=
    { toFun := fun r => ⟨((r : K) : Ω), hC2S r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let tS : S := ⟨((X.ν₂ : K) : Ω) / Y.u, hνS⟩
  let cS : Fin X.e → S := fun i => Polynomial.aeval ωS (c i)
  have hcS : ∀ i, (cS i : Ω) = constantsAtRatio Z j c i := fun i => by
    simp only [cS, constantsAtRatio, ωS, Polynomial.aeval_subalgebra_coe]
  let σS : MvPolynomial (Fin X.e) (centerSubring X.C₂) →+* S := eval₂Hom ι fun i => cS i * tS
  have hσ0 : (S.val : S →+* Ω).comp σS = Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂))
      (fun i => restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (constantsAtRatio Z j c i / Y.u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [σS, Desingularization.HenselianFunctions.evalPoint, restrictPoint, ι]
    · intro i
      simp only [RingHom.comp_apply, σS, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_X']
      show ((cS i * tS : S) : Ω) = _
      rw [Subalgebra.coe_mul, hcS]; simp [restrictPoint, tS]; ring
  have hag : ∀ r : centerSubring X.C₂, restrictToCenterSubring X.C₂ h₂ π₂ r = π (ι r) := fun r =>
    isCentredPoint_apply_inclusion_eq X S hC2S π Q.1 hP1 h π₂ hπ₂ hcomp ⟨_, r.2⟩
  have htu : π tS * π uS = restrictToCenterSubring X.C₂ h₂ π₂ X.ν₂ := by
    rw [← map_mul, hag]
    congr 1; apply Subtype.ext
    show ((X.ν₂ : K) : Ω) / Y.u * Y.u = ((X.ν₂ : K) : Ω)
    rw [div_mul_cancel₀ _ (gaussVariable_ne_zero Y)]
  have hσ1 : (π : S →+* Ω).comp σS = Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ h₂ π₂) fun i => restrictToCenterSubring X.C₂ h₂ π₂ X.ν₂ * s i := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, σS, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]
      exact (hag r).symm
    · intro i
      simp only [RingHom.comp_apply, σS, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_X']
      rw [hs, specializedParameter, ← htu, hQu, hQb, ← hωπ]
      have hπu : π uS ≠ 0 := hQu ▸ hQ0
      show π (cS i * tS) = _
      rw [map_mul]
      simp only [cS, Polynomial.aeval_algHom_apply, mul_div_cancel_right₀ _ hπu]
      field_simp
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) ((S.val : S →+* Ω).comp σS) := by
    rw [hσ0]
    refine GaussStableDynamics.isAdmissible_evalPoint_restrictPoint X.C₂ _ fun i => ?_
    have h1 : ‖((X.ν₂ : K) : Ω) / Y.u‖ ≤ 1 := by
      have := normValuation_secondScale_div_gaussVariable_le_one (X := X) Y; rw [MonomialElements.normValuation_eq_nnnorm] at this; exact_mod_cast this
    have hc : ‖constantsAtRatio Z j c i‖ ≤ 1 := norm_constantsAtRatio_le_one hB.triv Z hj c i
    have e : restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (constantsAtRatio Z j c i / Y.u) =
        ((X.ν₂ : K) : Ω) / Y.u * constantsAtRatio Z j c i := by simp [restrictPoint]; ring
    rw [e, norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) hc
  have hF := (X.h₂ true).hf bK ⟨(bK : K), (X.h₂ true).le.1.1 hf⟩ rfl
  obtain ⟨z', hz1, hz2⟩ := isPresentedFunctionWithResidue_comm_algHom C' hOK.2.2 hOK.2.1 S hS _ (fun σ => X.T₂ true σ bK) _ hF σS hadm (fun _ =>
    LocalHenselizationNorms.exists_surjective_groundPolynomial_norm_sub_lt_one _ _ (fun c hc => (X.h₂ true).le.1.1 ((X.h₂ true).gr_le c hc)) _ _
      ((ϑ : _ →+* Ω).comp (IntermediateField.inclusion (le_adjoinTuple_gaussVars Z) : K →+* _))
      (fun z => by rw [show (if true then X.Θ else X.Θi).gr = groundComapSubfield κg K from X.grΘ.1]; exact LocalHenselizationNorms.mem_movedGround_iff_of_le (le_adjoinTuple_gaussVars Z) X.mem_of_mem_ground ϑ z)
      (fun x => (σS x : Ω)) fun r hr => by
        obtain ⟨ρ, h1, h2⟩ := hOK.1
        have hr' : ((r : K) : Ω) ∈ κg := by
          rw [show (if true then X.Θ else X.Θi).gr = groundComapSubfield κg K from X.grΘ.1] at hr; exact hr
        have := h2 (IntermediateField.inclusion (le_adjoinTuple_gaussVars Z) r) hr'
        rw [norm_sub_rev] at this
        simp only [σS, eval₂Hom_C]
        exact this.trans_lt h1) π hπ1
  rw [hL1, ← hσ1, hz2]
  congr 1; apply Subtype.ext
  rw [hz1, hσ0, ← hR1, hz]

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords
