import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.RestrictSecondChart
import Desingularization.LogResolution.StableChartRefinement.BallPointLevels
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
namespace SecondChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem restrictToCenterSubring_letterMove_eq [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (hOK : IsLinkedThickChart κg ϑ C')
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) (hC2S : X.C₂.R ≤ S)
    (π : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hagr : ∀ (f : X.C₂.R) (z : S), (f : Ω) = z → π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) = π z)
    (t : Fin X.e → S) (htv : ∀ i, (t i : Ω) = ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u))
    (ht : ∀ i, ‖(t i : Ω)‖ < 1) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (hts : ∀ i, π (t i) = π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨_, X.ν₂.2⟩) * s i)
    (b : centerSubring X.C₁) (fb : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hfb : (fb : Ω) = ((b : K) : Ω)) :
    ∃ h : ϑ fb ∈ S, restrictToCenterSubring X.C₁ (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a)
      (X.mΘ true s (π₂.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)))) b = π ⟨ϑ fb, h⟩ := by
  have hm := ((X.mΘ_eq (centerSubalgebraAdjoin_firstChart_le_secondChart X) (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a) (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) π₂ hπ₂).1 true s hs)
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let b' : centerSubring X.C₂ := ⟨(b : K), h12 b.2⟩
  have hF := (X.h₂ true).hf b b' rfl
  have hgr : (if true = true then X.Θ else X.Θi).gr = groundComapSubfield κg K := by rw [if_pos rfl]; exact X.grΘ.1
  rw [hgr] at hF
  have hKle : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  have hS1 := LocalHenselizationNorms.norm_le_one_of_mem_localHenselization hOK.2.2 hS
  obtain ⟨z, hz, hcomm⟩ := LocalHenselizationNorms.exists_presentedFunction_comp_eq_apply C' hOK.2.2 hOK.2.1 S hS hF (evalSecondChart X S hC2S t) (isAdmissible_evalSecondChart X S hC2S t ht).2
    fun _ => LocalHenselizationNorms.exists_surjective_groundPolynomial_norm_sub_lt_one _ (centerSubring X.C₂) (fun c hc => mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType _ hc) X.e _ _ (LocalHenselizationNorms.mem_movedGround_iff_of_le hKle X.mem_of_mem_ground ϑ)
      (fun q => (evalSecondChart X S hC2S t q : Ω)) fun r hr => by
        obtain ⟨ρ, h1, h2⟩ := hOK.1
        rw [coe_evalSecondChart, MvPolynomial.eval₂_C, norm_sub_rev]
        exact (h2 (IntermediateField.inclusion hKle r) hr).trans_lt h1
  replace hcomm := hcomm π (LocalHenselizationNorms.norm_le_one_and_lt_one_of_norm_sub_lt_one hS1 _ (norm_sub_lt_one_of_isInUnitBall hπ))
  have hid := val_comp_evalSecondChart_eq_evalPoint X S hC2S t
  have hpi := algHom_comp_evalSecondChart_eq_evalPoint X S hC2S t π (restrictToCenterSubring X.C₂ (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) π₂) (fun b₂ => hagr ⟨_, b₂.2⟩ _ rfl)
    (fun i => restrictToCenterSubring X.C₂ (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) π₂ X.ν₂ * s i) (fun i => hts i)
  have hϑ : ϑ fb = X.T₂ true ((S.val : S →+* Ω).comp (evalSecondChart X S hC2S t)) b := by
    rw [hTh.1 ((S.val : S →+* Ω).comp (secondChartInclusion X S hC2S)) (fun _ => rfl) b fb hfb, hid]
    have e : (fun i => ((S.val : S →+* Ω).comp (secondChartInclusion X S hC2S)) X.ν₂ * (constantsAtRatio Z j c i / Y.u)) =
        fun i => (t i : Ω) := funext fun i => by rw [htv i]; rfl
    rw [e]
  refine ⟨by rw [hϑ, ← hz]; exact z.2, ?_⟩
  rw [hm, ← hpi, hcomm]
  exact congrArg π (Subtype.ext (hz.trans hϑ.symm))

theorem thetaBallPointsExtend_of_eventuallySpecializationProperties (hT : EventuallySpecializationProperties (X := X) (Y := Y)) : ThetaBallPointsExtend (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨H1, e1⟩ := hT Z j hj D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hBig, hCo, hAC, hkAC, -, -, hGa, -, -⟩ := hc
  haveI := hCo; haveI := hAC; haveI := hkAC
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c h0 => by
    have := hBig.triv c h0
    show ‖algebraMap k Ω c‖₊ = 1
    exact NNReal.eq (by simpa using this)
  have hcn : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by
    by_cases h0 : c = 0
    · rw [h0, map_zero, norm_zero]; exact zero_le_one
    · exact (hBig.triv _ h0).le
  have hG : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_of_append Z hGa
  refine ⟨H1, fun c ϑ C' S hGd hn Q π hQ hE hN => ?_⟩
  obtain ⟨hν, hϑ2, hϑx⟩ := e1 c ϑ C' S hGd hn
  obtain ⟨hIsTh, ⟨-, hOK⟩, -, hC2, hvl, -, hvm, hS⟩ := hGd
  obtain ⟨hπ, hP1, hPa, hP2⟩ := hQ
  obtain ⟨π₂, hπ₂, hres, hagr⟩ := hE
  have toS : ∀ {z : Ω}, z ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R → z ∈ S := fun {z} hz => by rw [← hS] at hz; exact hz
  have hC2S : X.C₂.R ≤ S := fun f hf => toS (hC2 f hf)
  have hKle : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  have hKf : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun f hf => hKle (MonomialElements.mem_of_mem_centerRing X.C₂ hf)
  have h6 : Q.1 ∈ X.Lev 6 := by rw [← hres]; exact X.lev_top (centerSubalgebraAdjoin_firstChart_le_secondChart X) π₂ hπ₂
  have hL1 : Q.1 ∈ X.Lev 1 := X.lev_anti 1 (X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 h6))))
  have huS : Y.u ∈ S := toS (hvl 0)
  have hQSndZeroEq : Q.2 0 = π ⟨Y.u, huS⟩ := hP2 0 ⟨Y.u, huS⟩ rfl
  have hu : ‖Q.2 0‖ = ‖Y.u‖ := hN 0
  have hπu : π ⟨Y.u, huS⟩ ≠ 0 := by
    rw [← hQSndZeroEq]; intro h; rw [h, norm_zero] at hu; exact gaussVariable_ne_zero Y (norm_eq_zero.mp hu.symm)
  have hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c h0 => hBig.triv c h0
  have hbN : ‖Q.2 j.succ‖ = ‖Z.b j‖ := hN j.succ
  have hω1 : ‖Q.2 j.succ / Q.2 0‖ = 1 := by
    rw [norm_div, hbN, hu, norm_gaussVars_eq Z hj, div_self]
    intro h; exact gaussVariable_ne_zero Y (norm_eq_zero.mp h)
  have hs : ∀ i, ‖specializedParameter Z j c Q i‖₊ ≤ X.ρ := fun i =>
    nnnorm_div_le_radius Y _ _ (Desingularization.LogResolution.AdditiveActions.GaussTupleNorms.norm_aeval_le_one hω1.le hk (c i)) hu
  have hνS : ((X.ν₂ : K) : Ω) / Y.u ∈ S := toS hν
  have hcS : ∀ i, constantsAtRatio Z j c i ∈ S := fun i => constantsAtRatio_mem_localHenselization Z hj C' S hS hvm c i
  have htm : ∀ i, ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u) ∈ S := fun i => by
    have e : ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u) = ((X.ν₂ : K) : Ω) / Y.u * constantsAtRatio Z j c i := by
      ring
    rw [e]; exact S.mul_mem hνS (hcS i)
  let t : Fin X.e → S := fun i => ⟨_, htm i⟩
  have ht : ∀ i, ‖(t i : Ω)‖ < 1 := fun i => norm_secondScale_mul_div_gaussVariable_lt_one Y _ (norm_constantsAtRatio_le_one hk Z hj c i)
  have hν2S : ((X.ν₂ : K) : Ω) ∈ S := hC2S X.ν₂.2
  have hωS : Z.b j / Y.u ∈ S := gaussVars_div_mem_localHenselization Z hj C' S hS hvm
  have hbS : Z.b j ∈ S := toS (hvl j.succ)
  have hQb : Q.2 j.succ = π ⟨Z.b j, hbS⟩ := hP2 j.succ ⟨Z.b j, hbS⟩ rfl
  have hπω : π ⟨Z.b j / Y.u, hωS⟩ = Q.2 j.succ / Q.2 0 := by
    have e : (⟨Z.b j / Y.u, hωS⟩ : S) * ⟨Y.u, huS⟩ = ⟨Z.b j, hbS⟩ :=
      Subtype.ext (by show Z.b j / Y.u * Y.u = Z.b j; field_simp [gaussVariable_ne_zero Y])
    have e2 := congrArg π e
    rw [map_mul] at e2
    rw [hQb, hQSndZeroEq, eq_div_iff hπu]
    exact e2
  have hπc : ∀ i, π ⟨constantsAtRatio Z j c i, hcS i⟩ = Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) := fun i => by
    rw [← hπω]; exact Desingularization.LogResolution.AdditiveActions.GaussTupleNorms.map_aeval_mk S π hωS (c i)
  have hts : ∀ i, π (t i) = π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨_, X.ν₂.2⟩) * specializedParameter Z j c Q i := by
    intro i
    rw [hagr ⟨_, X.ν₂.2⟩ ⟨_, hν2S⟩ rfl]
    have e : t i * ⟨Y.u, huS⟩ = ⟨_, hν2S⟩ * ⟨constantsAtRatio Z j c i, hcS i⟩ := Subtype.ext (by
      show ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u) * Y.u = ((X.ν₂ : K) : Ω) * constantsAtRatio Z j c i
      field_simp [gaussVariable_ne_zero Y])
    have e2 := congrArg π e
    rw [map_mul, map_mul, hπc] at e2
    show π (t i) = π ⟨_, hν2S⟩ * (Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) / Q.2 0)
    rw [hQSndZeroEq, mul_div_assoc', eq_div_iff hπu]
    rw [hQSndZeroEq] at e2
    exact e2
  have hm : ∀ (f : Ω) (h : f ∈ X.C₂.R), ϑ ⟨f, hKf f h⟩ ∈ S := fun f h => toS (hϑ2 ⟨f, hKf f h⟩ h).1
  let P : X.C₂.R →ₐ[k] Ω := π.comp (restrictSecondChart Z ϑ S hKf hm)
  have hP : ∀ f : X.C₂.R, ‖P f - f‖ < 1 := fun f => by
    have h1 := norm_sub_lt_one_of_isInUnitBall hπ (restrictSecondChart Z ϑ S hKf hm f)
    have h2 := (hϑ2 ⟨f, hKf f f.2⟩ f.2).2
    have e : P f - f = (π (restrictSecondChart Z ϑ S hKf hm f) - (restrictSecondChart Z ϑ S hKf hm f : Ω)) + (ϑ ⟨f, hKf f f.2⟩ - f) := by
      show π (restrictSecondChart Z ϑ S hKf hm f) - (f : Ω) = _
      rw [coe_restrictSecondChart]; ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  have haR : ∀ i, a i ∈ centerSubalgebraSupAdjoin X.C₁ a := fun i =>
    MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  obtain ⟨π₂', h1', ha', hc'⟩ := exists_algHom_centerSubalgebraAdjoin_extend X.C₂ hG P hP (fun i => Q.1 ⟨a i, haR i⟩) (fun i => hPa i _ rfl)
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  refine ⟨centerSubalgebraAdjoin_firstChart_le_secondChart X, π₂', ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hG f) (hc' f), fun hf => ?_⟩,
    fun i f hf => ?_⟩, ?_⟩
  · have e : π₂' f = (π₂' f - f) + f := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hc' f) hf)
  · have e : f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ := Subtype.ext hf
    rw [e, h1']
    obtain ⟨hxn, ex, hex, hex1⟩ := hϑx i ⟨X.C₂.x i, hKf _ (X.C₂.x_mem i).1⟩ rfl
    show ‖π (restrictSecondChart Z ϑ S hKf hm ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩)‖ = ‖X.C₂.x i‖
    rw [norm_apply_eq_of_isInUnitBall C' S hS π hπ _ ex hex hex1, coe_restrictSecondChart]
    exact hxn
  · refine (centerSubalgebraAdjoin_algHom_ext X.C₁ (X.mΘ true (specializedParameter Z j c Q) Q.1) (π₂'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)))
      (fun f hf => ?_) (fun i f hf => ?_) (fun f hf1 h0 => ?_)).symm
    · have hfK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
      let b : centerSubring X.C₁ := ⟨⟨f, hfK⟩, hf⟩
      obtain ⟨hmem, heq⟩ := restrictToCenterSubring_letterMove_eq hw Z j c ϑ hIsTh C' hOK S hS hC2S π hπ π₂ hπ₂ hagr t (fun i => rfl) ht
        (specializedParameter Z j c Q) hs hts b ⟨f, hKf f (h12 hf)⟩ rfl
      rw [hres] at heq
      have e1 : restrictToCenterSubring X.C₁ (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a) (X.mΘ true (specializedParameter Z j c Q) Q.1) b = X.mΘ true (specializedParameter Z j c Q) Q.1 f :=
        congrArg (X.mΘ true (specializedParameter Z j c Q) Q.1) (Subtype.ext rfl)
      rw [← e1, heq, AlgHom.comp_apply]
      have e2 : Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨f, h12 hf⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion])
      rw [e2, h1']
      rfl
    · rw [AlgHom.comp_apply, ha' i _ (by rw [Subalgebra.coe_inclusion]; exact hf),
        (X.moves_apply_eq_of_mem_pointLevel_one Q.1 hL1 i f hf).1 true (specializedParameter Z j c Q) hs]
      exact congrArg Q.1 (Subtype.ext hf)
    · have h3 := hc' (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f)
      rw [AlgHom.comp_apply] at h0
      rw [h0, zero_sub, norm_neg] at h3
      have h4 : ‖((Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f : centerSubalgebraSupAdjoin X.C₂ a) : Ω)‖ = 1 := by
        rw [Subalgebra.coe_inclusion]; exact hf1
      rw [h4] at h3
      exact lt_irrefl _ h3

end SecondChartExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem ballPointsInLevel_of_eventuallySpecializationProperties (hT : SecondChartExtension.EventuallySpecializationProperties (X := X) (Y := Y)) : BallPointsInLevel (X := X) (Y := Y) :=
  ballPointsInLevel_of_thetaBallPointsExtend (SecondChartExtension.thetaBallPointsExtend_of_eventuallySpecializationProperties hT)
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
