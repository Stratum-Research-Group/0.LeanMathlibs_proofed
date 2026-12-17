import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializationOnChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsInLevelSix
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
namespace BallPointExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem letterMove_restrictToChartRing_eq_specialization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialization Z j c ϑ) {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (hC2S : X.C₂.R ≤ S)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (π₂ : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (hagr : ∀ (f : X.C₂.R) (z : S), (f : Ω) = z → π₂ (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) f) = π z)
    (t : Fin X.e → S) (htv : ∀ i, (t i : Ω) = ((X.ν₂ : K) : Ω) * (evalConstantsAtRatio Z j c i / Y.u))
    (ht : ∀ i, ‖(t i : Ω)‖ < 1) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (hts : ∀ i, π (t i) = π₂ (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨_, X.ν₂.2⟩) * s i)
    (b : chartSubring X.C₁) (fb : adjoinParams (adjoinParams K ![Y.u]) Z.b) (hfb : (fb : Ω) = ((b : K) : Ω)) :
    ∃ h : ϑ fb ∈ S, restrictToChartRing X.C₁ (MonomialElements.chart_ring_le_productChartRing X.C₁ a)
      (X.mΘ true s (π₂.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))) b = π ⟨ϑ fb, h⟩ := by
  have hm := ((X.mΘ_eq (productChartRing_firstChart_le_secondChart X) (MonomialElements.chart_ring_le_productChartRing X.C₁ a) (MonomialElements.chart_ring_le_productChartRing X.C₂ a) π₂ hπ₂).1 true s hs)
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let b' : chartSubring X.C₂ := ⟨(b : K), h12 b.2⟩
  have hF := (X.h₂ true).hf b b' rfl
  obtain ⟨hmem, hcomm⟩ := henselianFunction_apply_comp_eq hw _ _ _ hF C' S hS (evalPointInSubalgebra X S hC2S t) (isAdmissiblePoint_evalPointInSubalgebra X S hC2S t ht) π
    (norm_sub_lt_one_of_isInUnitBall hπ)
  have hid := val_comp_evalPointInSubalgebra X S hC2S t
  have hpi := algHom_comp_evalPointInSubalgebra X S hC2S t π (restrictToChartRing X.C₂ (MonomialElements.chart_ring_le_productChartRing X.C₂ a) π₂) (fun b₂ => hagr ⟨_, b₂.2⟩ _ rfl)
    (fun i => restrictToChartRing X.C₂ (MonomialElements.chart_ring_le_productChartRing X.C₂ a) π₂ X.ν₂ * s i) (fun i => hts i)
  have hϑ : ϑ fb = X.T₂ true ((S.val : S →+* Ω).comp (evalPointInSubalgebra X S hC2S t)) b := by
    rw [hTh.2.2.1 ((S.val : S →+* Ω).comp (chartRingToSubalgebra X S hC2S)) (fun _ => rfl) b fb hfb, hid]
    have e : (fun i => ((S.val : S →+* Ω).comp (chartRingToSubalgebra X S hC2S)) X.ν₂ * (evalConstantsAtRatio Z j c i / Y.u)) =
        fun i => (t i : Ω) := funext fun i => by rw [htv i]; rfl
    rw [e]
  refine ⟨hϑ ▸ hmem, ?_⟩
  rw [hm, ← hpi, hcomm]
  congr 1
  exact Subtype.ext hϑ.symm

theorem ballPointsActionExtends_of_specializationOutsideFinite (hT : AlmostAllSpecializationsChartCompatible (X := X) (Y := Y)) : BallPointsActionExtends (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨H1, e1⟩ := hT Z j hj D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hBig, hCo, hAC, hkAC, -, -, hGa, -, -⟩ := hc
  haveI := hCo; haveI := hAC; haveI := hkAC
  have hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hBig.ground
  have hG : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_of_isGaussTuple_append Z hGa
  refine ⟨H1, fun c ϑ C' S hGd hn Q π hQ hE hN => ?_⟩
  obtain ⟨hν, hϑ2, hϑx⟩ := e1 c ϑ C' S hGd hn
  obtain ⟨hIsTh, -, -, hC2, hvl, -, hvm, hS⟩ := hGd
  obtain ⟨hπ, hP1, hPa, hP2⟩ := hQ
  obtain ⟨π₂, hπ₂, hres, hagr⟩ := hE
  have toS : ∀ {z : Ω}, z ∈ localHenselization (normValuation Ω) C'.R → z ∈ S := fun {z} hz => by rw [← hS] at hz; exact hz
  have hC2S : X.C₂.R ≤ S := fun f hf => toS (hC2 f hf)
  have hKle : K ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  have hKf : ∀ f ∈ X.C₂.R, f ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := fun f hf => hKle (MonomialElements.mem_of_mem_chart_ring X.C₂ hf)
  have h6 : Q.1 ∈ X.Lev 6 := by rw [← hres]; exact X.lev_top (productChartRing_firstChart_le_secondChart X) π₂ hπ₂
  have hL1 : Q.1 ∈ X.Lev 1 := X.lev_anti 1 (X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 h6))))
  have huS : Y.u ∈ S := toS (hvl 0)
  have hQSndZeroEq : Q.2 0 = π ⟨Y.u, huS⟩ := hP2 0 ⟨Y.u, huS⟩ rfl
  have hu : ‖Q.2 0‖ = ‖Y.u‖ := hN 0
  have hπu : π ⟨Y.u, huS⟩ ≠ 0 := by
    rw [← hQSndZeroEq]; intro h; rw [h, norm_zero] at hu; exact distinguishedVar_ne_zero Y (norm_eq_zero.mp hu.symm)
  have haev : ∀ x : Ω, ‖x‖ ≤ 1 → ∀ i, ‖Polynomial.aeval x (c i)‖ ≤ 1 := fun x hx i => by
    rw [Polynomial.aeval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
    rw [Algebra.smul_def, norm_mul, norm_pow]
    exact mul_le_one₀ (hIsTh.1 i n) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)
  have hbN : ‖Q.2 j.succ‖ = ‖Z.b j‖ := hN j.succ
  have hω1 : ‖Q.2 j.succ / Q.2 0‖ = 1 := by
    rw [norm_div, hbN, hu, norm_gaussVar_eq_norm_var Z hj, div_self]
    intro h; exact distinguishedVar_ne_zero Y (norm_eq_zero.mp h)
  have hs : ∀ i, ‖specializedParam Z j c Q i‖₊ ≤ X.ρ := fun i =>
    nnnorm_div_le_radius Y _ _ (haev _ hω1.le i) hu
  have hνS : ((X.ν₂ : K) : Ω) / Y.u ∈ S := toS hν
  have hcS : ∀ i, evalConstantsAtRatio Z j c i ∈ S := fun i => evalConstantsAtRatio_mem_localHenselization Z hj C' S hS hvm c hIsTh.1 i
  have htm : ∀ i, ((X.ν₂ : K) : Ω) * (evalConstantsAtRatio Z j c i / Y.u) ∈ S := fun i => by
    have e : ((X.ν₂ : K) : Ω) * (evalConstantsAtRatio Z j c i / Y.u) = ((X.ν₂ : K) : Ω) / Y.u * evalConstantsAtRatio Z j c i := by
      ring
    rw [e]; exact S.mul_mem hνS (hcS i)
  let t : Fin X.e → S := fun i => ⟨_, htm i⟩
  have ht : ∀ i, ‖(t i : Ω)‖ < 1 := fun i => norm_secondScale_mul_div_distinguishedVar_lt_one Y _ (haev _ (norm_gaussVar_div_var_eq_one Z hj).le i)
  have hν2S : ((X.ν₂ : K) : Ω) ∈ S := hC2S X.ν₂.2
  have hωS : Z.b j / Y.u ∈ S := gaussVar_div_var_mem_localHenselization Z hj C' S hS hvm
  have hbS : Z.b j ∈ S := toS (hvl j.succ)
  have hQb : Q.2 j.succ = π ⟨Z.b j, hbS⟩ := hP2 j.succ ⟨Z.b j, hbS⟩ rfl
  have hπω : π ⟨Z.b j / Y.u, hωS⟩ = Q.2 j.succ / Q.2 0 := by
    have e : (⟨Z.b j / Y.u, hωS⟩ : S) * ⟨Y.u, huS⟩ = ⟨Z.b j, hbS⟩ :=
      Subtype.ext (by show Z.b j / Y.u * Y.u = Z.b j; field_simp [distinguishedVar_ne_zero Y])
    have e2 := congrArg π e
    rw [map_mul] at e2
    rw [hQb, hQSndZeroEq, eq_div_iff hπu]
    exact e2
  have hπc : ∀ i, π ⟨evalConstantsAtRatio Z j c i, hcS i⟩ = Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) := fun i => by
    rw [← hπω]; exact Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.algHom_apply_aeval S π hωS (c i) (hIsTh.1 i)
  have hts : ∀ i, π (t i) = π₂ (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨_, X.ν₂.2⟩) * specializedParam Z j c Q i := by
    intro i
    rw [hagr ⟨_, X.ν₂.2⟩ ⟨_, hν2S⟩ rfl]
    have e : t i * ⟨Y.u, huS⟩ = ⟨_, hν2S⟩ * ⟨evalConstantsAtRatio Z j c i, hcS i⟩ := Subtype.ext (by
      show ((X.ν₂ : K) : Ω) * (evalConstantsAtRatio Z j c i / Y.u) * Y.u = ((X.ν₂ : K) : Ω) * evalConstantsAtRatio Z j c i
      field_simp [distinguishedVar_ne_zero Y])
    have e2 := congrArg π e
    rw [map_mul, map_mul, hπc] at e2
    show π (t i) = π ⟨_, hν2S⟩ * (Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) / Q.2 0)
    rw [hQSndZeroEq, mul_div_assoc', eq_div_iff hπu]
    rw [hQSndZeroEq] at e2
    exact e2
  have hm : ∀ (f : Ω) (h : f ∈ X.C₂.R), ϑ ⟨f, hKf f h⟩ ∈ S := fun f h => toS (hϑ2 ⟨f, hKf f h⟩ h).1
  let P : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := π.comp (specializationOnChartRing Z ϑ S hKf hm)
  have hP : ∀ f : X.C₂.R, ‖P f - f‖ < 1 := fun f => by
    have h1 := norm_sub_lt_one_of_isInUnitBall hπ (specializationOnChartRing Z ϑ S hKf hm f)
    have h2 := (hϑ2 ⟨f, hKf f f.2⟩ f.2).2
    have e : P f - f = (π (specializationOnChartRing Z ϑ S hKf hm f) - (specializationOnChartRing Z ϑ S hKf hm f : Ω)) + (ϑ ⟨f, hKf f f.2⟩ - f) := by
      show π (specializationOnChartRing Z ϑ S hKf hm f) - (f : Ω) = _
      rw [coe_specializationOnChartRing]; ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  have haR : ∀ i, a i ∈ productChartRing X.C₁ a := fun i =>
    MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  obtain ⟨π₂', h1', ha', hc'⟩ := exists_productChartRing_point_extending X.C₂ hG P hP (fun i => Q.1 ⟨a i, haR i⟩) (fun i => hPa i _ rfl)
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  refine ⟨productChartRing_firstChart_le_secondChart X, π₂', ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_productChartRing X.C₂ hG f) (hc' f), fun hf => ?_⟩,
    fun i f hf => ?_⟩, ?_⟩
  · have e : π₂' f = (π₂' f - f) + f := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hc' f) hf)
  · have e : f = Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ := Subtype.ext hf
    rw [e, h1']
    obtain ⟨hxn, γ, hγ, ex, hex, hex1⟩ := hϑx i ⟨X.C₂.x i, hKf _ (X.C₂.x_mem i).1⟩ rfl
    show ‖π (specializationOnChartRing Z ϑ S hKf hm ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩)‖ = ‖X.C₂.x i‖
    rw [norm_apply_eq_of_div_const_mul_monomial_norm_one C' S hS π hπ _ γ hγ ex hex hex1, coe_specializationOnChartRing]
    exact hxn
  · refine (productChartRing_algHom_ext X.C₁ (X.mΘ true (specializedParam Z j c Q) Q.1) (π₂'.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))
      (fun f hf => ?_) (fun i f hf => ?_) (fun f hf1 h0 => ?_)).symm
    · have hfK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_chart_ring X.C₁ hf
      let b : chartSubring X.C₁ := ⟨⟨f, hfK⟩, hf⟩
      obtain ⟨hmem, heq⟩ := letterMove_restrictToChartRing_eq_specialization hw Z j c ϑ hIsTh C' S hS hC2S π hπ π₂ hπ₂ hagr t (fun i => rfl) ht
        (specializedParam Z j c Q) hs hts b ⟨f, hKf f (h12 hf)⟩ rfl
      rw [hres] at heq
      have e1 : restrictToChartRing X.C₁ (MonomialElements.chart_ring_le_productChartRing X.C₁ a) (X.mΘ true (specializedParam Z j c Q) Q.1) b = X.mΘ true (specializedParam Z j c Q) Q.1 f :=
        congrArg (X.mΘ true (specializedParam Z j c Q) Q.1) (Subtype.ext rfl)
      rw [← e1, heq, AlgHom.comp_apply]
      have e2 : Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f = Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨f, h12 hf⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion])
      rw [e2, h1']
      rfl
    · rw [AlgHom.comp_apply, ha' i _ (by rw [Subalgebra.coe_inclusion]; exact hf),
        (X.map_apply_eq_of_eq_param Q.1 hL1 i f hf).1 true (specializedParam Z j c Q) hs]
      exact congrArg Q.1 (Subtype.ext hf)
    · have h3 := hc' (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f)
      rw [AlgHom.comp_apply] at h0
      rw [h0, zero_sub, norm_neg] at h3
      have h4 : ‖((Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f : productChartRing X.C₂ a) : Ω)‖ = 1 := by
        rw [Subalgebra.coe_inclusion]; exact hf1
      rw [h4] at h3
      exact lt_irrefl _ h3

end BallPointExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem ballPoints_mem_model_of_chartCompatible (hT : BallPointExtension.AlmostAllSpecializationsChartCompatible (X := X) (Y := Y)) : BallPointsInLevelSix (X := X) (Y := Y) :=
  ballPointsInLevelSix_of_ballPointsActionExtends (BallPointExtension.ballPointsActionExtends_of_specializationOutsideFinite hT)
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
