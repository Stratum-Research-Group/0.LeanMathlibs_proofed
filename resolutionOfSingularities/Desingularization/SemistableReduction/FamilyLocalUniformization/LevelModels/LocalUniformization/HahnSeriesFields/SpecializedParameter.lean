import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.CenteredPointSecondChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ShiftedDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall
namespace SecondChartPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem point_algebraMap_mul {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) {c : k}
    (hc : ‖algebraMap k Ω c‖ ≤ 1) (f g : S) (h : (g : Ω) = algebraMap k Ω c * f) : π g = algebraMap k Ω c * π f := by
  have hm : c ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := by
    show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω c) ≤ 1
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm]; exact_mod_cast hc
  have e : g = (⟨c, hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) • f :=
    Subtype.ext (by rw [h, Subalgebra.coe_smul, Algebra.smul_def]; rfl)
  rw [e, map_smul, Algebra.smul_def]; rfl

theorem norm_point_eq_of_isInUnitBall {L : IntermediateField k Ω} (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) S C'.x π) (z : S)
    {γ : k} (hγ : γ ≠ 0) (e : Fin C'.r → ℤ)
    (hw : (z : Ω) / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R)
    (hw1 : ‖(z : Ω) / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) : ‖π z‖ = ‖(z : Ω)‖ := by
  have hxS : ∀ l, C'.x l ∈ S := fun l => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_of_mem_localHenselization C' S hS (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization (C'.x_mem l).1)
  let xS : Fin C'.r → S := fun l => ⟨C'.x l, hxS l⟩
  let wS : S := ⟨_, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_of_mem_localHenselization C' S hS hw⟩
  let D : S := ∏ l, xS l ^ (-e l).toNat
  let Nn : S := wS * ∏ l, xS l ^ (e l).toNat
  have hγ' : algebraMap k Ω γ ≠ 0 := (map_ne_zero _).2 hγ
  have hDc : (D : Ω) = ∏ l, C'.x l ^ (((-e l).toNat : ℕ) : ℤ) := by simp only [zpow_natCast]; simp [D, xS]
  have hNc : (Nn : Ω) = ((z : Ω) / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)) * ∏ l, C'.x l ^ (((e l).toNat : ℕ) : ℤ) := by
    simp only [zpow_natCast]; simp [Nn, xS, wS]
  have hP : ∀ e' : Fin C'.r → ℤ, ∏ l, C'.x l ^ e' l ≠ 0 := fun e' =>
    Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.boundaryCoord_ne_zero C' l)
  have key : ∏ l, C'.x l ^ (((e l).toNat : ℕ) : ℤ) = (∏ l, C'.x l ^ e l) * ∏ l, C'.x l ^ (((-e l).toNat : ℕ) : ℤ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← zpow_add₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.boundaryCoord_ne_zero C' l)]; congr 1; omega
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_apply_eq_of_div_monomial_norm_one C' S hS π hπ D (fun l => (((-e l).toNat : ℕ) : ℤ)) ?_ ?_
    · rw [hDc, div_self (hP _), ← hS]; exact S.one_mem
    · rw [hDc, div_self (hP _), norm_one]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_apply_eq_of_div_monomial_norm_one C' S hS π hπ Nn (fun l => (((e l).toNat : ℕ) : ℤ)) ?_ ?_
    · rw [hNc, mul_div_cancel_right₀ _ (hP _)]; exact hw
    · rw [hNc, mul_div_cancel_right₀ _ (hP _)]; exact hw1
  have hzD : ((z * D : S) : Ω) = algebraMap k Ω γ * (Nn : Ω) := by
    rw [Subalgebra.coe_mul, hNc, key, hDc]
    have := hP e
    field_simp
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by rw [hDc]; exact norm_ne_zero_iff.2 (hP _)
  have h2 : ‖π (z * D)‖ = ‖((z * D : S) : Ω)‖ := by
    rcases le_total ‖algebraMap k Ω γ‖ 1 with h | h
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.point_algebraMap_mul π h Nn (z * D) hzD, hzD, norm_mul, norm_mul, hN]
    · have h' : ‖algebraMap k Ω γ⁻¹‖ ≤ 1 := by rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h
      have e2 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.point_algebraMap_mul π h' (z * D) Nn (by rw [hzD, map_inv₀, inv_mul_cancel_left₀ hγ'])
      have e3 : π (z * D) = algebraMap k Ω γ * π Nn := by rw [e2, map_inv₀, mul_inv_cancel_left₀ hγ']
      rw [e3, hzD, norm_mul, norm_mul, hN]
  have h1 : ‖π z‖ * ‖(D : Ω)‖ = ‖(z : Ω)‖ * ‖(D : Ω)‖ := by
    rw [map_mul, norm_mul, hD, Subalgebra.coe_mul, norm_mul] at h2; exact h2
  exact mul_right_cancel₀ hD0 h1

theorem nnnorm_specializedParam_le_radius (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (Q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (h0 : ‖Q.2 0‖ = ‖Y.u‖) (hb : ‖Q.2 j.succ‖ = ‖Z.b j‖) :
    ∀ i, ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c Q i‖₊ ≤ X.ρ := by
  intro i
  have hru : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have h2 : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
  have h1 : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c Q i‖ ≤ 1 / Y.ru := by
    rw [← Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.norm_radiusVar]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_specializedParam_le Z hj c hc1 Q h0 hb i
  have h3 : (1 : ℝ) / Y.ru ≤ X.ρ := by rw [div_le_iff₀ hru]; linarith
  have : (‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c Q i‖₊ : ℝ) ≤ X.ρ := by rw [coe_nnnorm]; exact h1.trans h3
  exact_mod_cast this

theorem isPointOver_theta_specializedParam [CompleteSpace Ω] [IsAlgClosed Ω] (hL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianFunctionValuesMemHenselization k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) {L : IntermediateField k Ω} (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hTh : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.IsSpecialization Z j c ϑ) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R)
    (hC2 : ∀ f ∈ X.C₂.R, f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R) (hνS : ((X.ν₂ : K) : Ω) / Y.u ∈ S)
    (hvl : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R)
    (hvm : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R ∧
      ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1)
    (Q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) S C'.x π)
    (hP1 : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z)
    (hPa : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1)
    (hP2 : ∀ i (z : S), (z : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i → Q.2 i = π z) (hPt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.IsRestrictionOfPoint X Q.1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IsPointOver Z ϑ S π (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c Q) Q) := by
  have hC2S : X.C₂.R ≤ S := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_of_mem_localHenselization C' S hS (hC2 f hf)
  have hπ1 : ∀ f : S, ‖π f - f‖ < 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_sub_lt_one_of_isInUnitBall hπ
  have huS : Y.u ∈ S := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_of_mem_localHenselization C' S hS (hvl 0)
  let uS : S := ⟨Y.u, huS⟩
  have hQu : Q.2 0 = π uS := hP2 0 uS rfl
  have hnu : ‖π uS‖ = ‖Y.u‖ := by
    obtain ⟨γ, hγ, e, he, he1⟩ := hvm 0
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.norm_point_eq_of_isInUnitBall C' S hS π hπ uS hγ e he he1
  have hQ0 : Q.2 0 ≠ 0 := by
    rw [hQu]; intro h0; rw [h0, norm_zero] at hnu; exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.radiusVar_ne_zero Y (norm_eq_zero.1 hnu.symm)
  have hbS : Z.b j ∈ S := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_of_mem_localHenselization C' S hS (hvl j.succ)
  let bS : S := ⟨Z.b j, hbS⟩
  have hQb : Q.2 j.succ = π bS := hP2 j.succ bS (by simp [bS, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars])
  have hnb : ‖π bS‖ = ‖Z.b j‖ := by
    obtain ⟨γ, hγ, e, he, he1⟩ := hvm j.succ
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.norm_point_eq_of_isInUnitBall C' S hS π hπ bS hγ e he he1
  let ωS : S := ⟨Z.b j / Y.u, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.gaussVar_div_var_mem_localHenselization Z hj C' S hS hvm⟩
  have hωπ : π ωS * π uS = π bS := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    show Z.b j / Y.u * Y.u = Z.b j
    rw [div_mul_cancel₀ _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.radiusVar_ne_zero Y)]
  have hsρ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.nnnorm_specializedParam_le_radius Z hj c hTh.1 Q (by rw [hQu, hnu]) (by rw [hQb, hnb])
  set s := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c Q with hs
  obtain ⟨h, π₂, hπ₂, hcomp⟩ := hPt
  have hlev1 : Q.1 ∈ X.Lev 1 := by
    have h6 := X.lev_top h π₂ hπ₂
    rw [hcomp] at h6
    exact X.lev_anti 1 (X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 h6))))
  refine ⟨fun f f₀ z hf hf₀ hz => ?_, fun i f₀ hf₀ => ?_, fun i z hz => hP2 i z hz⟩
  swap
  · show ‖X.mΘ true s Q.1 f₀ - a i‖ < 1
    rw [(X.map_apply_eq_of_eq_param Q.1 hlev1 i f₀ hf₀).1 true s hsρ]; exact hPa i f₀ hf₀
  show X.mΘ true s Q.1 f₀ = π z
  have hfK : (f : Ω) ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hf
  let bK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨f, hfK⟩, hf⟩
  have h₁ : X.C₁.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₁ a
  have h₂ : X.C₂.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a
  have hmeq := (X.mΘ_eq h h₁ h₂ π₂ hπ₂).1 true s hsρ
  rw [hcomp] at hmeq
  have hL1 : X.mΘ true s Q.1 f₀ =
      X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ h₂ π₂) fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ h₂ π₂ X.ν₂ * s i) bK := by
    rw [← hmeq]
    show _ = X.mΘ true s Q.1 ⟨_, _⟩
    exact congrArg _ (Subtype.ext hf₀.symm)
  have hR1 := hTh.2.2.1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) (fun _ => rfl) bK f rfl
  let ι : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂ →+* S :=
    { toFun := fun r => ⟨((r : K) : Ω), hC2S r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let tS : S := ⟨((X.ν₂ : K) : Ω) / Y.u, hνS⟩
  let cS : Fin X.e → S := fun i =>
    ⟨Polynomial.aeval (Z.b j / Y.u) (c i), Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.aeval_mem_of_norm_coeff_le_one S ωS.2 (c i) (hTh.1 i)⟩
  have hcS : ∀ i, (cS i : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i := fun i => rfl
  have hπc : ∀ i, π (cS i) = Polynomial.aeval (π ωS) (c i) := fun i =>
    Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.algHom_apply_aeval S π ωS.2 (c i) (hTh.1 i)
  let σS : MvPolynomial (Fin X.e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) →+* S := eval₂Hom ι fun i => cS i * tS
  have hσ0 : (S.val : S →+* Ω).comp σS = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂))
      (fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [σS, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint, ι]
    · intro i
      simp only [RingHom.comp_apply, σS, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint, eval₂Hom_X']
      show ((cS i * tS : S) : Ω) = _
      rw [Subalgebra.coe_mul, hcS]; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint, tS]; ring
  have hag : ∀ r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ h₂ π₂ r = π (ι r) := fun r =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.centredPoint_secondChart_eq_point X S hC2S π Q.1 hP1 h π₂ hπ₂ hcomp ⟨_, r.2⟩
  have htu : π tS * π uS = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ h₂ π₂ X.ν₂ := by
    rw [← map_mul, hag]
    congr 1; apply Subtype.ext
    show ((X.ν₂ : K) : Ω) / Y.u * Y.u = ((X.ν₂ : K) : Ω)
    rw [div_mul_cancel₀ _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.radiusVar_ne_zero Y)]
  have hσ1 : (π : S →+* Ω).comp σS = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ h₂ π₂) fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ h₂ π₂ X.ν₂ * s i := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, σS, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint, eval₂Hom_C]
      exact (hag r).symm
    · intro i
      simp only [RingHom.comp_apply, σS, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint, eval₂Hom_X']
      rw [hs, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam, ← htu, hQu, hQb, ← hωπ]
      have hπu : π uS ≠ 0 := hQu ▸ hQ0
      show π (cS i * tS) = _
      rw [map_mul, hπc]
      simp only [mul_div_cancel_right₀ _ hπu]
      field_simp
  have hadm : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.extendedMaximalIdeal (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.e) ((S.val : S →+* Ω).comp σS) := by
    rw [hσ0]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isAdmissiblePoint_evalPoint_restrictPoint X.C₂ _ fun i => ?_
    have h1 : ‖((X.ν₂ : K) : Ω) / Y.u‖ ≤ 1 := by
      have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.normValuation_secondScale_div_distinguishedVar_le_one (X := X) Y; rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm] at this; exact_mod_cast this
    have hc : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_evalConstantsAtRatio_le_one Z hj c hTh.1 i
    have e : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u) =
        ((X.ν₂ : K) : Ω) / Y.u * Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i := by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint]; ring
    rw [e, norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) hc
  have hF := (X.h₂ true).hf bK ⟨(bK : K), (X.h₂ true).le.1.1 hf⟩ rfl
  obtain ⟨z', hz1, hz2⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.exists_henselianFunction_comp_point_eq hL C' S hS _ (fun σ => X.T₂ true σ bK) _ hF σS hadm π hπ1
  rw [hL1, ← hσ1, hz2]
  congr 1; apply Subtype.ext
  rw [hz1, hσ0, ← hR1, hz]

end SecondChartPoints
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
