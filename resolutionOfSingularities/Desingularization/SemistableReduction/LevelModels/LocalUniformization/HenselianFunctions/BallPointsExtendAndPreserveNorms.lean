import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsExtensionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.AdmissibleBaseOfPoint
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

theorem isGaussTuple_of_isGaussTuple_append (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) K.val a 1 := by
  have hle : K ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  exact MonomialElements.isGaussTuple_of_le hle (MonomialElements.isGaussTuple_of_append hGa)

theorem norm_apply_eq_of_div_const_mul_monomial_norm_one {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (z : S)
    (γ : k) (hγ : γ ≠ 0) (e : Fin C'.r → ℤ)
    (hw : (z : Ω) / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R)
    (hw1 : ‖(z : Ω) / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) : ‖π z‖ = ‖(z : Ω)‖ := by
  have hγΩ : algebraMap k Ω γ ≠ 0 := by simpa using hγ
  have hxS : ∀ l, C'.x l ∈ S := fun l => by
    have : C'.x l ∈ localHenselization (normValuation Ω) C'.R := HenselizationSubalgebra.mem_localHenselization (C'.x_mem l).1
    rw [← hS] at this; exact this
  have hwS : (z : Ω) / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ S := by
    have := hw; rw [← hS] at this; exact this
  let xS : Fin C'.r → S := fun l => ⟨C'.x l, hxS l⟩
  have hx : ∀ l, ‖π (xS l)‖ = ‖C'.x l‖ := fun l => norm_eq_of_norm_sub_lt_norm (norm_lt_of_nnnorm_lt (hπ.2 l (xS l) rfl))
  let wS : S := ⟨_, hwS⟩
  have hwn : ‖π wS‖ = 1 := by
    rw [← hw1]; exact norm_eq_of_norm_sub_lt_norm (by rw [hw1]; exact norm_sub_lt_one_of_isInUnitBall hπ wS)
  let D : S := ∏ l, xS l ^ (-e l).toNat
  let Nn : S := wS * ∏ l, xS l ^ (e l).toNat
  have hDc : (D : Ω) = ∏ l, C'.x l ^ (-e l).toNat := by simp [D, xS]
  have hNc : (Nn : Ω) = ((z : Ω) / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)) * ∏ l, C'.x l ^ (e l).toNat := by
    simp [Nn, xS, wS]
  have hM : ∏ l, C'.x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (MonomialElements.boundaryCoord_ne_zero C' l)
  have hq : algebraMap k Ω γ * ∏ l, C'.x l ^ e l ≠ 0 := mul_ne_zero hγΩ hM
  have key : ∏ l, C'.x l ^ (e l).toNat = (∏ l, C'.x l ^ e l) * ∏ l, C'.x l ^ (-e l).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (MonomialElements.boundaryCoord_ne_zero C' l)]; congr 1; omega
  have hzD : ((z * D : S) : Ω) = algebraMap k Ω γ * (Nn : Ω) := by
    rw [Subalgebra.coe_mul, hDc, hNc, key]
    conv_lhs => rw [← div_mul_cancel₀ (z : Ω) hq]
    ring
  have hπzD : π (z * D) = algebraMap k Ω γ * π Nn := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems.map_algebraMap_mul_of_eq π γ hγ Nn (z * D) hzD
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    rw [hDc]; simp only [D, map_prod, map_pow, norm_prod, norm_pow, hx]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    rw [hNc]; simp only [Nn, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hx, hwn, hw1]
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by
    rw [hDc, norm_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by
      rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (MonomialElements.boundaryCoord_ne_zero C' l))
  have h1 : ‖π z‖ * ‖(D : Ω)‖ = ‖(z : Ω)‖ * ‖(D : Ω)‖ := by
    calc ‖π z‖ * ‖(D : Ω)‖ = ‖π z‖ * ‖π D‖ := by rw [hD]
      _ = ‖π (z * D)‖ := by rw [map_mul, norm_mul]
      _ = ‖algebraMap k Ω γ‖ * ‖(Nn : Ω)‖ := by rw [hπzD, norm_mul, hN]
      _ = ‖((z * D : S) : Ω)‖ := by rw [hzD, norm_mul]
      _ = ‖(z : Ω)‖ * ‖(D : Ω)‖ := by rw [Subalgebra.coe_mul, norm_mul]
  exact mul_right_cancel₀ hD0 h1

theorem exists_secondChart_point_extending (X : ChartTower p K a FF ℓA) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {L : IntermediateField k Ω}
    (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S)
    (hx2 : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (v : Fin N → Ω) (hv : ∀ i, ‖v i - a i‖ < 1) :
    ∃ π₂ : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂ ∧
      (∀ f : X.C₂.R, π₂ (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) f) = π (Subalgebra.inclusion hC2S f)) ∧
      (∀ i (f : productChartRing X.C₂ a), (f : Ω) = a i → π₂ f = v i) ∧ ∀ f : productChartRing X.C₂ a, ‖π₂ f - f‖ < 1 := by
  let σ₀ : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := π.comp (Subalgebra.inclusion hC2S)
  have hσ : ∀ f : X.C₂.R, ‖σ₀ f - f‖ < 1 := fun f => norm_sub_lt_one_of_isInUnitBall hπ _
  obtain ⟨π₂, hπ₂1, hπ₂a, hπ₂c⟩ := exists_productChartRing_point_extending X.C₂ hG σ₀ hσ v hv
  refine ⟨π₂, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, hπ₂1, hπ₂a, hπ₂c⟩
  · exact norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_productChartRing X.C₂ hG f) (hπ₂c f)
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπ₂c f) hf)
  · have e : f = Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ := Subtype.ext hf
    rw [e, hπ₂1]
    obtain ⟨γ, hγ, ex, hex, hex1⟩ := hx2 i
    exact norm_apply_eq_of_div_const_mul_monomial_norm_one C' S hS π hπ (Subalgebra.inclusion hC2S ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩) γ hγ ex hex hex1

theorem secondChart_point_comp_inclusion_eq (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (P₁ : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hP1 : ∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P₁ f = π z)
    (π₂ : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (h1 : ∀ f : X.C₂.R, π₂ (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) f) = π (Subalgebra.inclusion hC2S f))
    (ha : ∀ i (f : productChartRing X.C₂ a), (f : Ω) = a i → ∀ g : productChartRing X.C₁ a, (g : Ω) = a i → π₂ f = P₁ g)
    (hc : ∀ f : productChartRing X.C₂ a, ‖π₂ f - f‖ < 1) : π₂.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) = P₁ := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  refine (productChartRing_algHom_ext X.C₁ P₁ (π₂.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) (fun f hf => ?_) (fun i f hf => ?_)
    (fun f hf1 h0 => ?_)).symm
  · rw [AlgHom.comp_apply]
    have e : Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f = Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨f, h12 hf⟩ :=
      Subtype.ext rfl
    rw [e, h1]
    exact hP1 f (Subalgebra.inclusion hC2S ⟨f, h12 hf⟩) rfl
  · rw [AlgHom.comp_apply]
    exact (ha i _ (by rw [Subalgebra.coe_inclusion]; exact hf) f hf).symm
  · have h3 := hc (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f)
    rw [AlgHom.comp_apply] at h0
    rw [h0, zero_sub, norm_neg] at h3
    have h4 : ‖((Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f : productChartRing X.C₂ a) : Ω)‖ = 1 := by
      rw [Subalgebra.coe_inclusion]; exact hf1
    rw [h4] at h3
    exact lt_irrefl _ h3

theorem extendsToPointAgreeing_and_norm_eq_of_isInUnitBall (Z : LaterGaussExtension Y) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R) (hvl : ∀ i, allVars Z i ∈ localHenselization (normValuation Ω) C'.R)
    (hx2 : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1)
    (hvm : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (Q : ChartPoint Z)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (hP1 : ∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z)
    (hPa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1)
    (hP2 : ∀ i (z : S), (z : Ω) = allVars Z i → Q.2 i = π z) : ExtendsToPointAgreeing X S π Q.1 ∧ ∀ i, ‖Q.2 i‖ = ‖allVars Z i‖ := by
  have hC2S : X.C₂.R ≤ S := fun f hf => by
    have := hC2 f hf; rw [← hS] at this; exact this
  refine ⟨?_, fun i => ?_⟩
  swap
  · have hvS : allVars Z i ∈ S := by
      have := hvl i; rw [← hS] at this; exact this
    obtain ⟨γ, hγ, e, he, he1⟩ := hvm i
    rw [hP2 i ⟨allVars Z i, hvS⟩ rfl]
    exact norm_apply_eq_of_div_const_mul_monomial_norm_one C' S hS π hπ _ γ hγ e he he1
  have haR : ∀ i, a i ∈ productChartRing X.C₁ a := fun i =>
    MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  obtain ⟨π₂, hπ₂, h1, ha, hc⟩ := exists_secondChart_point_extending X hG C' S hC2S hx2 hS π hπ (fun i => Q.1 ⟨a i, haR i⟩)
    (fun i => hPa i _ rfl)
  refine ⟨π₂, hπ₂, secondChart_point_comp_inclusion_eq X S hC2S π Q.1 hP1 π₂ h1 (fun i f hf g hg => ?_) hc, fun f z hz => ?_⟩
  · rw [ha i f hf]
    exact congrArg Q.1 (Subtype.ext hg.symm)
  · rw [h1]
    exact congrArg π (Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hz))

theorem ballPoints_extend_and_preserve_norms : BallPointsExtendAndPreserveNorms (X := X) (Y := Y) := by
  intro Z j _ D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -⟩ := hc
  refine ⟨∅, fun c ϑ C' S hGd _ Q π hQ => ?_⟩
  obtain ⟨-, -, -, hC2, hvl, hx2, hvm, hS⟩ := hGd
  obtain ⟨hπ, hP1, hPa, hP2⟩ := hQ
  exact extendsToPointAgreeing_and_norm_eq_of_isInUnitBall Z (isGaussTuple_of_isGaussTuple_append Z hGa) C' S hC2 hvl hx2 hvm hS Q π hπ hP1 hPa hP2

end BallPointExtension
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
