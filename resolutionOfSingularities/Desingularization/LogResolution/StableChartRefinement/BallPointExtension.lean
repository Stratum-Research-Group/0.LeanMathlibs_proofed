import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinNorms
import Desingularization.LogResolution.StableChartRefinement.BallPoints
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
variable {κg κ' : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGaussTuple_of_append (Z : GaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) K.val a 1 := by
  have hle : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  exact MonomialElements.isGaussTuple_of_le hle (MonomialElements.isGaussTuple_of_append_left hGa)

theorem exists_isCentredPoint_secondChart (X : ChartTower p K a FF ℓA) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {L : IntermediateField k Ω}
    (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S)
    (hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization κ' (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1) (hS : (S : Set Ω) = localHenselization κ' (normValuation Ω) C'.R)
    (π : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (v : Fin N → Ω) (hv : ∀ i, ‖v i - a i‖ < 1) :
    ∃ π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂ ∧
      (∀ f : X.C₂.R, π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) = π (Subalgebra.inclusion hC2S f)) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → π₂ f = v i) ∧ ∀ f : centerSubalgebraSupAdjoin X.C₂ a, ‖π₂ f - f‖ < 1 := by
  let σ₀ : X.C₂.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hC2S)
  have hσ : ∀ f : X.C₂.R, ‖σ₀ f - f‖ < 1 := fun f => norm_sub_lt_one_of_isInUnitBall hπ _
  obtain ⟨π₂, hπ₂1, hπ₂a, hπ₂c⟩ := exists_algHom_centerSubalgebraAdjoin_extend X.C₂ hG σ₀ hσ v hv
  refine ⟨π₂, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, hπ₂1, hπ₂a, hπ₂c⟩
  · exact norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hG f) (hπ₂c f)
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπ₂c f) hf)
  · have e : f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ :=
      Subtype.ext hf
    rw [e, hπ₂1]
    obtain ⟨ex, hex, hex1⟩ := hx2 i
    exact norm_apply_eq_of_isInUnitBall C' S hS π hπ (Subalgebra.inclusion hC2S ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩) ex hex hex1

theorem secondChart_point_comp_inclusion_eq (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (π : S →ₐ[k] Ω)
    (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP1 : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P₁ f = π z)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω)
    (h1 : ∀ f : X.C₂.R, π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) = π (Subalgebra.inclusion hC2S f))
    (ha : ∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → ∀ g : centerSubalgebraSupAdjoin X.C₁ a, (g : Ω) = a i → π₂ f = P₁ g)
    (hc : ∀ f : centerSubalgebraSupAdjoin X.C₂ a, ‖π₂ f - f‖ < 1) : π₂.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) = P₁ := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  refine (centerSubalgebraAdjoin_algHom_ext X.C₁ P₁ (π₂.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) (fun f hf => ?_) (fun i f hf => ?_)
    (fun f hf1 h0 => ?_)).symm
  · rw [AlgHom.comp_apply]
    have e : Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨f, h12 hf⟩ :=
      Subtype.ext rfl
    rw [e, h1]
    exact hP1 f (Subalgebra.inclusion hC2S ⟨f, h12 hf⟩) rfl
  · rw [AlgHom.comp_apply]
    exact (ha i _ (by rw [Subalgebra.coe_inclusion]; exact hf) f hf).symm
  · have h3 := hc (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f)
    rw [AlgHom.comp_apply] at h0
    rw [h0, zero_sub, norm_neg] at h3
    have h4 : ‖((Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f : centerSubalgebraSupAdjoin X.C₂ a) : Ω)‖ = 1 := by
      rw [Subalgebra.coe_inclusion]
      exact hf1
    rw [h4] at h3
    exact lt_irrefl _ h3

theorem extendsToSecondChart_and_norm_eq_of_isInUnitBall (Z : GaussExtension Y) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L)
    (S : Subalgebra k Ω) (hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization κ' (normValuation Ω) C'.R) (hvl : ∀ i, allGaussVars Z i ∈ localHenselization κ' (normValuation Ω) C'.R)
    (hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization κ' (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1)
    (hvm : ∀ i, ∃ e : Fin C'.r → ℤ, allGaussVars Z i / ∏ l, C'.x l ^ e l ∈ localHenselization κ' (normValuation Ω) C'.R ∧
      ‖allGaussVars Z i / ∏ l, C'.x l ^ e l‖ = 1) (hS : (S : Set Ω) = localHenselization κ' (normValuation Ω) C'.R) (Q : Point Z)
    (π : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (hP1 : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1)
    (hP2 : ∀ i (z : S), (z : Ω) = allGaussVars Z i → Q.2 i = π z) : ExtendsToSecondChart X S π Q.1 ∧ ∀ i, ‖Q.2 i‖ = ‖allGaussVars Z i‖ := by
  have hC2S : X.C₂.R ≤ S := fun f hf => by
    have := hC2 f hf
    rw [← hS] at this
    exact this
  refine ⟨?_, fun i => ?_⟩
  swap
  · have hvS : allGaussVars Z i ∈ S := by
      have := hvl i
      rw [← hS] at this
      exact this
    obtain ⟨e, he, he1⟩ := hvm i
    rw [hP2 i ⟨allGaussVars Z i, hvS⟩ rfl]
    exact norm_apply_eq_of_isInUnitBall C' S hS π hπ _ e he he1
  have haR : ∀ i, a i ∈ centerSubalgebraSupAdjoin X.C₁ a := fun i =>
    MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  obtain ⟨π₂, hπ₂, h1, ha, hc⟩ := exists_isCentredPoint_secondChart X hG C' S hC2S hx2 hS π hπ (fun i => Q.1 ⟨a i, haR i⟩)
    (fun i => hPa i _ rfl)
  refine ⟨π₂, hπ₂, secondChart_point_comp_inclusion_eq X S hC2S π Q.1 hP1 π₂ h1 (fun i f hf g hg => ?_) hc, fun f z hz => ?_⟩
  · rw [ha i f hf]
    exact congrArg Q.1 (Subtype.ext hg.symm)
  · rw [h1]
    exact congrArg π (Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hz))

theorem ballPointsExtend : BallPointsExtend (X := X) (Y := Y) := by
  intro Z j _ D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -⟩ := hc
  refine ⟨∅, fun c ϑ C' S hGd _ Q π hQ => ?_⟩
  obtain ⟨-, -, -, hC2, hvl, hx2, hvm, hS⟩ := hGd
  obtain ⟨hπ, hP1, hPa, hP2⟩ := hQ
  exact extendsToSecondChart_and_norm_eq_of_isInUnitBall Z (isGaussTuple_of_append Z hGa) C' S hC2 hvl hx2 hvm hS Q π hπ hP1 hPa hP2

end SecondChartExtension
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
