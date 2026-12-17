import Desingularization.LogResolution.StableChartRefinement.ApproximationOnFiber
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GroundSubfield
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}

omit [IsUltrametricDist Ω] in
theorem exists_surjective_near_of_isGround {A : Type u} [CommRing A] {g : Subring A} (π : A →+* Ω) (κ : Subfield Ω) (h1 : ∀ c ∈ g, π c ∈ κ)
    (h2 : ∀ z ∈ κ, ∃ c ∈ g, π c = z) :
    IsGround g → ∃ ι : g →+* κ, Function.Surjective ι ∧ ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : g, ‖π c - (ι c : Ω)‖ ≤ ρ := fun _ =>
  ⟨(π.comp g.subtype).codRestrict κ fun c => h1 c c.2, fun z => by
    obtain ⟨c, hc, e⟩ := h2 z z.2; exact ⟨⟨c, hc⟩, Subtype.ext e⟩, 0, one_pos, fun c => by
    show ‖π c - π c‖ ≤ 0; simp⟩

variable {K : IntermediateField k Ω}

theorem exists_surjective_near_evalPoint {R : Subring K} (hR : (groundComapSubfield κg K).toSubring ≤ R) {e : ℕ} (P : R →+* Ω) (σ : Fin e → Ω) (κ' : Subfield Ω)
    (h1 : ∀ c : R, ((c : K) : Ω) ∈ κg → P c ∈ κ') (h2 : ∀ z ∈ κ', ∃ c : R, ((c : K) : Ω) ∈ κg ∧ P c = z) :
    IsGround (groundPolynomial (groundComapSubfield κg K) R e) → ∃ ι : groundPolynomial (groundComapSubfield κg K) R e →+* κ', Function.Surjective ι ∧
      ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : groundPolynomial (groundComapSubfield κg K) R e, ‖Desingularization.HenselianFunctions.evalPoint P σ c - (ι c : Ω)‖ ≤ ρ :=
  exists_surjective_near_of_isGround (Desingularization.HenselianFunctions.evalPoint P σ) κ' (by rintro _ ⟨r, hr, rfl⟩; simpa [Desingularization.HenselianFunctions.evalPoint] using h1 r hr) fun z hz => by
    obtain ⟨c, hc, e⟩ := h2 z hz; exact ⟨C c, ⟨c, hc, rfl⟩, by simpa [Desingularization.HenselianFunctions.evalPoint] using e⟩

theorem groundComapSubfield_le_centerSubring {C : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κg) : (groundComapSubfield κg K).toSubring ≤ centerSubring C := fun _ hc => mem_centerRing_of_isCenterOfFiniteType h _ hc

variable {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem groundField_letter_eq (X : ChartTower p K a FF ℓA) (b : Bool) : (if b then X.Θ else X.Θi).gr = groundComapSubfield κg K := by
  cases b; exacts [X.grΘ.2.1, X.grΘ.1]

theorem isFFiniteSubfield_groundComapSubfield (X : ChartTower p K a FF ℓA) : IsFFiniteSubfield (groundComapSubfield κg K) := X.grΘ.1 ▸ X.Θ.gr_ok.1

theorem groundComapSubfield_le_centerSubring_firstChart (X : ChartTower p K a FF ℓA) : (groundComapSubfield κg K).toSubring ≤ centerSubring X.C₁ := groundComapSubfield_le_centerSubring X.G₁
theorem groundComapSubfield_le_centerSubring_secondChart (X : ChartTower p K a FF ℓA) : (groundComapSubfield κg K).toSubring ≤ centerSubring X.C₂ := fun _ hc => (X.h₂ true).le.1.1 (groundComapSubfield_le_centerSubring_firstChart X hc)
theorem groundComapSubfield_le_centerSubring_thirdChart (X : ChartTower p K a FF ℓA) : (groundComapSubfield κg K).toSubring ≤ centerSubring X.C₃ := fun _ hc => (X.h₃ true).le.1.1 (groundComapSubfield_le_centerSubring_secondChart X hc)

theorem isPresentedFunctionWithResidue_secondChart (X : ChartTower p K a FF ℓA) (t : Bool) (b : centerSubring X.C₁) (b' : centerSubring X.C₂) (h : (b : K) = b') :
    IsPresentedFunctionWithResidue (groundPolynomial (groundComapSubfield κg K) (centerSubring X.C₂) X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) (fun π => X.T₂ t π b) (C b') :=
  groundField_letter_eq X t ▸ (X.h₂ t).hf b b' h
theorem isPresentedFunctionWithResidue_thirdChart (X : ChartTower p K a FF ℓA) (t : Bool) (b : centerSubring X.C₂) (b' : centerSubring X.C₃) (h : (b : K) = b') :
    IsPresentedFunctionWithResidue (groundPolynomial (groundComapSubfield κg K) (centerSubring X.C₃) X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e) (fun π => X.T₃ t π b) (C b') :=
  groundField_letter_eq X t ▸ (X.h₃ t).hf b b' h
theorem isPresentedFunctionWithResidue_fourthChart (X : ChartTower p K a FF ℓA) (b : centerSubring X.C₃) (b' : centerSubring X.C₄) (h : (b : K) = b') :
    IsPresentedFunctionWithResidue (groundPolynomial (groundComapSubfield κg K) (centerSubring X.C₄) X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (fun π => X.T₄ π b) (C b') :=
  X.grΘ.1 ▸ X.h₄.hf b b' h
theorem exists_unit_factorization_thirdChart (X : ChartTower p K a FF ℓA) (t : Bool) (b : centerSubring X.C₂) (b' : centerSubring X.C₃) (h : (b : K) = b') (hb : X.C₂.IsMonomial ((b : K) : Ω)) :
    ∃ y, IsPresentedFunctionWithResidue (groundPolynomial (groundComapSubfield κg K) (centerSubring X.C₃) X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e) y 1 ∧
      ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e) π → X.T₃ t π b = π (C b') * y π :=
  groundField_letter_eq X t ▸ (X.h₃ t).unit b b' h hb

end Desingularization.LogResolution.PushedBall.GroundSubfield
