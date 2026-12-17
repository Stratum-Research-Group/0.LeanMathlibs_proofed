import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.SemistableReduction.StableCharts.MonomialActionExtensions
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace TowerExtensions
namespace GenericShiftDynamics

theorem apply_comp_isometry_of_isHenselianFunctionWithResidue {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [IsAlgClosed F] {I : Ideal A} {f : (A →+* F) → F} {a₀ : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a₀)
    (ι : F →+* F) (hι : ∀ z, ‖ι z‖ = ‖z‖) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    f (ι.comp π) = ι (f π) := by
  obtain ⟨p, z, -, hval⟩ := hf
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.henselian_function_axioms.1 A F I p π hπ
  have hπ' : Desingularization.HenselianFunctions.IsAdmissible I (ι.comp π) :=
    ⟨fun x => by rw [RingHom.comp_apply, hι]; exact hπ.1 x,
     fun x hx => by rw [RingHom.comp_apply, hι]; exact hπ.2 x hx⟩
  have hy' : p.IsHenselSolution (ι.comp π) (ι ∘ y) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← MvPolynomial.eval₂_comp_left, hy.1 i, map_zero]
    · rw [Function.comp_apply, RingHom.comp_apply, ← map_sub, hι]; exact hy.2 i
  rw [hval _ hπ' _ hy', hval _ hπ _ hy, MvPolynomial.eval₂_comp_left]

theorem comp_evalPoint {R : Type u} [CommRing R] {F : Type u} [NormedField F] {e : ℕ} (ι : F →+* F) (Q : R →+* F)
    (s : Fin e → F) : ι.comp (Desingularization.HenselianFunctions.evalPoint Q s) = Desingularization.HenselianFunctions.evalPoint (ι.comp Q) (ι ∘ s) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [Desingularization.HenselianFunctions.evalPoint]

section
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem secondExtensionMap_comp_isometry [CompleteSpace Ω] [IsAlgClosed Ω] (X : ChartTowerData p K a FF ℓA) (bb : Bool) (ι : Ω →+* Ω)
    (hι : ∀ z, ‖ι z‖ = ‖z‖) (π : MvPolynomial (Fin X.e) (chartSubring X.C₂) →+* Ω)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) X.e) π) (b : chartSubring X.C₁) :
    X.T₂ bb (ι.comp π) b = ι (X.T₂ bb π b) := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let b' : chartSubring X.C₂ := ⟨b.1, h12 b.2⟩
  exact apply_comp_isometry_of_isHenselianFunctionWithResidue ((X.h₂ bb).hf b b' rfl) ι hι π hπ

end

end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
