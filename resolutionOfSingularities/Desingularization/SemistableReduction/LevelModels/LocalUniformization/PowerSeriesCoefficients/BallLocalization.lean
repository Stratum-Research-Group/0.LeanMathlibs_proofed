import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionMonotonicity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def CodimLEAtOfBallCoeffEqIdealNorm {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop := ∀ (A B : LocalizedFrame vk) i T N s V C c J' (c' : PresentationChain C C.X) (E : IdealSheaf vk B.K) (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → AppendsBallFamily (A := A) i T V c c' → A.CodimLE (m + 1) → B.F.IsAdmissibleIdeal B.variety E →
  (∀ z ∈ C.X, IsPrincipalAt (pullback B.variety E) z) →
  ∀ u ∈ C.tube C.X, ∀ z ∈ C.X, u.HasCenter z → ¬ IsUnitIn z T → u.v T < 1 →
  (∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) ∧ ∃ f ∈ y,
    (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm E u') ∧ ∃ p, IsBallPresentation i A.boundaryIdeal y ![T] T p ∧ ∃ d, d ≠ 0 ∧
      u.v (coeff d (p.τ (i f))) = B.idealNorm E u) →
  CodimLEAt c' z m

theorem mem_tube_singleton_of_isLocalization (hlf : LocalizationProperties vk) {B : LocalizedFrame vk} {J' : IdealSheaf vk B.K} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X}
    (hloc : IsLocalization B.F C B.c c J') {u : SeminormPoint vk B.K} (hu : u ∈ C.tube C.X) {z : Subalgebra vk.integer B.K} (hcz : u.HasCenter z) :
    u ∈ B.F.tube {z} := by
  have h := (hlf B J' C c hloc).1
  rw [h] at hu
  exact ⟨hu.1, hu.2.1, z, rfl, hcz⟩

theorem mem_of_isBallLocalization (hb : CommutativeAlgebra.SpecLocalizationProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
    {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K} (hset : IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra vk.integer B.K} (hz : z ∈ C.X) : T ∈ z := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hset.loc.op.1 hz
  rw [hset.cube.X_eq] at hR
  obtain ⟨R₀, -, -, hsp⟩ := hR
  have hle := ((hb.spec_iff).1 hsp).2.1
  apply hdom.1
  apply hle
  set S : Subalgebra vk.integer B.K := Algebra.adjoin vk.integer (((R₀.map (i.restrictScalars vk.integer) : Set B.K) ∪ Set.range (fun _ : Unit => T)) ∪
    ⋃ a : Unit, (fun f => i f / T) '' idealPow A.F.π N R₀)
  have hTS : T ∈ S := Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩))
  have hint : IsIntegral S T := by
    have := isIntegral_algebraMap (R := S) (A := B.K) (x := ⟨T, hTS⟩)
    simpa using this
  exact Algebra.subset_adjoin hint

theorem codimLEOfBallFamily_of_boundAtNonunitCenter (hb : CommutativeAlgebra.SpecLocalizationProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hlf : LocalizationProperties vk) (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius vk) (hrtc : RankConditionImpliesCodimLE vk)
    (hstep : CodimLEAtOfBallCoeffEqIdealNorm vk) : CodimLEOfBallFamily vk := by
  intro A B i T N s V C c J' c' E m hset happ hcod hE hEpr hyp u hu
  obtain ⟨z, hz, hcz⟩ := hu.2.2
  by_cases hT : IsUnitIn z T
  · exact codimLE_of_isUnitIn hM hCodimZeroOfUnitRadius happ m u hu z hz hcz hT
  · have hTz : T ∈ z := mem_of_isBallLocalization hb hset hz
    have hlt : u.v T < 1 := ((hcz.2 T hTz).2).2 hT
    have hat := hstep A B i T N s V C c J' c' E m hset happ hcod hE hEpr u hu z hz hcz hT hlt
      (hyp z hz u (mem_tube_singleton_of_isLocalization hlf hset.loc hu hcz) hlt)
    exact hrtc B.K B.j C C.X C.X c' C.X (hM.self C).1 (isOpenSubspace_self C.var) C.inv (Or.inl rfl) u hu z hz hcz m hat

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
