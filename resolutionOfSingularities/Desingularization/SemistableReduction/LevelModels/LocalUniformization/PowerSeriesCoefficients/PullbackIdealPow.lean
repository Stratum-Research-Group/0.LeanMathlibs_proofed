import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedChartDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem set_pow_subset {E : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ E) : ∀ n : ℕ, S ^ n ⊆ E
  | 0 => by
    rw [pow_zero]
    intro x hx
    rw [Set.mem_one] at hx
    rw [hx]
    exact one_mem _
  | n + 1 => by
    rw [pow_succ]
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact mul_mem (set_pow_subset h n ha) (h hb)

theorem isOpenSubspace_spec_of_isAffineChart {E : Subalgebra vk.integer K} (hE : GlobalPrincipalization.IsAffineChart E) : IsOpenSubspace (spec E) (spec E) :=
  ⟨subset_rfl, fun _ hR => ⟨E, hE, hR, subset_rfl⟩⟩

theorem idealPow_eq_span_pow_of_eq_span {J : IdealSheaf vk K} {O : Subalgebra vk.integer K} {S : Set K} (h : J O = span O S) (M : ℕ) :
    idealPow J M O = span O (S ^ M) := by
  show ((Submodule.span O (J O) ^ M : Submodule O K) : Set K) = _
  rw [h]
  show ((Submodule.span O ((Submodule.span O S : Submodule O K) : Set K) ^ M : Submodule O K) : Set K) = _
  rw [Submodule.span_eq, Submodule.span_pow]
  rfl

end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_finite_homogeneous_generators_pullback (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {Ξ : IdealSheaf vk B.K}
    {G : TorusGrading vk B.K 1} (hG : ∀ l, (G.pc l : Set B.K) = {x | HasWeight i μ (l 0) x})
    (hG2 : ∀ L (x : B.K), x ∈ B.F.G.pc L → ∃ e : ℤ, HasWeight i μ e x) (hΞ : B.IsStableIdeal Ξ)
    {E : Subalgebra vk.integer B.K} (hE : GlobalPrincipalization.IsAffineChart E) (hEi : G.IsHomogeneousSubalgebra E)
    (hover : ∀ R' ∈ spec E, ∃ Rc ∈ B.variety, Dominates R' Rc) :
    ∃ S : Set B.K, S.Finite ∧ IsGeneratedOn E (pullback B.variety Ξ) S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  have hconv : ∀ L x, x ∈ B.F.G.pc L → ∃ l, x ∈ G.pc l := fun L x hx => by
    obtain ⟨e, he⟩ := hG2 L x hx
    exact ⟨fun _ => e, (mem_component_iff hG).2 he⟩
  have hsp : G.IsCoveredByHomogeneousCharts B.variety := fun R hR => by
    obtain ⟨affineChart, h1, h2, h3, h4⟩ := B.F.inv R hR
    exact ⟨affineChart, h1, isHomogeneousSubalgebra_of_refines hconv h2, h3, h4⟩
  have hsE : G.IsCoveredByHomogeneousCharts (spec E) := fun R hR => ⟨E, hE, hEi, hR, subset_rfl⟩
  have hiX : G.IsHomogeneousIdeal B.variety Ξ := by
    apply hI.inv_loc
    intro R hR
    obtain ⟨affineChart, h1, h2, h3, h4⟩ := B.F.inv R hR
    obtain ⟨S, hSA, hSh, hSg⟩ := hΞ.1.2.1 affineChart h1 h2 h4
    refine ⟨affineChart, S, h1, isHomogeneousSubalgebra_of_refines hconv h2, h3, ⟨hSA, hSg⟩, fun f hf => ?_⟩
    obtain ⟨L, hL⟩ := hSh f hf
    exact ⟨_, (hconv L f hL).choose_spec⟩
  obtain ⟨h1, -, h3⟩ := hI.pull_idl (W := B.variety) (W' := spec E) (J := Ξ) B.F.var (isOpenSubspace_spec_of_isAffineChart hE) hover hΞ.1.1
  exact hI.inv_fin h1 (h3 G hsp hsE hiX) hE hEi subset_rfl

theorem idealPow_pullback_eq_span_pow_of_isValuationSubalgebra (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) {B : LocalizedFrame vk} {Ξ : IdealSheaf vk B.K} {E : Subalgebra vk.integer B.K}
    (hover : ∀ R' ∈ spec E, ∃ Rc ∈ B.variety, Dominates R' Rc) {S : Set B.K} (hS : IsGeneratedOn E (pullback B.variety Ξ) S)
    (M : ℕ) {O : Subalgebra vk.integer B.K} (hO : IsValuationSubalgebra O) (hEO : E ≤ O) :
    idealPow (pullback B.variety Ξ) M O = span O (S ^ M) := by
  apply idealPow_eq_span_pow_of_eq_span
  have hOl : IsLocalSubalgebra O := (hB.val hO).1
  obtain ⟨R', ⟨hR', hdom⟩, -⟩ := hB.centre hOl hEO
  obtain ⟨Rc, hRc, hdomc⟩ := hover R' hR'
  have hR'l : IsLocalSubalgebra R' := (hB.spec_iff.mp hR').1
  have h1 := hI.pull_at (J := Ξ) B.F.var hRc hOl (dominates_trans hdom hdomc)
  have h2 := hI.pull_at (J := Ξ) B.F.var hRc hR'l hdomc
  rw [h1, ← span_span_of_le (R := R') hdom.1, ← h2, hS.2 R' hR', span_span_of_le hdom.1]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
