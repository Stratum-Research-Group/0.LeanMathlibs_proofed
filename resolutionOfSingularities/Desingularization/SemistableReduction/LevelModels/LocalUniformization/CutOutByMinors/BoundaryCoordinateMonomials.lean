import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ColonSubalgebraBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ExistsCommonCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def toMonoidWithZeroHom (w : SeminormPoint vk K) (h : w.R = ⊤) : K →*₀ ℝ where
  toFun := w.v
  map_zero' := (w.supp 0 w.R.zero_mem).2 (fun hu => hu.2.1 rfl)
  map_one' := w.one
  map_mul' := fun x y => w.mul x (by rw [h]; trivial) y (by rw [h]; trivial)

theorem toMonoidWithZeroHom_apply (w : SeminormPoint vk K) (h : w.R = ⊤) (x : K) : toMonoidWithZeroHom w h x = w.v x := rfl

theorem inv_mem_monomialColonSubalgebra_of_isMonomial (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (C : FramedSemistableRing η) (B : Subalgebra vk.integer K) {g : K}
    (hg : g ∈ monomialColonSubalgebra hR C B) (hm : C.IsMonomial g) : g⁻¹ ∈ monomialColonSubalgebra hR C B := by
  obtain ⟨β, hβ, mβ, e⟩ := hg
  refine ⟨g * β, e, isMonomial_mul hR C hm mβ, ?_⟩
  rw [← mul_assoc, inv_mul_cancel₀ (ne_zero_of_isMonomial C hm), one_mul]
  exact hβ

theorem isDeformationMap_of_isPurelyTranscendentalBy {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hv : IsPurelyTranscendentalBy i v) (τ : PowerSeriesHom vk K' σ)
    (h1 : ∀ f, constantCoeff (τ (i f)) = i f) (h2 : ∀ a, constantCoeff (τ (v a)) = v a) : IsDeformationMap τ := by
  let φ : K' →+* K' := (constantCoeff (σ := σ) (R := K')).comp τ.toRingHom
  have hle : (IntermediateField.adjoin k (Set.range i ∪ Set.range v)).toSubfield ≤ φ.eqLocusField (RingHom.id K') := by
    refine IntermediateField.adjoin_le_subfield (F := k) (S := Set.range i ∪ Set.range v) ?_ ?_
    · rintro _ ⟨c, rfl⟩
      show φ _ = _
      rw [← i.commutes c]
      exact h1 _
    · rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
      · exact h1 f
      · exact h2 a
  intro f
  have hf : f ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by
    rw [hv.2]
    trivial
  exact hle hf

theorem map_mem_span_algebraMap_of_valuation_lt_one (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (h : ∀ f ∈ R, i f ∈ S) {p : K}
    (hp : p ∈ span R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c}) :
    i p ∈ span S {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K' c} := by
  refine Submodule.span_induction (p := fun x _ => i x ∈ span S {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K' c})
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨c, hc, rfl⟩
    exact Submodule.subset_span ⟨c, hc, i.commutes c⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (⟨i a, h a a.2⟩ : S) hx
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension
