import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SupNormSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable (w : Fin j → series j P) (bas : Fin d → series j P)

def decomposition (f : series j P) (c : Fin d → series j P) : Prop :=
  (∀ i, IsBounded (c i)) ∧ f = ∑ i, subst w (c i) * bas i

open Classical in
noncomputable def coordinate (f : series j P) : Fin d → series j P :=
  if h : ∃ c, decomposition w bas f c then Classical.choose h else 0

noncomputable def majorantFunction (f : series j P) : Matrix (Fin d) (Fin d) (series j P) :=
  Matrix.of fun s t => coordinate w bas (f * bas t) s

noncomputable def norm (f : series j P) : series j P := (majorantFunction w bas f).det

structure AdaptedBasis : Prop where
  hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0
  hbas : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (bas i)
  hdec : ∀ f : series j P, IsBounded f → ∃ c, decomposition w bas f c
  hiso : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i, supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i')

variable {w bas}

lemma coord_spec (h : AdaptedBasis w bas) {f : series j P} (hf : IsBounded f) : decomposition w bas f (coordinate w bas f) := by
  have e := h.hdec f hf
  unfold coordinate
  rw [dif_pos e]
  exact Classical.choose_spec e

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
