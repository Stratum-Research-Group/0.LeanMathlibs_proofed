import Desingularization.ReductionOrder.AdmissibleSubst
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable (w : Fin j → PolydiscSeries j P) (bas : Fin d → PolydiscSeries j P)

def IsCoordinates (f : PolydiscSeries j P) (c : Fin d → PolydiscSeries j P) : Prop :=
  (∀ i, HasBoundedCoeffs (c i)) ∧ f = ∑ i, subst w (c i) * bas i

open Classical in
noncomputable def coordinates (f : PolydiscSeries j P) : Fin d → PolydiscSeries j P :=
  if h : ∃ c, IsCoordinates w bas f c then Classical.choose h else 0

noncomputable def mulMatrix (f : PolydiscSeries j P) : Matrix (Fin d) (Fin d) (PolydiscSeries j P) :=
  Matrix.of fun s t => coordinates w bas (f * bas t) s

noncomputable def relNorm (f : PolydiscSeries j P) : PolydiscSeries j P := (mulMatrix w bas f).det

structure IsQuotientBasis : Prop where
  hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0
  hbas : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)
  hdec : ∀ f : PolydiscSeries j P, HasBoundedCoeffs f → ∃ c, IsCoordinates w bas f c
  hiso : ∀ c : Fin d → PolydiscSeries j P, (∀ i, HasBoundedCoeffs (c i)) → ∀ i, supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i')

variable {w bas}

lemma isCoordinates_coordinates (h : IsQuotientBasis w bas) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) : IsCoordinates w bas f (coordinates w bas f) := by
  have e := h.hdec f hf
  unfold coordinates
  rw [dif_pos e]
  exact Classical.choose_spec e

end

end Desingularization.NilpotentDerivations.OrderIdeals
