import Desingularization.LogResolution.OrthonormalFrames.BoundedSubstitution
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {p n j : ℕ} {P H : Type u} [NormedField P] [NormedField H] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (f' : G.E →+* H)

noncomputable def fiberCoeffInBoundedSubalgebra (F : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : G.O :=
  ⟨fiberCoeff hj (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I, (G.O_eq _).2 (hasBoundedCoeffs_fiberCoeff hj ((Gn.O_eq _).1 F.2) I)⟩

noncomputable def verticalExpansion (F : Gn.O) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H := fun I => f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn F I))

lemma coeff_verticalExpansion (F : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : coeff I (verticalExpansion hj G Gn f' F) = f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn F I)) :=
  rfl

lemma norm_coeff_verticalExpansion (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖coeff I (verticalExpansion hj G Gn f' F)‖ = Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I) := by
  rw [coeff_verticalExpansion, hf', G.iso]; rfl

lemma hasBoundedCoeffs_verticalExpansion (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (verticalExpansion hj G Gn f' F) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), fun I => by
    rw [norm_coeff_verticalExpansion hj G Gn f' hf']; exact supNorm_fiberCoeff_le hj ((Gn.O_eq _).1 F.2) I⟩

lemma supNorm_verticalExpansion (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) : Desingularization.NonarchimedeanAnalysis.supNorm (verticalExpansion hj G Gn f' F) = Desingularization.NonarchimedeanAnalysis.supNorm (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  rw [supNorm_eq_iSup_supNorm_fiberCoeff hj ((Gn.O_eq _).1 F.2)]
  show (⨆ I, ‖coeff I (verticalExpansion hj G Gn f' F)‖) = _
  simp_rw [norm_coeff_verticalExpansion hj G Gn f' hf']

lemma fiberCoeffBounded_add (F F' : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeffInBoundedSubalgebra hj G Gn (F + F') I = fiberCoeffInBoundedSubalgebra hj G Gn F I + fiberCoeffInBoundedSubalgebra hj G Gn F' I :=
  Subtype.ext (fiberCoeff_add hj _ _ I)

lemma fiberCoeffBounded_mul (F F' : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeffInBoundedSubalgebra hj G Gn (F * F') I =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, fiberCoeffInBoundedSubalgebra hj G Gn F q.1 * fiberCoeffInBoundedSubalgebra hj G Gn F' q.2 := by
  apply Subtype.ext
  show fiberCoeff hj ((F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) * (F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) I = _
  rw [fiberCoeff_mul]; push_cast; rfl

lemma fiberCoeffBounded_one (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeffInBoundedSubalgebra hj G Gn 1 I = if I = 0 then 1 else 0 := by
  apply Subtype.ext
  show fiberCoeff hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = _
  rw [fiberCoeff_one]; split_ifs <;> rfl

lemma fiberCoeffBounded_zero (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeffInBoundedSubalgebra hj G Gn 0 I = 0 :=
  Subtype.ext (fiberCoeff_zero hj I)

noncomputable def verticalExpansionHom (hf' : ∀ x, ‖f' x‖ = ‖x‖) (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H))
    (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Gn.O →+* O2 where
  toFun F := ⟨verticalExpansion hj G Gn f' F, (hO2 _).2 (hasBoundedCoeffs_verticalExpansion hj G Gn f' hf' F)⟩
  map_one' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn 1 I)) = coeff I (1 : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)
    rw [fiberCoeffBounded_one, coeff_one]; split_ifs <;> simp
  map_mul' F F' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn (F * F') I)) = coeff I (verticalExpansion hj G Gn f' F * verticalExpansion hj G Gn f' F')
    rw [fiberCoeffBounded_mul, coeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, map_mul]; rfl
  map_zero' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn 0 I)) = coeff I (0 : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)
    rw [fiberCoeffBounded_zero]; simp
  map_add' F F' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn (F + F') I)) = coeff I (verticalExpansion hj G Gn f' F + verticalExpansion hj G Gn f' F')
    rw [fiberCoeffBounded_add, map_add, map_add, map_add]; rfl

lemma coe_verticalExpansionHom (hf' : ∀ x, ‖f' x‖ = ‖x‖) (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H))
    (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (F : Gn.O) :
    ((verticalExpansionHom hj G Gn f' hf' O2 hO2 F : O2) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H) = verticalExpansion hj G Gn f' F := rfl

lemma verticalExpansion_eq_C_of_eq_baseToAll (F : Gn.O) (g : G.O) (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    verticalExpansion hj G Gn f' F = C (f' (G.ψ g)) := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_verticalExpansion, coeff_C]
  have key : fiberCoeffInBoundedSubalgebra hj G Gn F I = if I = 0 then g else 0 := by
    apply Subtype.ext
    show fiberCoeff hj (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = _
    rw [h, fiberCoeff_baseToAll]; split_ifs <;> rfl
  rw [key]; split_ifs <;> simp

lemma verticalExpansion_eq_X_of_eq_X (F : Gn.O) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = X v.1) :
    verticalExpansion hj G Gn f' F = X v := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_verticalExpansion, coeff_X]
  have key : fiberCoeffInBoundedSubalgebra hj G Gn F I = if I = Finsupp.single v 1 then 1 else 0 := by
    apply Subtype.ext
    show fiberCoeff hj (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = _
    rw [h, fiberCoeff_X_vertical]; split_ifs <;> rfl
  rw [key]; split_ifs <;> simp

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion
