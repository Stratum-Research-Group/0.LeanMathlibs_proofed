import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorCenterData
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}
noncomputable def TaylorData.taylorPoint (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (a : Fin j → E'.Q) (f : L.O) : E'.Q :=
  Desingularization.NonarchimedeanAnalysis.evalTsum (fun m : Fin n => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0)
    (map (E'.i : E.Q →+* E'.Q) (Y.tayj ⟨L.ξ f, L.O_le f⟩))
end

variable (k : Type u) [Field k] (p : ℕ)

def SupNormEquivTransferOfBounded : Prop :=
  ∀ (K₀ H : Type u) [NormedField K₀] [NormedField H] [IsUltrametricDist H] (φ : K₀ →+* H) (ι : Type) (r : ℕ)
    (x x' : ι → Fin r → K₀) (C : ℝ), (∀ y, ‖φ y‖ = ‖y‖) → (∀ I s, ‖x I s‖ ≤ C ∧ ‖x' I s‖ ≤ C) →
    (∀ (c : Fin r → K₀) (ρ : ℝ), (∀ I, ‖∑ s, c s * x I s‖ ≤ ρ) ↔ ∀ I, ‖∑ s, c s * x' I s‖ ≤ ρ) →
    ∀ (c : Fin r → H) (ρ : ℝ), (∀ I, ‖∑ s, c s * φ (x I s)‖ ≤ ρ) ↔ ∀ I, ‖∑ s, c s * φ (x' I s)‖ ≤ ρ

def BlockNormEqCoeffNorm : Prop := ForallInductionState k p fun {K P _ _ _ _ _ _ n t j} hj S _ w => ∀ (E : BigIsometricExtension k P) (L : FieldTower S hj w E)
  (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (S'' : TangentModelData p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a →
  ∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → S''.M) (h₀ : Fin r → S.M) (f : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → Fin r → L.O),
    (∀ s, (h₀ s : K) = h s) → (∀ I s, (f I s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (fiberCoeff hj (S.Φ (h₀ s)) I)) → ∀ ρ : ℝ, 0 ≤ ρ →
    (blockNorm S'' hj a c h ≤ ρ ↔ ∀ I, ‖∑ s, c s * Y.taylorPoint E' a (f I s)‖ ≤ ρ)

def SameFiberPointsDifferByDeckTransformation : Prop := ForallInductionState k p fun {_ P _ _ _ _ _ _ n _ j} hj S κ w => κ = .inv → DeckTransformProperties S hj →
  ∀ (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (a a' : Fin j → E'.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
  (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
  ∃ δ, IsDeckTransformation S hj δ ∧ ∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f f' : L.O), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj g →
    (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) → Y.taylorPoint E' a' f = Y.taylorPoint E' a f'

end Desingularization.LogResolution.DeckTransformations
