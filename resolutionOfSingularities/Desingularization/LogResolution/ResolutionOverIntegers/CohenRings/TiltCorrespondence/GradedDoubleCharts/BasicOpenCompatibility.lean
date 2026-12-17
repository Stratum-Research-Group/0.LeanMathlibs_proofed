import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ValuationUniformizerEq (V : PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb]
    [Algebra κ Kb] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D.Corresponds V P τP →
    P.seminorm ((D.πR : D.R) : K) = τP.seminorm ((D.πRb : D.Rb) : Kb)

def IsClosedUnderLocalization (V : PerfectCompleteValuation p O) {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb]
    [Algebra κ Kb] {m : ℕ} (t : Fin m → Λ) (ch : Set (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb)) {r : ℕ} (AA : Subalgebra Λ K)
    (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}) : Prop :=
  ∀ D ∈ ch, ∀ (g : AA) (hb : AAb), (g : K) ≠ 0 → (hb : Kb) ≠ 0 →
    eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb →
    ∃ D'' ∈ ch, D''.R = adjoinInverse D.R (g : K) ∧ D''.Rb = adjoinInverse D.Rb (hb : Kb) ∧
      ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D.Corresponds V P τP →
        (∀ x : D''.R, ∃ hx : (x : K) ∈ P.R, P.η ⟨(x : K), hx⟩ ∈ Set.range (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))) →
        (∀ x : D''.Rb, ∃ hx : (x : Kb) ∈ τP.R, τP.η ⟨(x : Kb), hx⟩ ∈ Set.range (algebraMap O (FractionRing O))) →
        D''.Corresponds V P τP

def HasCompatibleBasicOpenAtCenters (V : PerfectCompleteValuation p O) {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb]
    [Algebra κ Kb] {m : ℕ} (t : Fin m → Λ) {jj : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety κ Kb jj) {r : ℕ}
    (AA : Subalgebra Λ K) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) : Prop :=
  ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D.Corresponds V P τP →
    ∀ (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (R : Subalgebra Λ K) (Rb : Subalgebra κ Kb),
    IsOpenSubspace O' F.X → IsOpenSubspace Ob Fb.X → IsCenterOfUntiltPointIn F.X P R → IsCenterOfTiltPointIn Fb.X τP Rb → R ∈ O' → Rb ∈ Ob →
    ∃ (g : AA) (hb : AAb), (g : K) ≠ 0 ∧ (hb : Kb) ≠ 0 ∧ eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb ∧
      spec (adjoinInverse D.R (g : K)) ⊆ O' ∧ spec (adjoinInverse D.Rb (hb : Kb)) ⊆ Ob ∧
      ∃ hx : ((g : K))⁻¹ ∈ P.R, P.η ⟨((g : K))⁻¹, hx⟩ ∈ Set.range (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
