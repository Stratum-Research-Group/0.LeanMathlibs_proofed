import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)]

def DoubleChart.IsLiftOf (V : PerfectCompleteValuation p O) (D : DoubleChart (p := p) Λ K kb Kb) (P : UntiltPoint V Λ K)
    (j : D.S →+* WittVector p O) : Prop :=
  ∃ h : ∀ s, (D.ι s : K) ∈ P.R,
    (∃ τ₀, IsPointLift V D.C j τ₀) ∧ IsDistinguished V (j (D.C.equation p)) ∧
    Ideal.span {j (D.C.equation p)} = Ideal.span {P.ξ} ∧
    ∀ s, P.η ⟨(D.ι s : K), h s⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s))

def DoubleChart.IsTiltOf (V : PerfectCompleteValuation p O) (D : DoubleChart (p := p) Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O) : Prop :=
  ∃ h : ∀ s, (D.ιb s : Kb) ∈ τP.R,
    IsTiltPoint V D.C τ ∧ ∀ s, τP.η ⟨(D.ιb s : Kb), h s⟩ = algebraMap O (FractionRing O) (τ s)

def DoubleChart.Corresponds (V : PerfectCompleteValuation p O) (D : DoubleChart (p := p) Λ K kb Kb) (P : UntiltPoint V Λ K) (τP : TiltPoint V kb Kb) : Prop :=
  ∃ (j : D.S →+* WittVector p O) (τ : D.S →+* O), D.IsLiftOf V P j ∧ D.IsTiltOf V τP τ ∧ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j τ

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
