import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GradingPreservingMaps
import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open MvPolynomial

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

def subalgebraPiece (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K j) (A : Subalgebra k K) (l : Fin j → ℤ) : Submodule k A :=
  (G.pc l).comap A.val.toLinearMap

theorem mem_subalgebraPiece_iff {G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K j} {A : Subalgebra k K} {l : Fin j → ℤ} {a : A} :
    a ∈ subalgebraPiece G A l ↔ (a : K) ∈ G.pc l := Iff.rfl

end

structure GradedEtalePresentation {Λ A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A] {j : ℕ}
    (𝒜 : (Fin j → ℤ) → Submodule Λ A) [GradedAlgebra 𝒜] {n : ℕ} (t : Fin n → A) (dt : Fin n → Fin j → ℤ)
    (q : Ideal A) where
  df : Fin j → ℤ
  f : A
  hfd : f ∈ 𝒜 df
  hfq : f ∉ q
  S : Type u
  [instCommRing : CommRing S]
  [instAlgebra : Algebra (MvPolynomial (Fin n) Λ) S]
  [etale : Algebra.Etale (MvPolynomial (Fin n) Λ) S]
  𝒮 : (Fin j → ℤ) → AddSubgroup S
  [instGradedRing : GradedRing 𝒮]
  hX : ∀ i, algebraMap (MvPolynomial (Fin n) Λ) S (X i) ∈ 𝒮 (dt i)
  ψ : S →+* Localization.Away f
  surj : Function.Surjective ψ
  hψt : ∀ a, ψ (algebraMap (MvPolynomial (Fin n) Λ) S a) = algebraMap A (Localization.Away f) (aeval t a)
  hψg : ∀ (l : Fin j → ℤ) (s : S), s ∈ 𝒮 l → ∃ (e : ℕ) (a : A), a ∈ 𝒜 (l + e • df) ∧
    ψ s * algebraMap A (Localization.Away f) (f ^ e) = algebraMap A (Localization.Away f) a

attribute [instance] GradedEtalePresentation.instCommRing GradedEtalePresentation.instAlgebra GradedEtalePresentation.etale GradedEtalePresentation.instGradedRing

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
