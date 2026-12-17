import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def NormalizationFiniteOfPerfectField : Prop := ∀ (C : Type u) [Field C] [PerfectField C], GaussRingFiniteness.IntegralClosureFiniteOverField C

def SmoothLocallyEtaleOverAffineSpace : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Algebra.Smooth k A] (𝔭 : Ideal A) [𝔭.IsPrime],
    ∃ (f : A) (n : ℕ) (φ : MvPolynomial (Fin n) k →ₐ[k] Localization.Away f), f ∉ 𝔭 ∧ φ.toRingHom.Etale

def SmoothDescendsAlongFieldExtension : Prop :=
  ∀ (k K A : Type u) [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A] [Algebra.FiniteType k A],
    Algebra.Smooth K (TensorProduct k K A) → Algebra.Smooth k A

end Desingularization.SemistableReduction.LevelIdeals
