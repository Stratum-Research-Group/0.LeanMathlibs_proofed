import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
universe u

def BlowupSigmaOfComponents : Prop := ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (m : ℕ) (q : Fin m → X.IdealSheafData)
  (a : X.IdealSheafData) (W : Fin m → Scheme.{u}) (π : ∀ i, W i ⟶ (q i).subscheme),
  (⨅ i, q i) = ⊥ → a = (⨆ i, (a ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)) →
  (∀ i, Desingularization.Blowup.IsBlowupAlongIdealSheaf (π i) (a.comap (q i).subschemeι)) →
  Desingularization.Blowup.IsBlowupAlongIdealSheaf (Sigma.desc fun i => π i ≫ (q i).subschemeι) a

def ExtensionByZero : Prop := ∀ (X : Scheme.{u}) (m : ℕ) (q : Fin m → X.IdealSheafData)
  (b : ∀ i, (q i).subscheme.IdealSheafData),
  (∀ i, b i ≤ (⨅ (k : Fin m) (_ : k ≠ i), q k).comap (q i).subschemeι) →
  (∀ i, (⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)).comap (q i).subschemeι = b i) ∧
  (⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)) =
    ⨆ i, ((⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)) ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)

def EffectiveCartierPullbackSplits : Prop := ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (m : ℕ) (q : Fin m → X.IdealSheafData)
  (a : X.IdealSheafData) (T : Scheme.{u}) (g : T ⟶ X),
  (⨅ i, q i) = ⊥ → a = (⨆ i, (a ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)) → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap g) →
  ∃ V : Fin m → T.Opens, (∀ t : T, ∃ i, t ∈ V i) ∧ (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
    (∀ i, q i ≤ ((V i).ι ≫ g).ker) ∧ ∀ i (V' : T.Opens), q i ≤ (V'.ι ≫ g).ker → V' ≤ V i

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
