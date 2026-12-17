import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses

universe u

namespace Foliation.AllRanks.Local.GradedData

open Curves.LocalToGlobal StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

noncomputable def boundaryMonomial (S : StrictHenselianSetting k Ω E) (a : Fin S.dim → ℤ) : E :=
  ∏ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i ^ a i else 1

def IsHomogeneousOfDegree (S : StrictHenselianSetting k Ω E) (a : Fin S.dim → ℤ) (h : E) : Prop :=
  ∃ c ∈ S.functionField, h = c * boundaryMonomial S a

structure IsGradedStandard (S : StrictHenselianSetting k Ω E) : Prop where
  toIsStandardRings : S.IsStandardRings

  regularParams_homogeneous : ∀ l : Fin S.dim, ∃ a : Fin S.dim → ℤ, IsHomogeneousOfDegree S a (S.regularParams l)

  kummer_indep : ∀ (s : Finset (Fin S.dim → ℤ)) (c : (Fin S.dim → ℤ) → E), (∀ a ∈ s, c a ∈ S.functionField) →
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → boundaryMonomial S (a - b) ∉ S.functionField) →
    ∑ a ∈ s, c a * boundaryMonomial S a = 0 → ∀ a ∈ s, c a = 0

  kummerNormalization_homogeneousDecomposition : ∀ h ∈ S.kummerNormalization, ∃ (s : Finset (Fin S.dim → ℤ)) (f : (Fin S.dim → ℤ) → E),
    (∀ a ∈ s, f a ∈ S.kummerNormalization ∧ IsHomogeneousOfDegree S a (f a)) ∧ h = ∑ a ∈ s, f a

  A_normal : IsIntegrallyClosed S.affineRing

def IsLogDerivation (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) : Prop :=
  (∀ h ∈ S.kummerNormalization, X h ∈ S.kummerNormalization) ∧ ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ g ∈ S.kummerNormalization, X (S.regularParams i) = S.regularParams i * g

def IsHomogeneousDerivation (S : StrictHenselianSetting k Ω E) (a : Fin S.dim → ℤ) (X : Derivation k E E) : Prop :=
  ∀ (b : Fin S.dim → ℤ) (h : E), IsHomogeneousOfDegree S b h → IsHomogeneousOfDegree S (a + b) (X h)

def InHenselLogDerivations (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) : Prop :=
  ∃ s ∈ S.strictHenselization, ∃ X' : Derivation k E E, IsLogDerivation S X' ∧ X = s • X'

noncomputable def blockExponents (S : StrictHenselianSetting k Ω E) (pos : Fin S.dim → ℕ) (s0 M : ℝ) (i : Fin S.dim) : ℝ :=
  if (i : ℕ) < S.numRoots then 2 * M else M + pos i * s0

def InSqAddBoundaryIdeal (S : StrictHenselianSetting k Ω E) (N : Fin S.dim → E) (h : E) : Prop :=
  ∃ (c : Fin S.dim → Fin S.dim → E) (b : Fin S.dim → E), (∀ l l', c l l' ∈ S.kummerNormalization) ∧ (∀ i, b i ∈ S.kummerNormalization) ∧
    h = (∑ l, ∑ l', c l l' * N l * N l') + ∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then b i * S.regularParams i else 0

def IsBlockIndexing (S : StrictHenselianSetting k Ω E) (pos blk : Fin S.dim → ℕ) (qlen : ℕ → ℕ) : Prop :=
  (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → pos l < qlen (blk l)) ∧
  ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → ∀ j < qlen (blk l), ∃! l' : Fin S.dim, S.numRoots ≤ (l' : ℕ) ∧ blk l' = blk l ∧ pos l' = j

end Foliation.AllRanks.Local.GradedData
