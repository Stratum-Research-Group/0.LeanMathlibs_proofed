import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.ResolutionFromLocalRefinement
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable (k : Type u) [Field k]

def ConductorContainsPow : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O : Subalgebra k K) (c : Set K),
  O.FG → SpansFractionField O → c.Finite → c ⊆ O →
  (∀ R ∈ _root_.Desingularization.LogRegularModels.spec O, (∃ g ∈ c, _root_.Desingularization.LogRegularModels.IsUnitIn R g) → ∀ z : K, IsIntegral R z → z ∈ R) →
  ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span O c ^ s : Submodule O K) : Set K), ∀ h ∈ _root_.Desingularization.LogRegularModels.normalization O, x * h ∈ O

def IdealOfIdealSheafEqSpanSections : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData) (U : S.affineOpens) (hη : genericPoint S ∈ (U : S.Opens)) (x : S), x ∈ (U : S.Opens) →
  M.idealOfIdealSheaf I (M.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) (SectionSubalgebras.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens))))

def PushforwardIdealEqSpan : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K) (hNF : NormalizationFinite k) (Jb : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M hNF).spaceOfStalks)
  (hJb : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M hNF).spaceOfStalks Jb) (U : S.Opens) (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) (E : Set K),
  E ⊆ SectionSubalgebras.sectionsSubalgebra M U hη → (∀ h ∈ _root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M U hη), ∀ e ∈ E, h * e ∈ E) →
  (∀ x' : Normalization.normalization S, Normalization.fromNormalization S x' ∈ U → Jb ((Normalization.normalizationModel M hNF).stalkSubalgebra x') = _root_.Desingularization.LogRegularModels.spanIn ((Normalization.normalizationModel M hNF).stalkSubalgebra x') E) →
  ∀ x ∈ U, M.idealOfIdealSheaf ((SectionSubalgebras.idealSheafOfCoherentIdeal (Normalization.normalizationModel M hNF) hV hJb).map (Normalization.fromNormalization S)) (M.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) E

def ExistsNormalizationIdealRegularSnc (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X₀ : Scheme.{u}) [IsIntegral X₀]
  [QuasiSeparatedSpace X₀] (M₀ : FunctionFieldModel X₀ k K) (hNF : NormalizationFinite k) (I₀ : X₀.IdealSheafData),
  Algebra.trdeg k K ≤ n → (∀ x, x ∈ I₀.support ↔ ¬ IsRegularLocalRing (X₀.presheaf.stalk x)) →
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks J ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsRegularLocalRing R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R') ∧
    ∀ R ∈ (Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R

def ExistsRegularBlowupOfIntegral (n : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)), IsIntegral X → IsSeparated f →
    LocallyOfFiniteType f → QuasiCompact f → topologicalKrullDim X ≤ n →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ (a.support : Set X) ⊆ _root_.Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X ∧
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)

end Desingularization.SemistableReduction.RegularSncBlowups

