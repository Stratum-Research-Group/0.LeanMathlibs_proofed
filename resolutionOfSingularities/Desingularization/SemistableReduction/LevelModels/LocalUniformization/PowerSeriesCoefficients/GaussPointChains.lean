import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}
def IsMember (c : PresentationChain F V) (R : Subalgebra vk.integer K) (p : LocalPresentation vk K) : Prop := p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt R
def IsStable (c : PresentationChain F V) (W : ModelSpace vk K) (J : IdealSheaf vk K) : Prop :=
  IsCoherentIdealSheaf W J ∧ F.G.IsHomogeneousIdeal W J ∧ ∀ m ∈ c.M, m.StabilizesIdeal W J
def IsStrictlyStable (c : PresentationChain F V) (W : ModelSpace vk K) (J : IdealSheaf vk K) : Prop :=
  IsCoherentIdealSheaf W J ∧ ∀ R ∈ W, ∀ p, IsMember c R p → MapsCoeffsInto p.τ (J R)
def IsEquivariant (c : PresentationChain F V) (W : ModelSpace vk K) : Prop := ∀ R ∈ W, ∀ p, IsMember c R p → MapsCoeffsInto p.τ R
def IsInvariantPoint (c : PresentationChain F V) (ξ : Subalgebra vk.integer K) : Prop := ∀ p, IsMember c ξ p → MapsCoeffsInto p.τ (nonunitsIn ξ)
def complementIdeal (W U : ModelSpace vk K) : IdealSheaf vk K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ U → f ∈ nonunitsIn R'}
def SamePresentations {F' : EquivariantVarietyWithBoundary vk K j} {V' : ModelSpace vk K} (c : PresentationChain F V) (c' : PresentationChain F' V') : Prop :=
  List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) c.M c'.M
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure ChainProperties : Prop where
  at_iff : ∀ {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V) {R p}, IsSeparatedVariety V → R ∈ V →
    (p ∈ m.presentationsAt R ↔ ∃ i, p = m.p i ∧ R ∈ spec (m.A i))
  at_ne : ∀ {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V) {R}, IsSeparatedVariety V → R ∈ V → ∃ p, p ∈ m.presentationsAt R
  at_dom : ∀ {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V) {R S}, IsSeparatedVariety V → R ∈ V → IsLocalSubalgebra S → Dominates S R →
    m.presentationsAt S = m.presentationsAt R
  at_gen : ∀ {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V) {R ξ}, IsSeparatedVariety V → R ∈ V → ξ ∈ spec R → m.presentationsAt R ⊆ m.presentationsAt ξ
  at_rep : ∀ {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V) {R p p'}, IsSeparatedVariety V → R ∈ V → p ∈ m.presentationsAt R → p' ∈ m.presentationsAt R →
    p.T = p'.T ∧ ∃ c, IsChangeOfParameters R c ∧ ∀ f, p'.τ f = subst c (p.τ f)
  T_eq : ∀ {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V) (i l : m.ι), (m.p i).T = (m.p l).T ∧ (m.p i).N = (m.p l).N
  mapsCoeffsInto_of_isMember : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R p}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → R ∈ V → IsMember c R p →
    MapsCoeffsInto p.τ R ∧ p.T ∈ R ∧ p.HasGroupLaw
  word_ex : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R}, IsSeparatedVariety V → R ∈ V → ∃ l, c.IsPresentationWordAt R l
  word_ok : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R l}, R ∈ V → c.IsPresentationWordAt R l → (∀ p ∈ l, IsMember c R p) ∧ l.Pairwise (CommuteUpToSubstitution R) ∧
    c.tor ∈ l ∧ ∀ m ∈ c.M, ∃ p ∈ l, p ∈ m.presentationsAt R
  word_with : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R p}, IsSeparatedVariety V → R ∈ V → IsMember c R p → ∃ l, c.IsPresentationWordAt R l ∧ p ∈ l
  wordAt_eq : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R S l l'}, IsSeparatedVariety V → R ∈ V → R ≤ S → (∀ p ∈ l, MapsCoeffsInto p.τ S) →
    (∀ p ∈ l', MapsCoeffsInto p.τ S) → c.IsPresentationWordAt R l → c.IsPresentationWordAt R l' → ∀ I, coeffSpan S (expansionOfList l).τ I = coeffSpan S (expansionOfList l').τ I
  keeps_rep : ∀ {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V) {R S p p'} {I : Set K}, IsSeparatedVariety V → R ∈ V → R ≤ S →
    p ∈ m.presentationsAt R → p' ∈ m.presentationsAt R → (MapsCoeffsInto p.τ (span S I) → MapsCoeffsInto p'.τ (span S I)) ∧
    ∀ f, HasCoeffsIn (span S I) (p.τ f) → HasCoeffsIn (span S I) (p'.τ f)
  pi : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → IsStable c V (pullback F.X F.π) ∧ ∀ R ∈ V, ∀ p, IsMember c R p →
    (∀ f ∈ pullback F.X F.π R, HasCoeffsIn (radical R (pullback F.X F.π R)) (p.τ f)) ∧ ∀ m ∈ monomials (pullback F.X F.π) R, ScalesByUnit R p.τ m
  isEquivariant_and_isEquivariant_blowup : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsStable c V J → IsEquivariant c V ∧ IsEquivariant c (normalizedBlowup V J)
  mono_eqv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ S, IsPoint S → (∃ R ∈ V, Dominates S R) → ∀ p, IsMember c S p → MapsCoeffsInto p.τ S →
    (∀ f ∈ pullback F.X F.π S, HasCoeffsIn (radical S (pullback F.X F.π S)) (p.τ f)) ∧ ∀ m ∈ monomials (pullback F.X F.π) S, ScalesByUnit S p.τ m

structure StabilityProperties : Prop where
  sinv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.StrictlyStabilizesIdeal W J)
  icl_rad : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) ∧ ∀ R ∈ W, ∀ p, IsMember c R p → MapsCoeffsInto p.τ (radicalIdeal J R)
  ops : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W I J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (idealAdd I J) ∧ IsStable c W (idealMul I J) ∧ ∀ n, IsStable c W (idealPow I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (idealAdd I J) ∧ IsStrictlyStable c W (idealMul I J) ∧ ∀ n, IsStrictlyStable c W (idealPow I n))
  pullI : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (pullback V J))
  close : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {V' J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsSeparatedVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' J)
  mem_up : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R R' p}, IsSeparatedVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p
  stab : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsCoherentIdealSheaf V J → ∃ Jst, IsStrictlyStable c V Jst ∧
    (∀ R ∈ V, J R ⊆ Jst R ∧ ∀ l, c.IsPresentationWordAt R l → Jst R = coeffSpan R (expansionOfList l).τ (J R)) ∧
    ∀ R ∈ V, ∀ S (I : Set K), IsLocalSubalgebra S → Dominates S R → (∀ p, IsMember c S p → MapsCoeffsInto p.τ (span S I)) →
      J R ⊆ span S I → Jst R ⊆ span S I
  cl : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {ξ}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → ξ ∈ V → ξ ≠ ⊤ →
    (IsInvariantPoint c ξ ↔ ∃ J, IsStrictlyStable c V J ∧ ∀ R ∈ V, radical R (J R) = SemistableBlowups.closureIdeal ξ R)
  minimal : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J ξ}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsStable c V J → ξ ∈ V → radical ξ (J ξ) = nonunitsIn ξ →
    IsInvariantPoint c ξ
  compl : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {U}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsOpenSubspace U V → U.Nonempty →
    (∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ U → z ∈ U) →
    (∃ J, IsStrictlyStable c V J ∧ F.G.IsHomogeneousIdeal V J ∧ ∀ R ∈ V, radical R (J R) = complementIdeal V U R) ∧ F.G.IsCoveredByHomogeneousCharts U
  unit_gen : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsStable c V J →
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → (1 : K) ∈ J ξ → (1 : K) ∈ J z
  prin_gen : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsStrictlyStable c V J →
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → IsPrincipalAt J ξ → IsPrincipalAt J z
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ V₁ J, IsOpenSubspace V₁ V → IsCoherentIdealSheaf V₁ J → (∀ R ∈ V₁, IsMonomialIdeal (pullback F.X F.π) J R) → IsStrictlyStable c V₁ J

structure GaussPointProperties : Prop where
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ J, IsStable c V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ z ∈ normalizedBlowup V J, ∀ ξ ∈ normalizedBlowup V J, w.HasCenter z → η.HasCenter ξ → ∀ l, c.IsPresentationWordAt z l →
      (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) ∧ IsGenericTranslate (expansionOfList l).τ z ξ
  gen0 : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ →
    ∀ l, c.IsPresentationWordAt z l → (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) ∧ IsGenericTranslate (expansionOfList l).τ z ξ
  inv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → IsInvariantPoint c η.R ∧ c.IsGaussPoint η η ∧
    ∀ ξ ∈ V, η.HasCenter ξ → IsInvariantPoint c ξ
  gaussPointOfAdmissibleBlowup : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ → ξ ∈ spec z ∧
    (HasLogCoordinates (pullback F.X F.π) ξ → HasLogCoordinates (pullback F.X F.π) z) ∧ (IsSemistableAt (pullback F.X F.π) ξ → IsSemistableAt (pullback F.X F.π) z) ∧
    (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ monomials (pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧ ∀ J, IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z
  same : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} {F' : EquivariantVarietyWithBoundary vk K j} {V' : ModelSpace vk K} (c : PresentationChain F V) (c' : PresentationChain F' V'), F.IsAdmissibleBlowup W →
    IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → IsSeparatedVariety V' → IsOver V' V → IsEquivariant c V' → F'.G = F.G → SamePresentations c c' →
    (∀ R ∈ V', (1 : K) ∈ pullback F.X F.π R → R ∈ V) → ∀ w ∈ F.tube V', ∀ η, c'.IsGaussPoint w η ↔ c.IsGaussPoint w η

def LogSubmersiveOfUnitLogJacobian : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (s : PowerSeriesExpansion K)
    (τ : PowerSeriesHom vk K s.σ) (x : ι → K) (ε : ι → Bool) (a : ι → s.σ), IsPoint R → HasLogCoordinates π R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) →
  (∀ f, τ f = s.τ f) → IsDeformationMap τ → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → MapsCoeffsInto τ R → (∀ f ∈ π R, HasCoeffsIn (radical R (π R)) (τ f)) →
  Algebra.trdeg k K = (Fintype.card ι : ℕ) → (∀ i, if ε i then ∃ m ∈ monomials π R, ∃ m' ∈ monomials π R, x i = m / m' else x i ∈ R) →
  IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i)))) →
  LogSubmersive π R s
def LogSubmersiveTaylorSubstitution : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (c : LogCoordinates R (π R))
    (τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)), IsPoint R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) → IsDeformationMap τ₀ → IsLogTranslation c 1 τ₀ →
  ∀ (s : PowerSeriesExpansion K) (τ : PowerSeriesHom vk K s.σ), (∀ f, τ f = s.τ f) → IsDeformationMap τ → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → MapsCoeffsInto τ R → (∀ f ∈ π R, HasCoeffsIn (radical R (π R)) (τ f)) →
  (∃ g, HasCoeffsInWithoutConstant R g ∧ ∀ f, τ f = subst g (τ₀ f)) ∧ CommutesUpToSubstitution R τ τ₀ ∧
  (LogSubmersive π R s → (∃ g, HasCoeffsInWithoutConstant R g ∧ ∀ f, τ₀ f = subst g (τ f)) ∧
    ∀ I : Set K, I ⊆ R → span R I = I → MapsCoeffsInto τ I → I = span R (I ∩ monomials π R))
def ChainLiftsToEquivariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (F' : EquivariantVarietyWithBoundary vk K j) (V' : ModelSpace vk K) (c : PresentationChain F V), F.IsAdmissibleBlowup W →
  IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → IsOpenSubspace V' V' → (V'.Nonempty → IsSeparatedVariety V') → IsOver V' V → IsEquivariant c V' → F'.G = F.G →
  (∀ R ∈ V', ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, (∀ f ∈ pullback F'.X F'.π R, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (pullback F'.X F'.π R)) (p.τ f)) ∧
    pullback F'.X F'.π R ⊆ radical R (pullback F.X F.π R) ∧ (∃ f ∈ pullback F'.X F'.π R, f ≠ 0) ∧
    (IsUnitIn R p.T → HasLogCoordinates (pullback F.X F.π) R ∧ pullback F.X F.π R ⊆ radical R (pullback F'.X F'.π R))) →
  ∃ c' : PresentationChain F' V', c'.tor = c.tor ∧ SamePresentations c c'
def ChainLiftsToBlowup : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ J V', c.IsStableIdeal V J → IsOpenSubspace V' (normalizedBlowup V J) →
  (∀ R ∈ V', ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, IsUnitIn R p.T → HasLogCoordinates (pullback F.X F.π) R) ∧
  ∃ c' : PresentationChain F V', c'.tor = c.tor ∧ SamePresentations c c'
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
