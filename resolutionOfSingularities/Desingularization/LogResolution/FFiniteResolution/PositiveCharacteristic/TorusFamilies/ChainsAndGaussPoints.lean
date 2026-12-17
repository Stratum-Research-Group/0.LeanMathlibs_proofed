import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}
def IsMember (c : PresentationChain F V) (R : Subalgebra k K) (p : LocalPresentation k K) : Prop := p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt R
def IsStable (c : PresentationChain F V) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal W J ∧ F.G.IsHomogeneousIdeal W J ∧ ∀ m ∈ c.M, m.StabilizesIdeal W J
def IsStrictlyStable (c : PresentationChain F V) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal W J ∧ ∀ R ∈ W, ∀ p, IsMember c R p → Preserves p.τ (J R)
def IsEquivariant (c : PresentationChain F V) (W : BirationalSpace k K) : Prop := ∀ R ∈ W, ∀ p, IsMember c R p → Preserves p.τ R
def IsInvariantPoint (c : PresentationChain F V) (ξ : Subalgebra k K) : Prop := ∀ p, IsMember c ξ p → Preserves p.τ (nonUnitsIn ξ)
def complementIdeal (W U : BirationalSpace k K) : IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ U → f ∈ nonUnitsIn R'}
def SameFamiliesAt {F' : TorusVarietyWithBoundary k K j} {V' : BirationalSpace k K} (c : PresentationChain F V) (c' : PresentationChain F' V') : Prop :=
  List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) c.M c'.M
end
variable (k : Type u) [Field k]

structure ChainProperties : Prop where
  at_iff : ∀ {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V) {R p}, IsNormalSeparatedVariety V → R ∈ V →
    (p ∈ m.presentationsAt R ↔ ∃ i, p = m.p i ∧ R ∈ spec (m.A i))
  at_ne : ∀ {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V) {R}, IsNormalSeparatedVariety V → R ∈ V → ∃ p, p ∈ m.presentationsAt R
  at_dom : ∀ {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V) {R S}, IsNormalSeparatedVariety V → R ∈ V → IsLocalSubalgebra S → Dominates S R →
    m.presentationsAt S = m.presentationsAt R
  at_gen : ∀ {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V) {R ξ}, IsNormalSeparatedVariety V → R ∈ V → ξ ∈ spec R → m.presentationsAt R ⊆ m.presentationsAt ξ
  at_rep : ∀ {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V) {R p p'}, IsNormalSeparatedVariety V → R ∈ V → p ∈ m.presentationsAt R → p' ∈ m.presentationsAt R →
    p.T = p'.T ∧ ∃ c, IsReparametrization R c ∧ ∀ f, p'.τ f = subst c (p.τ f)
  T_eq : ∀ {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V) (i l : m.ι), (m.p i).T = (m.p l).T ∧ (m.p i).N = (m.p l).N
  mapsCoeffsInto_of_isMember : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R p}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → R ∈ V → IsMember c R p →
    Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw
  word_ex : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R}, IsNormalSeparatedVariety V → R ∈ V → ∃ l, c.IsPresentationWordAt R l
  word_ok : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R l}, R ∈ V → c.IsPresentationWordAt R l → (∀ p ∈ l, IsMember c R p) ∧ IsAdmissibleWord R c.blk l ∧
    c.tor ∈ l ∧ ∀ m ∈ c.M, ∃ p ∈ l, p ∈ m.presentationsAt R
  word_with : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R p}, IsNormalSeparatedVariety V → R ∈ V → IsMember c R p → ∃ l, c.IsPresentationWordAt R l ∧ p ∈ l
  wordAt_eq : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R S l l'}, IsNormalSeparatedVariety V → R ∈ V → R ≤ S → (∀ p ∈ l, Preserves p.τ S) →
    (∀ p ∈ l', Preserves p.τ S) → c.IsPresentationWordAt R l → c.IsPresentationWordAt R l' → ∀ I, coeffSpan S (wordExpansion l).τ I = coeffSpan S (wordExpansion l').τ I
  keeps_rep : ∀ {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V) {R S p p'} {I : Set K}, IsNormalSeparatedVariety V → R ∈ V → R ≤ S →
    p ∈ m.presentationsAt R → p' ∈ m.presentationsAt R → (Preserves p.τ (spanIn S I) → Preserves p'.τ (spanIn S I)) ∧
    ∀ f, HasCoeffsIn (spanIn S I) (p.τ f) → HasCoeffsIn (spanIn S I) (p'.τ f)
  pi : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → IsStable c V (pullback F.X F.π) ∧ ∀ R ∈ V, ∀ p, IsMember c R p →
    (∀ f ∈ pullback F.X F.π R, HasCoeffsIn (radicalIn R (pullback F.X F.π R)) (p.τ f)) ∧ ∀ m ∈ monomials (pullback F.X F.π) R, IsUnitMultiple R p.τ m
  isEquivariant_and_blowup_of_isStable : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsStable c V J → IsEquivariant c V ∧ IsEquivariant c (normalizedBlowup V J)
  mono_eqv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ S, IsPoint S → (∃ R ∈ V, Dominates S R) → ∀ p, IsMember c S p → Preserves p.τ S →
    (∀ f ∈ pullback F.X F.π S, HasCoeffsIn (radicalIn S (pullback F.X F.π S)) (p.τ f)) ∧ ∀ m ∈ monomials (pullback F.X F.π) S, IsUnitMultiple S p.τ m

structure StabilityProperties : Prop where
  sinv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.StrictlyStabilizesIdeal W J)
  icl_rad : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable c W (radicalIdeal J)
  ops : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W I J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (addIdeal I J) ∧ IsStable c W (mulIdeal I J) ∧ ∀ n, IsStable c W (powIdeal I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (addIdeal I J) ∧ IsStrictlyStable c W (mulIdeal I J) ∧ ∀ n, IsStrictlyStable c W (powIdeal I n))
  pullI : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → LiesOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (pullback V J))
  close : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {V' J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (extendFromOpen V' J)
  mem_up : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R R' p}, IsNormalSeparatedVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p
  stab : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsCoherentIdeal V J → ∃ Jst, IsStrictlyStable c V Jst ∧
    (∀ R ∈ V, J R ⊆ Jst R ∧ ∀ l, c.IsPresentationWordAt R l → Jst R = coeffSpan R (wordExpansion l).τ (J R)) ∧
    ∀ R ∈ V, ∀ S (I : Set K), IsLocalSubalgebra S → Dominates S R → (∀ p, IsMember c S p → Preserves p.τ (spanIn S I)) →
      J R ⊆ spanIn S I → Jst R ⊆ spanIn S I
  cl : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {ξ}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → ξ ∈ V → ξ ≠ ⊤ → (IsInvariantPoint c ξ ↔ IsStrictlyStable c V (GaussPointCharts.closureIdeal ξ))
  minimal : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J ξ}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsStable c V J → ξ ∈ V → radicalIn ξ (J ξ) = nonUnitsIn ξ →
    IsInvariantPoint c ξ
  compl : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {U}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsOpenIn U V → U.Nonempty →
    (∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ U → z ∈ U) → IsStrictlyStable c V (complementIdeal V U) ∧ F.G.IsCoveredByGradedCharts U
  unit_gen : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsStable c V J →
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → (1 : K) ∈ J ξ → (1 : K) ∈ J z
  prin_gen : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsStrictlyStable c V J →
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → IsPrincipalAt J ξ → IsPrincipalAt J z
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ V₁ J, IsOpenIn V₁ V → IsCoherentIdeal V₁ J → (∀ R ∈ V₁, IsMonomialIdeal (pullback F.X F.π) J R) → IsStrictlyStable c V₁ J

structure GaussPointProperties : Prop where
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ J, IsStable c V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ z ∈ normalizedBlowup V J, ∀ ξ ∈ normalizedBlowup V J, w.HasCenterOn z → η.HasCenterOn ξ → ∀ l, c.IsPresentationWordAt z l →
      (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ
  gen0 : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenterOn z → η.HasCenterOn ξ →
    ∀ l, c.IsPresentationWordAt z l → (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ
  inv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → IsInvariantPoint c η.R ∧ c.IsGaussPoint η η ∧
    ∀ ξ ∈ V, η.HasCenterOn ξ → IsInvariantPoint c ξ
  gaussPointOfNormalizedBlowup : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenterOn z → η.HasCenterOn ξ → ξ ∈ spec z ∧
    (IsLogRegular (pullback F.X F.π) ξ → IsLogRegular (pullback F.X F.π) z) ∧ (IsSimpleNormalCrossingsAt (pullback F.X F.π) ξ → IsSimpleNormalCrossingsAt (pullback F.X F.π) z) ∧
    (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ monomials (pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧ ∀ J, IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z
  same : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} {F' : TorusVarietyWithBoundary k K j} {V' : BirationalSpace k K} (c : PresentationChain F V) (c' : PresentationChain F' V'), F.IsNormalizedBlowup W →
    IsOpenIn V W → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety V' → LiesOver V' V → IsEquivariant c V' → F'.G = F.G → SameFamiliesAt c c' →
    (∀ R ∈ V', (1 : K) ∈ pullback F.X F.π R → R ∈ V) → ∀ w ∈ F.tube V', ∀ η, c'.IsGaussPoint w η ↔ c.IsGaussPoint w η

def LogSubmersiveOfLogJacobianUnit : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] (π : IdealSheaf k K) (R : Subalgebra k K) (s : SeriesExpansion K)
    (τ : PowerSeriesHom k K s.σ) (x : ι → K) (ε : ι → Bool) (a : ι → s.σ), IsPoint R → IsLogRegular π R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) →
  (∀ f, τ f = s.τ f) → IsConstantCoeffSection τ → Preserves τ R → (∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) →
  HasPDegree (ringExpChar K) K (Fintype.card ι) → (∀ i, if ε i then ∃ m ∈ monomials π R, ∃ m' ∈ monomials π R, x i = m / m' else x i ∈ R) →
  IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i)))) →
  IsLogSubmersive π R s
def TaylorSubstitutionOfLogSubmersive : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K) (c : LogCoordinates R (π R))
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)), IsPoint R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) → IsConstantCoeffSection τ₀ → IsLogTaylorTranslation c 1 τ₀ →
  ∀ (s : SeriesExpansion K) (τ : PowerSeriesHom k K s.σ), (∀ f, τ f = s.τ f) → IsConstantCoeffSection τ → Preserves τ R → (∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) →
  (∃ g, HasZeroConstantCoeffIn R g ∧ ∀ f, τ f = subst g (τ₀ f)) ∧ SeriesCommute R τ τ₀ ∧
  (IsLogSubmersive π R s → (∃ g, HasZeroConstantCoeffIn R g ∧ ∀ f, τ₀ f = subst g (τ f)) ∧
    ∀ I : Set K, I ⊆ R → spanIn R I = I → Preserves τ I → I = spanIn R (I ∩ monomials π R))
def ChainLiftsToEquivariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (F' : TorusVarietyWithBoundary k K j) (V' : BirationalSpace k K) (c : PresentationChain F V), F.IsNormalizedBlowup W →
  IsOpenIn V W → F.G.IsCoveredByGradedCharts V → IsOpenIn V' V' → (V'.Nonempty → IsNormalSeparatedVariety V') → LiesOver V' V → IsEquivariant c V' → F'.G = F.G →
  (∀ R ∈ V', ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, (∀ f ∈ pullback F'.X F'.π R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback F'.X F'.π R)) (p.τ f)) ∧
    pullback F'.X F'.π R ⊆ radicalIn R (pullback F.X F.π R) ∧ (∃ f ∈ pullback F'.X F'.π R, f ≠ 0) ∧
    (IsUnitIn R p.T → IsLogRegular (pullback F.X F.π) R ∧ pullback F.X F.π R ⊆ radicalIn R (pullback F'.X F'.π R) ∧
      ∀ R₀ ∈ V, Dominates R R₀ → IsMonomialLocalizationOver (pullback F.X F.π) R₀ R)) →
  ∃ c' : PresentationChain F' V', c'.tor = c.tor ∧ SameFamiliesAt c c'
def ChainLiftsToBlowup : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ J V', c.IsStableIdeal V J → IsOpenIn V' (normalizedBlowup V J) →
  (∀ R ∈ V', ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, IsUnitIn R p.T → IsLogRegular (pullback F.X F.π) R) ∧
  ∃ c' : PresentationChain F V', c'.tor = c.tor ∧ SameFamiliesAt c c'
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
