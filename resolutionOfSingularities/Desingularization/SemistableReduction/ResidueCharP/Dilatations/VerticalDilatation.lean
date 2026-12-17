import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModel
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def levelIntegerToInteger {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : L.valuation.integer →+* g.vE.integer where
  toFun c := ⟨((c : L.E) : g.Eb), c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

structure IsResidueMap {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) {K' : Type u} [Field K'] [Algebra kk K']
    (ρ : ξ →+* K') : Prop where
  surj : Function.Surjective ρ
  ker : ∀ f : ξ, ρ f = 0 ↔ (f : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ
  compat : ∀ c : L.valuation.integer, ρ (algebraMap L.valuation.integer ξ c) = algebraMap kk K' (g.ρ (levelIntegerToInteger L.toDiscreteSubfieldOver c))

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']

def imageSubalgebra (ρ : ξ →+* K') (R : Subalgebra L.valuation.integer L.FormField) : Subalgebra kk K' := Algebra.adjoin kk {z | ∃ f : ξ, (f : L.FormField) ∈ R ∧ ρ f = z}

def imageSet (ρ : ξ →+* K') (S : Set L.FormField) : Set K' := {z | ∃ f : ξ, (f : L.FormField) ∈ S ∧ ρ f = z}

def LiesOverLevelPoint (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') (R' : Subalgebra kk K') (R : Subalgebra L.valuation.integer L.FormField) : Prop :=
  R ∈ Y ∧ R ≤ ξ ∧ Desingularization.LogRegularModels.Dominates R' (imageSubalgebra ρ R)

def normalizedResidueSpace (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') : Desingularization.LogRegularModels.Model kk K' :=
  {R' | ∃ R, LiesOverLevelPoint Y ρ R' R ∧ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ R))}

def residueIdeal (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Desingularization.LogRegularModels.IdealSheaf kk K' :=
  fun R' => Desingularization.LogRegularModels.spanIn R' {z | ∃ R, LiesOverLevelPoint Y ρ R' R ∧ z ∈ imageSet ρ (J R)}

def preimageIdeal (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') (J' : Desingularization.LogRegularModels.IdealSheaf kk K') : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField :=
  fun R => {f | f ∈ R ∧ ∀ h : f ∈ ξ, ∀ R' ∈ normalizedResidueSpace Y ρ, LiesOverLevelPoint Y ρ R' R → ρ ⟨f, h⟩ ∈ J' R'}

def InducesReducedPresentation (ρ : ξ →+* K') (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K') : Prop :=
  ∃ h : p.N = p'.N, (∀ a, p'.ε (Fin.cast h a) = p.ε a) ∧ (∃ t : ξ, L.incl (t : L.FormField) = p.T ∧ p'.T = ρ t) ∧
    ∀ (f : ξ) (d : Fin p.N →₀ ℕ), ∃ c : ξ, L.incl (c : L.FormField) = coeff d (p.τ (L.incl (f : L.FormField))) ∧
      coeff (d.mapDomain (Fin.cast h)) (p'.τ (ρ f)) = ρ c
end

def ExistsResidueMap (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ → IsInClosedFiber L ξ →
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra kk K') (ρ : ξ →+* K'), IsResidueMap L ξ ρ

def MaximalIdealMonomial {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) : Prop :=
  IsInClosedFiber L ξ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ ∩ monomialsAtPoint L ξ)

def IsCut {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (ξ R : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ∀ x ∈ monomialsAtPoint L R, ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x → x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ

structure IsGoodLocus (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) : Prop where
  op : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace G (L.formSpace A.variety)
  one : ∀ S ∈ G, (1 : L.FormField) ∈ 𝔰 S
  lg : ∀ S ∈ G, IsLogChartPoint L G S
  hor : ∀ S ∈ L.formSpace A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → S ∈ G
  good : ∀ S ∈ G, IsInClosedFiber L S → ∃ R₀ ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R₀ ∧ IsPointDefinedOverForm L R₀ ∧ L.restrictSubalgebra R₀ = S

def RadiusNotUnitOnBoundary (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField) (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop :=
  ∀ R ∈ Y, R ≤ ξ → (1 : L.FormField) ∉ φ R → ∀ m ∈ A.c.M, ∀ i, L.restrictSubalgebra (m.A i) ≤ R → ∀ t : L.FormField, L.incl t = (m.p i).T → ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R t

structure VerticalSetting (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField)
    (ξ : Subalgebra L.valuation.integer L.FormField) (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop where
  ok : IsAdmissibleLevel A L
  mod : DefinesLevelModel A L 𝔰
  gok : IsGoodLocus A L 𝔰 G
  op : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y (levelModel A L 𝔰)
  inv : IsCoveredByGradedCharts A L Y
  memY : ξ ∈ Y
  memG : ξ ∈ G
  str : MaximalIdealMonomial L ξ
  cl : IsStrictlyStable A L Y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ)
  phiI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y φ
  phiP : ∀ R ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt φ R
  phiS : IsStrictlyStable A L Y φ
  phiN : ContainsUniformizerPow L Y φ
  unit : (1 : L.FormField) ∈ φ ξ
  mem_good_and_cut_of_one_mem_boundary : ∀ R ∈ Y, R ≤ ξ → (1 : L.FormField) ∈ φ R → R ∈ G ∧ IsCut L ξ R
  radius_not_isUnit_on_boundary : RadiusNotUnitOnBoundary A L Y ξ φ

def CarriersHaveLevelForms (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) : Prop :=
  ∀ m ∈ A.c.M, ∀ i, ∃ p' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation L.valuation L.FormField, (∃ h : p'.N = (m.p i).N, L.incl p'.T = (m.p i).T ∧ (∀ a, p'.ε a = (m.p i).ε (Fin.cast h a)) ∧
    ∀ (f : L.FormField) (d : Fin p'.N →₀ ℕ),
      L.incl (coeff d (p'.τ f)) = coeff (d.mapDomain (Fin.cast h)) ((m.p i).τ (L.incl f))) ∧ p'.IsAlgebraicOn (L.restrictSubalgebra (m.A i))

def EventuallyCarriersHaveLevelForms (g : RankOneBase kk) : Prop := ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, EventuallyLarge fun L : FunctionFieldForm g A.K => CarriersHaveLevelForms A L

structure IsVerticalRestriction (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) {ξ : Subalgebra L.valuation.integer L.FormField} (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField)
    {K' : Type u} [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X) : Prop where
  X_eq : F'.X = normalizedResidueSpace Y ρ
  π_eq : ∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R'
  tor : InducesReducedPresentation ρ A.c.tor c'.tor
  down : ∀ R' R, R' ∈ F'.X → LiesOverLevelPoint Y ρ R' R → ∀ p, IsPresentationAt A L R p →
    ∃ q', (q' = c'.tor ∨ ∃ m' ∈ c'.M, q' ∈ m'.presentationsAt R') ∧ InducesReducedPresentation ρ p q'
  up : ∀ R' ∈ F'.X, ∀ m' ∈ c'.M, ∀ q' ∈ m'.presentationsAt R', ∃ R p, LiesOverLevelPoint Y ρ R' R ∧ IsPresentationAt A L R p ∧ InducesReducedPresentation ρ p q'

def VerticalRestrictionExists [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), VerticalSetting A L 𝔰 G Y ξ φ → CarriersHaveLevelForms A L → IsResidueMap L ξ ρ →
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X), Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' ∧ IsVerticalRestriction A L Y φ ρ F' c'

section
variable {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)

def IsVerticalHeightOneLocalization (ξ ν : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ξ ≤ ν ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf ξ ν ∧ IsInClosedFiber L ν ∧ IsDiscreteValuationRing ν

def monomialMultipleIdeal (ξ : Subalgebra L.valuation.integer L.FormField) (x : L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField :=
  fun S => {f | f ∈ S ∧ ∀ ν, IsVerticalHeightOneLocalization L ξ ν → S ≤ ν → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ν {x}}

variable {L} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']

def deltaGenerators (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') (x : L.FormField) (R' : Subalgebra kk K') : Set K' :=
  {z | ∃ R, LiesOverLevelPoint Y ρ R' R ∧ ∃ h ∈ monomialMultipleIdeal L ξ x R, ∃ hm : h / x ∈ ξ, ρ ⟨h / x, hm⟩ = z}

def deltaInvProdIdeal (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') (x : L.FormField) : Desingularization.LogRegularModels.IdealSheaf kk K' :=
  fun R' => Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal R' (deltaGenerators Y ρ x R')

def deltaProdIdeal (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') (𝒬 : List L.FormField) : Desingularization.LogRegularModels.IdealSheaf kk K' :=
  (𝒬.map (deltaInvProdIdeal Y ρ)).foldr Desingularization.SemistableReduction.BallPresentations.mulIdeal Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal
end

def MonomialIdealsCoherentStable (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∀ x ∈ monomialsAtPoint L ξ,
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y (monomialMultipleIdeal L ξ x) ∧ ContainsUniformizerPow L Y (monomialMultipleIdeal L ξ x) ∧ IsStrictlyStable A L Y (monomialMultipleIdeal L ξ x) ∧ (∀ S ∈ Y, IsLogChartPoint L Y S → IsMonomialAt L (monomialMultipleIdeal L ξ x) S) ∧
      (¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ x → ∀ S ∈ Y, monomialMultipleIdeal L ξ x S ⊆ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ S)

def DeltaIdealStable [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X)
    (𝒬 : List L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' → (∀ x ∈ 𝒬, x ∈ monomialsAtPoint L ξ) → c'.IsStable F'.X (deltaProdIdeal Y ρ 𝒬)

structure PrincipalStableEnlargement (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (φ σ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop where
  idl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y σ
  pr : ∀ R ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt σ R
  sst : IsStrictlyStable A L Y σ
  le : ∀ R ∈ Y, φ R ⊆ σ R
  lg : ∀ R ∈ Y, (1 : L.FormField) ∉ σ R → IsLogChartPoint L Y R

def VerticalResolutionHypotheses [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ σ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X)
    (𝒬 : List L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → PrincipalStableEnlargement A L Y φ σ → IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' → (∀ x ∈ 𝒬, x ∈ monomialsAtPoint L ξ) →
    c'.IsStable F'.X (residueIdeal Y ρ σ) ∧ (∀ R' ∈ F'.X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (residueIdeal Y ρ σ) R') ∧
      ∀ R' ∈ F'.X, (1 : K') ∉ residueIdeal Y ρ σ R' → Desingularization.LogRegularModels.IsLogRegular F'.π R' ∧ Desingularization.LogRegularModels.IsMonomialIdeal F'.π (deltaProdIdeal Y ρ 𝒬) R'

def ExistsStableIdealSncMonomial (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk) (J σ : Desingularization.LogRegularModels.IdealSheaf kk B.K), B.ExistsIdealSeeingOnRegion → B.IsStable J → Desingularization.SemistableReduction.SingularLocusIdeals.IsStablePrincipal B σ →
    (∀ R ∈ B.space, (1 : B.K) ∉ σ R → Desingularization.LogRegularModels.IsLogRegular B.F.π R ∧ Desingularization.LogRegularModels.IsMonomialIdeal B.F.π J R) →
    ∃ a, B.IsStable a ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.uniformizerIdeal R ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space J) R) ∧
      ∀ R ∈ B.space, σ R ⊆ B.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal B.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R

structure IsVerticalDilatationIdeal (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ σ J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop where
  idl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y J
  sst : IsStrictlyStable A L Y J
  pow : ContainsUniformizerPow L Y J
  one : ∀ R ∈ Y, (1 : L.FormField) ∈ φ R → (1 : L.FormField) ∈ J R
  lg : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Y J, R' ≤ ξ → IsLogChartPoint L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Y J) R'
  mono : ∀ R ∈ Y, IsLogChartPoint L Y R → σ R ⊆ φ R → IsMonomialAt L J R

def VerticalDilatation [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ σ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → PrincipalStableEnlargement A L Y φ σ → ∃ 𝒬 : List L.FormField, (∀ x ∈ 𝒬, x ∈ monomialsAtPoint L ξ) ∧
    ∀ (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X) (a : Desingularization.LogRegularModels.IdealSheaf kk K'),
      IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' → Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' → c'.IsStable F'.X a →
      (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback F'.X (deltaProdIdeal Y ρ 𝒬)) T) →
      (∀ R' ∈ F'.X, residueIdeal Y ρ σ R' ⊆ F'.π R' → Desingularization.LogRegularModels.IsMonomialIdeal F'.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R') →
      ∃ J, IsVerticalDilatationIdeal A L Y ξ φ σ J

def VerticalResolutionLemma (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ σ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → CarriersHaveLevelForms A L → PrincipalStableEnlargement A L Y φ σ → ∃ J, IsVerticalDilatationIdeal A L Y ξ φ σ J

def LevelPointsAreLocal (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (X' Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y X' → ∀ S ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S

theorem verticalResolutionLemma_of_restriction_of_dilatation [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hl : LevelPointsAreLocal g) (hK : ExistsResidueMap g) (hVerticalRestrictionExists : VerticalRestrictionExists g) (hDS : DeltaIdealStable g) (hP : VerticalResolutionHypotheses g)
    (hA : Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk) (hE : ExistsStableIdealSncMonomial kk) (hD : VerticalDilatation g) : VerticalResolutionLemma g := by
  intro A L 𝔰 G Y ξ φ σ h hc hσ
  obtain ⟨K', _, _, ρ, hρ⟩ := hK A.K L ξ (hl A.K L _ Y h.op ξ h.memY) h.str.1
  obtain ⟨𝒬, h𝒬, hD'⟩ := hD A L 𝔰 G Y ξ φ σ h hσ
  obtain ⟨F', c', pp, hres⟩ := hVerticalRestrictionExists A L 𝔰 G Y ξ φ K' ρ h hc hρ
  obtain ⟨hs, hp, hg⟩ := hP A L 𝔰 G Y ξ φ σ K' ρ F' c' 𝒬 h hσ hρ hres h𝒬
  have hJ' := hDS A L 𝔰 G Y ξ φ K' ρ F' c' 𝒬 h hρ hres h𝒬
  let T : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk := ⟨K', A.j, F', c', pp⟩
  obtain ⟨a, ha, hsnc, hmono⟩ := hE T (deltaProdIdeal Y ρ 𝒬) (residueIdeal Y ρ σ) (hA T.effectiveDim T le_rfl) hJ' ⟨hs, hp⟩ hg
  exact hD' K' ρ F' c' a hρ hres pp ha hsnc hmono

def SaturationIsPolytopeMonoid (g : RankOneBase kk) : Prop :=
  ∀ (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B) (r : ℕ) (M : AddSubmonoid (ℤ × (Fin r → ℤ))), M.FG → ((1 : ℤ), (0 : Fin r → ℤ)) ∈ M →
    (∀ q : ℤ × (Fin r → ℤ), ∃ n : ℕ, q + n • ((1 : ℤ), (0 : Fin r → ℤ)) ∈ M) →
    (∀ n : ℕ, 0 < n → n • ((-1 : ℤ), (0 : Fin r → ℤ)) ∉ M) →
    ∃ (m : ℕ) (t : Fin m → Fin r → g.Ebˣ), 0 < m ∧ ∀ (u : L.E) (k : ℤ) (a : Fin r → ℤ), L.valuation u = 1 →
      ((u * L.subfieldUniformizer ^ k, a) ∈ polytopeMonoid L t ↔ ∃ n : ℕ, 0 < n ∧ n • (k, a) ∈ M)

end Desingularization.SemistableReduction.LevelIdeals
