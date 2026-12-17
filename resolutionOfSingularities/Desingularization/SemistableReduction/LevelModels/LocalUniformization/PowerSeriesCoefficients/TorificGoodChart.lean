import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallDescentConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
abbrev ExponentLattice (r c : ℕ) : Type := (Fin r → ℤ) × (Fin c → ℤ) × ℤ
def extendedExponentMonoid {k : Type u} [Field k] {r : ℕ} (Q : Set (k × (Fin r → ℤ))) (c : ℕ) : Set (k × ExponentLattice r c) :=
  {x | x.1 ≠ 0 ∧ (x.1, x.2.1) ∈ Q ∧ ∀ j, 0 ≤ x.2.2.1 j}
def torificChartMonoid {k : Type u} [Field k] (vk : Valuation k NNReal) {r c M : ℕ} (Q : Set (k × (Fin r → ℤ))) (wt : ExponentLattice r c →+ ℤ)
    (g : Fin M → k × ExponentLattice r c) : Set (k × ExponentLattice r c) :=
  {x | ∃ n : ℕ, 0 < n ∧ ∃ (S : Finset (k × ExponentLattice r c)) (e : k × ExponentLattice r c → ℕ) (u : k), u ≠ 0 ∧ vk u ≤ 1 ∧
    (∀ s ∈ S, s ∈ extendedExponentMonoid Q c ∨ ∃ l : Fin M, ∃ m ∈ extendedExponentMonoid Q c, wt m.2 = (l : ℕ) ∧ s = (m.1 / (g l).1, m.2 - (g l).2)) ∧
    x.1 ^ n = u * ∏ s ∈ S, s.1 ^ e s ∧ n • x.2 = ∑ s ∈ S, e s • s.2}
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def term {Λ : Type} (χ : Λ → K) (x : k × Λ) : K := algebraMap k K x.1 * χ x.2
def monomialSubalgebra {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {Λ : Type} (χ : Λ → K) (Q : Set (k × Λ)) {d : ℕ} (W : Fin d → K) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer ((fun x : k × Λ => algebraMap k K x.1 * χ x.2) '' Q ∪ Set.range W)
def IsIndependentCharacterSystem {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {Λ : Type} [AddCommGroup Λ] (χ : Λ → K) {d : ℕ} (W : Fin d → K) : Prop :=
  χ 0 = 1 ∧ (∀ x y, χ (x + y) = χ x * χ y) ∧
  LinearIndependent k fun t : Λ × (Fin d →₀ ℕ) => χ t.1 * t.2.prod fun i n => W i ^ n
def IsUnramifiedOver (P A : Subalgebra vk.integer K) : Prop := ∃ h : P ≤ A, (Subalgebra.inclusion h).toRingHom.FormallyUnramified
structure HomogeneousLogCoordinates (i : K →ₐ[k] K') (μ : K') (M : ℕ) (g : K) (R' : Subalgebra vk.integer K') where
  (r c d : ℕ)
  m : ℕ
  t : Fin m → Fin r → kˣ
  a₀ : k × (Fin r → ℤ)
  wt : ExponentLattice r c →+ ℤ
  q : ℤ
  m₁ : k × ExponentLattice r c
  χ : ExponentLattice r c → K'
  W : Fin d → K
  vert : 0 < m
  a0_mem : a₀ ∈ GlobalPrincipalization.polytopeMonoid vk t ∧ a₀.1 ≠ 0
  hq : q * wt (0, 0, 1) = M
  hm : m₁ ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c ∧ m₁.2.2.1 = 0 ∧ wt m₁.2 = 1
  char : IsIndependentCharacterSystem vk χ fun l => i (W l)
  hwt : ∀ x, HasWeight i μ (wt x) (χ x)
  mem : ∀ x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c, term χ x ∈ R'
  nonU : ∀ x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c, wt x.2 = 0 → (x.1⁻¹, -x.2) ∉ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c → ¬ IsUnitIn R' (term χ x)
  span : ∀ l, ∀ f ∈ R', HasWeight i μ l f → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((R'.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer))
    {h | ∃ x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c, wt x.2 = l ∧ h = term χ x}
  maxl : ∀ f ∈ nonunitsIn (R'.comap (i.restrictScalars vk.integer)), i f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((R'.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer))
    {h | ∃ x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c, wt x.2 = 0 ∧ (x.1⁻¹, -x.2) ∉ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c ∧ h = term χ x}
  res : IsResidueTranscendenceBasis (R'.comap (i.restrictScalars vk.integer)) W
  sep : ∀ f ∈ R'.comap (i.restrictScalars vk.integer), ∃ p : MvPolynomial (Option (Fin d)) k, (∀ n, vk (p.coeff n) ≤ 1) ∧
    MvPolynomial.aeval (fun o => Option.elim o f W) p ∈ nonunitsIn (R'.comap (i.restrictScalars vk.integer)) ∧
    IsUnitIn (R'.comap (i.restrictScalars vk.integer)) (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none p))
  dim : Algebra.trdeg k K = (r + c + d : ℕ)
  bdry : radical R' {i g} = radical R' {term χ (a₀.1, a₀.2, 0, 0)}
def HomogeneousLogCoordinates.vertexMonoid {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'} (D : HomogeneousLogCoordinates i μ M g R') : Set (k × (Fin D.r → ℤ)) :=
  GlobalPrincipalization.polytopeMonoid vk D.t
structure InvariantChartSetting (i : K →ₐ[k] K') (μ : K') (E : Subalgebra vk.integer K') (M : ℕ) (c g : K) : Prop where
  tr : Transcendental i.fieldRange μ
  top : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤
  pos : 0 < M
  chart : GlobalPrincipalization.IsAffineChart E
  inv : IsWeightInvariant i μ E
  unit : IsUnitIn E (μ ^ M * i c)
  g_mem : i g ∈ E
  g_ne : g ≠ 0
  mu : μ ∈ E ∧ i g ∈ radical E {μ}
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
def ExistsHomogeneousLogCoordinates : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra vk.integer K') (M : ℕ) (c g : K), InvariantChartSetting i μ E M c g → ∀ R' ∈ spec E, HasLogCoordinates (principalIdeal (i g)) R' →
  (∃ a : k, a ≠ 0 ∧ vk a < 1 ∧ algebraMap k K' a ∈ nonunitsIn R') →
  Nonempty (HomogeneousLogCoordinates i μ M g R')
def ExistsInvariantUnramifiedChart : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra vk.integer K') (M : ℕ) (c g : K), InvariantChartSetting i μ E M c g → ∀ R' ∈ spec E, ∀ D : HomogeneousLogCoordinates i μ M g R',
  ∃ (A₀ : Subalgebra vk.integer K) (χ₀ : D.wt.ker → K), (∀ x, i (χ₀ x) = D.χ x) ∧ GlobalPrincipalization.IsAffineChart A₀ ∧ R'.comap (i.restrictScalars vk.integer) ∈ spec A₀ ∧
    IsUnramifiedOver (monomialSubalgebra vk χ₀ {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.W) A₀ ∧
    R' ∈ spec (Algebra.adjoin vk.integer (i '' (A₀ : Set K) ∪ term D.χ '' extendedExponentMonoid D.vertexMonoid D.c))
def GoodOfTorificBlowup : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra vk.integer K') (M : ℕ) (c g : K), InvariantChartSetting i μ E M c g → ∀ R' ∈ spec E, HasLogCoordinates (principalIdeal (i g)) R' →
  ∀ R'' ∈ normalizedBlowup {R'} (torificIdeal i μ M), HasLogCoordinates (principalIdeal (i g)) R'' ∧ HasLogCoordinates (principalIdeal g) (R''.comap (i.restrictScalars vk.integer))
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
