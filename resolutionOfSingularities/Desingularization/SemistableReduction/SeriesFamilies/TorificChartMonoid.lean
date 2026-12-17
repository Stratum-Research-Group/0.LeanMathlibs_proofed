import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.MuGradingWall
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
abbrev ExponentLattice (r c : ℕ) : Type := (Fin r → ℤ) × (Fin c → ℤ) × ℤ
def augmentedMonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) : Set (ExponentLattice r c) := {x | x.1 ∈ Q ∧ ∀ j, 0 ≤ x.2.1 j}
def IsSaturated {Λ : Type} [AddCommGroup Λ] (Q : AddSubmonoid Λ) : Prop := ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q
def IsSplitWithOrderUnit {Λ : Type} [AddCommGroup Λ] (Q' : Set Λ) (a₀ : Λ) : Prop :=
  ∃ (r f : ℕ) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (Q'' : AddSubmonoid (Fin r → ℤ)), Q''.FG ∧ IsSaturated Q'' ∧
    AddSubgroup.closure (Q'' : Set (Fin r → ℤ)) = ⊤ ∧ (∀ x, x ∈ Q' ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j) ∧
    (ψ a₀).2 = 0 ∧ (ψ a₀).1 ∈ Q'' ∧ ∀ a ∈ Q'', ∃ n : ℕ, n • (ψ a₀).1 - a ∈ Q''
def torificChartMonoid {r c M : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) : Set (ExponentLattice r c) :=
  {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ AddSubmonoid.closure (augmentedMonoid Q c ∪ {z | ∃ l : Fin M, ∃ m ∈ augmentedMonoid Q c, wt m = (l : ℕ) ∧ z = m - g l})}
def TorificationLatticeSplits : Prop := ∀ (r c M : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (a₀ : Fin r → ℤ) (wt : ExponentLattice r c →+ ℤ) (q : ℤ)
    (m₁ : ExponentLattice r c), Q.FG → IsSaturated Q → AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ → a₀ ∈ Q →
  (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) → 0 < M → q * wt (0, 0, 1) = M → m₁ ∈ augmentedMonoid Q c → m₁.2.1 = 0 → wt m₁ = 1 →
  (∃ a : wt.ker, IsSplitWithOrderUnit {x : wt.ker | (x : ExponentLattice r c) ∈ augmentedMonoid Q c} a) ∧
  (∀ l : ℤ, ∃ S : Set (ExponentLattice r c), S.Finite ∧ (∀ s ∈ S, s ∈ augmentedMonoid Q c ∧ wt s = l) ∧
    ∀ m ∈ augmentedMonoid Q c, wt m = l → ∃ s ∈ S, m - s ∈ augmentedMonoid Q c) ∧
  ∀ g : Fin M → ExponentLattice r c, (∀ l, g l ∈ augmentedMonoid Q c ∧ wt (g l) = (l : ℕ)) →
    IsSplitWithOrderUnit (torificChartMonoid Q wt g) (a₀, 0, 0) ∧ ∀ a : wt.ker, (a : ExponentLattice r c) = (M • a₀, 0, -(q * wt (a₀, 0, 0))) →
      IsSplitWithOrderUnit {x : wt.ker | (x : ExponentLattice r c) ∈ torificChartMonoid Q wt g} a
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def monoidSubalgebra (k : Type u) [Field k] [Algebra k K] {Λ : Type} (χ : Λ → K) (Q : Set Λ) {d : ℕ} (W : Fin d → K) : Subalgebra k K :=
  Algebra.adjoin k (χ '' Q ∪ Set.range W)
def IsCharacterSystem (k : Type u) [Field k] [Algebra k K] {Λ : Type} [AddCommGroup Λ] (χ : Λ → K) {d : ℕ} (W : Fin d → K) : Prop :=
  χ 0 = 1 ∧ (∀ x y, χ (x + y) = χ x * χ y) ∧
  LinearIndependent k fun t : Λ × (Fin d →₀ ℕ) => χ t.1 * t.2.prod fun i n => W i ^ n
def IsFormallyUnramifiedInclusion (P A : Subalgebra k K) : Prop := ∃ h : P ≤ A, (Subalgebra.inclusion h).toRingHom.FormallyUnramified
structure HomogeneousLogCoordinates (i : K →ₐ[k] K') (μ : K') (M : ℕ) (g : K) (R' : Subalgebra k K') where
  (r c d : ℕ)
  Q : AddSubmonoid (Fin r → ℤ)
  a₀ : Fin r → ℤ
  wt : ExponentLattice r c →+ ℤ
  q : ℤ
  m₁ : ExponentLattice r c
  χ : ExponentLattice r c → K'
  W : Fin d → K
  fg : Q.FG
  sat : IsSaturated Q
  gen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤
  a0_mem : a₀ ∈ Q
  unit : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q
  hq : q * wt (0, 0, 1) = M
  hm : m₁ ∈ augmentedMonoid Q c ∧ m₁.2.1 = 0 ∧ wt m₁ = 1
  char : IsCharacterSystem k χ fun l => i (W l)
  hwt : ∀ x, HasMuWeight i μ (wt x) (χ x)
  mem : ∀ x ∈ augmentedMonoid Q c, χ x ∈ R'
  nonU : ∀ x ∈ augmentedMonoid Q c, wt x = 0 → x ≠ 0 → ¬ Desingularization.LogRegularModels.IsUnitIn R' (χ x)
  span : ∀ l, ∀ f ∈ R', HasMuWeight i μ l f → f ∈ Desingularization.LogRegularModels.spanIn ((R'.comap i).map i) {h | ∃ x ∈ augmentedMonoid Q c, wt x = l ∧ h = χ x}
  maxl : ∀ f ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i), i f ∈ Desingularization.LogRegularModels.spanIn ((R'.comap i).map i) {h | ∃ x ∈ augmentedMonoid Q c, wt x = 0 ∧ x ≠ 0 ∧ h = χ x}
  res : Desingularization.LogRegularModels.IsResidueTranscendenceBasis (R'.comap i) W
  sep : ∀ f ∈ R'.comap i, ∃ p : MvPolynomial (Option (Fin d)) k,
    MvPolynomial.aeval (fun o => Option.elim o f W) p ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i) ∧
    Desingularization.LogRegularModels.IsUnitIn (R'.comap i) (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none p))
  dim : Algebra.trdeg k K = (r + c + d : ℕ)
  bdry : Desingularization.LogRegularModels.radical R' {i g} = Desingularization.LogRegularModels.radical R' {χ (a₀, 0, 0)}
structure IsWeightedInvariantChart (i : K →ₐ[k] K') (μ : K') (E : Subalgebra k K') (M : ℕ) (c g : K) : Prop where
  tr : Transcendental i.fieldRange μ
  top : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤
  pos : 0 < M
  chart : Desingularization.LogRegularModels.IsAffineChart E
  inv : IsMuInvariant i μ E
  unit : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)
  g_mem : i g ∈ E
  g_ne : g ≠ 0
  mu : μ ∈ E ∧ i g ∈ Desingularization.LogRegularModels.radical E {μ}
end
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
def UnramifiedOverMonoidAlgebraGood : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ] (χ : Λ → K) (Q' : Set Λ) (a₀ : Λ)
    {d : ℕ} (W : Fin d → K) (A : Subalgebra k K), IsCharacterSystem k χ W → IsSplitWithOrderUnit Q' a₀ → A.FG → SpansFractionField A → IsFormallyUnramifiedInclusion (monoidSubalgebra k χ Q' W) A →
  Desingularization.LogRegularModels.IsAffineChart A ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, ∀ π : Desingularization.LogRegularModels.IdealSheaf k K, Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {χ a₀} → Desingularization.LogRegularModels.IsLogRegular π R
def ExistsTorificationData : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra k K') (M : ℕ) (c g : K), IsWeightedInvariantChart i μ E M c g → ∀ R' ∈ Desingularization.LogRegularModels.spec E, Desingularization.LogRegularModels.IsLogRegular (principalIdeal (i g)) R' →
  Nonempty (HomogeneousLogCoordinates i μ M g R')
def QuotientUnramifiedOverMonomials : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra k K') (M : ℕ) (c g : K), IsWeightedInvariantChart i μ E M c g → ∀ R' ∈ Desingularization.LogRegularModels.spec E, ∀ D : HomogeneousLogCoordinates i μ M g R',
  ∃ (A₀ : Subalgebra k K) (χ₀ : D.wt.ker → K), (∀ x, i (χ₀ x) = D.χ x) ∧ Desingularization.LogRegularModels.IsAffineChart A₀ ∧ R'.comap i ∈ Desingularization.LogRegularModels.spec A₀ ∧
    IsFormallyUnramifiedInclusion (monoidSubalgebra k χ₀ {x | (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c} D.W) A₀ ∧
    R' ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k (i '' (A₀ : Set K) ∪ D.χ '' augmentedMonoid D.Q D.c))
def TorificationBlowupPreservesGood : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra k K') (M : ℕ) (c g : K), IsWeightedInvariantChart i μ E M c g → ∀ R' ∈ Desingularization.LogRegularModels.spec E, Desingularization.LogRegularModels.IsLogRegular (principalIdeal (i g)) R' →
  ∀ R'' ∈ Desingularization.LogRegularModels.normalizedBlowup {R'} (torificIdeal i μ M), Desingularization.LogRegularModels.IsLogRegular (principalIdeal (i g)) R'' ∧ Desingularization.LogRegularModels.IsLogRegular (principalIdeal g) (R''.comap i)
end Desingularization.SemistableReduction.BallFamilies
