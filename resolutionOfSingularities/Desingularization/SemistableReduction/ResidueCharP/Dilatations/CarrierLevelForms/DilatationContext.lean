import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]

def adjoinSet (C : Subalgebra vk.integer K) (S : Set K) : Subalgebra vk.integer K := Algebra.adjoin vk.integer ((C : Set K) ∪ S)

def centerOn (R' C : Subalgebra vk.integer K) : Subalgebra vk.integer K := adjoinSet C {x | ∃ b ∈ C, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' b ∧ x = b⁻¹}

def laurentMonomial {F : Type u} [Field F] {r : ℕ} (p : F) (γ : Fin r → F) (q : ℤ × (Fin r → ℤ)) : F := p ^ q.1 * ∏ i, γ i ^ q.2 i
end

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K]

structure MonomialData (L : FunctionFieldForm g K) where
  r : ℕ
  l : ℕ
  g0 : Fin r → L.FormField
  q : Fin l → ℤ × (Fin r → ℤ)
  n : Fin r → ℤ
  c : Fin r → Fin l → ℤ
  ℓ0 : ℤ × (Fin r → ℤ) →+ ℤ

variable {L : FunctionFieldForm g K} (D : MonomialData L)

def MonomialData.monomial (q : ℤ × (Fin D.r → ℤ)) : L.FormField := laurentMonomial L.uniformizerForm D.g0 q
def MonomialData.generatorMonomial (k : Fin D.l) : L.FormField := D.monomial (D.q k)
def MonomialData.generatorLevel (k : Fin D.l) : ℕ := (D.ℓ0 (D.q k)).toNat
def MonomialData.constantCoeff (k : Fin D.l) : ℤ := (D.q k).1 + ∑ i, (D.q k).2 i * D.n i
def MonomialData.coefMatrix (k k' : Fin D.l) : ℤ := ∑ i, (D.q k).2 i * D.c i k'
def MonomialData.dominatingGenerator (k : Fin D.l) : ℤ × (Fin D.r → ℤ) := (max (D.constantCoeff k) 0, 0) + ∑ k', max (D.coefMatrix k k') 0 • D.q k'
def MonomialData.monomialLevelList : List (L.FormField × ℕ) := List.ofFn fun k => (D.generatorMonomial k, D.generatorLevel k)
def MonomialData.monomialList : List L.FormField := List.ofFn D.generatorMonomial ++ List.ofFn fun k => D.monomial (D.dominatingGenerator k)

structure MonomialData.IsAdmissible (ξ : Subalgebra L.valuation.integer L.FormField) : Prop where
  g0_ne : ∀ i, D.g0 i ≠ 0
  lift : ∀ x ∈ monomialsAtPoint L ξ, ∃ q, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (x / D.monomial q)
  inj : ∀ q, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (D.monomial q) → q = 0
  mono : ∀ q, D.monomial q ∈ ξ → D.monomial q ∈ monomialsAtPoint L ξ
  gen : ∀ q, D.monomial q ∈ ξ → q ∈ AddSubmonoid.closure (Set.range D.q)
  mem : ∀ k, D.generatorMonomial k ∈ ξ
  memS : ∀ k, D.monomial (D.dominatingGenerator k) ∈ ξ
  ne : ∀ k, D.q k ≠ 0
  rel : ∀ i, ((0 : ℤ), (Pi.single i 1 : Fin D.r → ℤ)) = (D.n i, 0) + ∑ k, D.c i k • D.q k
  pos : ∀ k, 0 < D.ℓ0 (D.q k)
end

def ExistsMonoidData (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∃ D : MonomialData L, D.IsAdmissible ξ

structure DilatationContext (g : RankOneBase kk) where
  A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE
  L : FunctionFieldForm g A.K
  𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField
  G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField
  Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField
  ξ : Subalgebra L.valuation.integer L.FormField
  φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField
  K' : Type u
  [instFieldResidueField : Field K']
  [instAlgebraResidueField : Algebra kk K']
  ρ : ξ →+* K'
  F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j
  c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X
  a : Desingularization.LogRegularModels.IdealSheaf kk K'

attribute [instance] DilatationContext.instFieldResidueField DilatationContext.instAlgebraResidueField

structure DilatationContext.Hypotheses (X : DilatationContext g) (𝒬 : List X.L.FormField) : Prop where
  set : VerticalSetting X.A X.L X.𝔰 X.G X.Y X.ξ X.φ
  res : IsResidueMap X.L X.ξ X.ρ
  resV : IsVerticalRestriction X.A X.L X.Y X.φ X.ρ X.F' X.c'
  pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer X.F'
  st : X.c'.IsStable X.F'.X X.a
  snc : ∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup X.F'.X X.a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X.F'.X X.F'.π) T ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback X.F'.X (deltaProdIdeal X.Y X.ρ 𝒬)) T

def DilatationContext.baseIdeal (X : DilatationContext g) (s d : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf X.L.valuation X.L.FormField := dilatationBaseIdeal X.Y X.ρ X.F'.π X.a s d
def DilatationContext.dilatationIdeal (X : DilatationContext g) (xs : List (X.L.FormField × ℕ)) (s d e : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf X.L.valuation X.L.FormField :=
  Desingularization.SemistableReduction.LevelIdeals.dilatationIdeal (X.baseIdeal s d) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ) e (xs.map fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2))

def DilatationContext.IsLiftOf (X : DilatationContext g) (f : X.L.FormField) (z : X.K') : Prop := ∃ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ = z

structure LocalData (X : DilatationContext g) where
  s : ℕ
  d : ℕ
  e : ℕ
  R : Subalgebra X.L.valuation.integer X.L.FormField
  R' : Subalgebra X.L.valuation.integer X.L.FormField
  j : X.L.FormField

section
variable {X : DilatationContext g} (P : LocalData X)

def LocalData.baseIdealAt : Set X.L.FormField := X.baseIdeal P.s P.d P.R
def LocalData.idealInMaximal : Set X.L.FormField := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ P.R
def LocalData.blowupChartAlgebra : Subalgebra X.L.valuation.integer X.L.FormField := adjoinSet P.R ((fun f => f / P.j) '' P.baseIdealAt)
def LocalData.idealQuotient : Set X.L.FormField := (fun f => f / P.j ^ (2 * P.e)) '' P.idealInMaximal
def LocalData.adjoinIdealQuotient : Subalgebra X.L.valuation.integer X.L.FormField := adjoinSet P.blowupChartAlgebra P.idealQuotient
def LocalData.dilatedAlgebra (xs : List (X.L.FormField × ℕ)) : Subalgebra X.L.valuation.integer X.L.FormField :=
  adjoinSet P.adjoinIdealQuotient {y | ∃ x ∈ xs, ∃ f ∈ monomialMultipleIdeal X.L X.ξ x.1 P.R, y = f / P.j ^ (4 * P.e * x.2)}
def LocalData.unitFractionAlgebra : Subalgebra X.L.valuation.integer X.L.FormField := centerOn P.R' P.blowupChartAlgebra
def LocalData.centerDilatedAlgebra : Subalgebra X.L.valuation.integer X.L.FormField := centerOn P.R' P.adjoinIdealQuotient
def LocalData.centerNonUnits : Set X.L.FormField := {f | f ∈ P.centerDilatedAlgebra ∧ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ}
def LocalData.residueImage : Subalgebra kk X.K' := imageSubalgebra X.ρ P.centerDilatedAlgebra

structure LocalData.IsAdapted (xs : List (X.L.FormField × ℕ)) : Prop where
  memY : P.R ∈ X.Y
  le : P.R' ≤ X.ξ
  dom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates P.R' P.R
  jmem : P.j ∈ P.baseIdealAt
  ju : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn X.ξ P.j
  sp : P.R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (P.dilatedAlgebra xs))

structure LogCoordChoice where
  C : Desingularization.LogRegularModels.LogCoordinates P.residueImage (Desingularization.LogRegularModels.pullback X.F'.X X.F'.π P.residueImage)
  e : Fin C.r → X.L.FormField
  y : Fin C.c → X.L.FormField
  W : Fin C.d → X.L.FormField
  μ : Fin C.r → ℕ

variable {P}

def LogCoordChoice.monomial (co : LogCoordChoice P) (ν : Fin co.C.r → ℤ) : X.L.FormField := ∏ i, co.e i ^ ν i

structure MarginLiftData (M : ℕ) (co : LogCoordChoice P) : Prop where
  T_mem : P.residueImage ∈ Desingularization.LogRegularModels.normalizedBlowup X.F'.X X.a
  snc : ∀ a, a ∈ co.C.Q ↔ ∀ i, 0 ≤ a i
  P1 : P.centerNonUnits = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span P.centerDilatedAlgebra P.idealQuotient
  resA : ∀ f ∈ P.centerDilatedAlgebra, ∃ c ∈ P.unitFractionAlgebra, f - c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ
  small : ∀ f ∈ P.unitFractionAlgebra, f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ → f / P.j ^ M ∈ P.centerNonUnits
  e_lift : ∀ i, co.e i ∈ P.unitFractionAlgebra ∧ X.IsLiftOf (co.e i) (co.C.e i : X.K')
  y_lift : ∀ i, co.y i ∈ P.unitFractionAlgebra ∧ X.IsLiftOf (co.y i) (co.C.y i)
  W_lift : ∀ i, co.W i ∈ P.unitFractionAlgebra ∧ X.IsLiftOf (co.W i) (co.C.W i)
  μ_pos : ∀ i, 1 ≤ co.μ i
  j_eq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn P.centerDilatedAlgebra (P.j / co.monomial fun i => (co.μ i : ℤ))

structure PrincipalGeneratorData (𝒬 : List X.L.FormField) (Hf : Set X.L.FormField) (M : ℕ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) : Prop where
  mem : ∀ x ∈ 𝒬, h x ∈ Hf ∧ h x ∈ monomialMultipleIdeal X.L X.ξ x P.R
  unit : ∀ x ∈ 𝒬, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn X.ξ (h x / x)
  gen : ∀ x ∈ 𝒬, ∀ H ∈ monomialMultipleIdeal X.L X.ξ x P.R, H / h x ∈ P.centerDilatedAlgebra
  mon : ∀ x ∈ 𝒬, ∀ H ∈ monomialMultipleIdeal X.L X.ξ x P.R, ∀ ν : Fin co.C.r → ℕ, (∀ i, ν i ≤ M) → ∀ ū : X.K', Desingularization.LogRegularModels.IsUnitIn P.residueImage ū →
    X.IsLiftOf (H / h x) (ū * ∏ i, (co.C.e i : X.K') ^ ν i) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn P.centerDilatedAlgebra (H / (h x * co.monomial fun i => (ν i : ℤ)))

variable (D : MonomialData X.L) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField)

def latticeGenerator (i : Fin D.r) : X.L.FormField := X.L.uniformizerForm ^ D.n i * ∏ k, h (D.generatorMonomial k) ^ D.c i k
def levelMonomial (q : ℤ × (Fin D.r → ℤ)) : X.L.FormField := laurentMonomial X.L.uniformizerForm (latticeGenerator D h) q
def normalizedMonomial (q : ℤ × (Fin D.r → ℤ)) : X.L.FormField := levelMonomial D h q * co.monomial fun i => -(3 * (P.e : ℤ) * D.ℓ0 q * (co.μ i : ℤ))
def sharpCenterAlgebra : Subalgebra X.L.valuation.integer X.L.FormField := centerOn P.R' (adjoinSet P.centerDilatedAlgebra (Set.range fun k => normalizedMonomial D co h (D.q k)))
def sharpNonUnits : Set X.L.FormField := {f | f ∈ sharpCenterAlgebra D co h ∧ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ}

structure MonomialUnitData (M' : ℕ) (ν : Fin D.l → Fin co.C.r → ℤ) : Prop where
  bd : ∀ k i, |ν k i| ≤ (M' : ℤ)
  hu : ∀ k, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn P.centerDilatedAlgebra (h (D.generatorMonomial k) / (levelMonomial D h (D.q k) * co.monomial (ν k)))
  mem : ∀ k, normalizedMonomial D co h (D.q k) ∈ P.R' ∧ normalizedMonomial D co h (D.q k) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ
  Ps_eq : sharpNonUnits D co h = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (sharpCenterAlgebra D co h) (P.centerNonUnits ∪ Set.range fun k => normalizedMonomial D co h (D.q k))
  res : ∀ f ∈ sharpCenterAlgebra D co h, ∃ c ∈ P.centerDilatedAlgebra, f - c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ

def IsSpannedByNormalizedMonomials : Prop := sharpNonUnits D co h = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (sharpCenterAlgebra D co h) (Set.range fun k => normalizedMonomial D co h (D.q k))

def sharpMonoid : Set (ℤ × (Fin (D.r + co.C.r) → ℤ)) :=
  {p | D.monomial (p.1, fun i => p.2 (Fin.castAdd _ i)) ∈ X.ξ ∧
    ∀ i, 0 ≤ p.2 (Fin.natAdd _ i) + 3 * (P.e : ℤ) * D.ℓ0 (p.1, fun i => p.2 (Fin.castAdd _ i)) * (co.μ i : ℤ)}

def ExistsToroidalChartWithSharpMonoid : Prop :=
  ∃ (m : ℕ) (t : Fin m → Fin (D.r + co.C.r) → g.Ebˣ) (ε : Fin (D.r + co.C.r) → X.L.FormFieldˣ) (As : Subalgebra X.L.valuation.integer X.L.FormField),
    (∀ i, (ε (Fin.castAdd _ i) : X.L.FormField) = latticeGenerator D h i) ∧ (∀ i, (ε (Fin.natAdd _ i) : X.L.FormField) = co.e i) ∧
    IsLogChartWith X.L As t ε (Fin.append co.y co.W) ∧ sharpCenterAlgebra D co h ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec As ∧
    ∀ (u : X.L.E) (n : ℤ) (a : Fin (D.r + co.C.r) → ℤ), X.L.valuation u = 1 → ((u * X.L.subfieldUniformizer ^ n, a) ∈ polytopeMonoid X.L.toDiscreteSubfieldOver t ↔ (n, a) ∈ sharpMonoid D co)
end

def DilatationContext.FinitelyGenerates (X : DilatationContext g) (𝒬 : List X.L.FormField) (Hf : Set X.L.FormField) : Prop :=
  Hf.Finite ∧ ∀ x ∈ 𝒬, ∀ R ∈ X.Y, monomialMultipleIdeal X.L X.ξ x R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Hf ∩ monomialMultipleIdeal X.L X.ξ x R)

def OneMemCenterIdealOffBoundary [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ s d e : ℕ, ∀ R ∈ X.Y, (1 : X.L.FormField) ∈ X.φ R → (1 : X.L.FormField) ∈ X.dilatationIdeal D.monomialLevelList s d e R

def ExistsFiniteGenerators [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∃ Hf, X.FinitelyGenerates D.monomialList Hf

def ExistsLocalDataAtBlowupPoint [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ s d e : ℕ, ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X.Y (X.dilatationIdeal D.monomialLevelList s d e), R' ≤ X.ξ →
    ∃ R j, (⟨s, d, e, R, R', j⟩ : LocalData X).IsAdapted D.monomialLevelList

def ExistsMarginLiftData [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∃ s d : ℕ, 1 ≤ s ∧ ∀ M : ℕ, ∃ e₁ : ℕ, ∀ P : LocalData X, P.s = s → P.d = d → e₁ ≤ P.e → P.IsAdapted D.monomialLevelList →
    ∃ co : LogCoordChoice P, MarginLiftData M co

def ExistsPrincipalGenerators [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ s d : ℕ, 1 ≤ s → ∀ M : ℕ, ∃ M₁ e₂ : ℕ, ∀ P : LocalData X, P.s = s → P.d = d → e₂ ≤ P.e →
    P.IsAdapted D.monomialLevelList → ∀ co : LogCoordChoice P, MarginLiftData M₁ co → ∃ h, PrincipalGeneratorData D.monomialList Hf M co h

def ExistsMonomialUnitData [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ s d : ℕ, 1 ≤ s → ∃ M M' e₃ : ℕ, ∀ P : LocalData X, P.s = s → P.d = d → e₃ ≤ P.e →
    P.IsAdapted D.monomialLevelList → ∀ (M₁ : ℕ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField), MarginLiftData M₁ co → PrincipalGeneratorData D.monomialList Hf M co h → ∃ ν, MonomialUnitData D co h M' ν

def NormalizedMonomialsSpanIdeal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ s d : ℕ, 1 ≤ s → ∀ M' : ℕ, ∃ e₄ : ℕ, ∀ P : LocalData X, P.s = s → P.d = d → e₄ ≤ P.e →
    P.IsAdapted D.monomialLevelList → ∀ (M₁ M : ℕ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) ν, MarginLiftData M₁ co → PrincipalGeneratorData D.monomialList Hf M co h → MonomialUnitData D co h M' ν → IsSpannedByNormalizedMonomials D co h

def SharpAlgebraIsToroidalPoint [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ s d : ℕ, 1 ≤ s → ∀ M' : ℕ, ∃ e₅ : ℕ, ∀ P : LocalData X, P.s = s → P.d = d → e₅ ≤ P.e →
    P.IsAdapted D.monomialLevelList → ∀ (M₁ M : ℕ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) ν, MarginLiftData M₁ co → PrincipalGeneratorData D.monomialList Hf M co h → MonomialUnitData D co h M' ν → IsSpannedByNormalizedMonomials D co h → ExistsToroidalChartWithSharpMonoid D co h

def BlowupPointIsToroidal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ s d : ℕ, 1 ≤ s → ∀ M' : ℕ, ∃ e₆ : ℕ, ∀ P : LocalData X, P.s = s → P.d = d → e₆ ≤ P.e →
    P.IsAdapted D.monomialLevelList → ∀ (M₁ M : ℕ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) ν, MarginLiftData M₁ co → PrincipalGeneratorData D.monomialList Hf M co h → MonomialUnitData D co h M' ν → IsSpannedByNormalizedMonomials D co h → ExistsToroidalChartWithSharpMonoid D co h →
    IsLogChartPoint X.L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X.Y (X.dilatationIdeal D.monomialLevelList P.s P.d P.e)) P.R'

theorem MonomialData.IsAdmissible.monomialLevelList_fst_mem_monomialsAtPoint {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {D : MonomialData L} {ξ : Subalgebra L.valuation.integer L.FormField} (h : D.IsAdmissible ξ) :
    ∀ x ∈ D.monomialLevelList, x.1 ∈ monomialsAtPoint L ξ := by
  intro x hx
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  exact h.mono _ (h.mem k)

theorem MonomialData.IsAdmissible.monomialList_subset_monomialsAtPoint {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {D : MonomialData L} {ξ : Subalgebra L.valuation.integer L.FormField} (h : D.IsAdmissible ξ) :
    ∀ x ∈ D.monomialList, x ∈ monomialsAtPoint L ξ := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact h.mono _ (h.mem k)
  · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact h.mono _ (h.memS k)

theorem existsLogGoodDilatation_of_blowupPointIsToroidal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hQ : ExistsMonoidData g) (hU : OneMemCenterIdealOffBoundary g) (hG : ExistsFiniteGenerators g) (hR : ExistsLocalDataAtBlowupPoint g) (h1 : ExistsMarginLiftData g) (h2 : ExistsPrincipalGenerators g) (h3 : ExistsMonomialUnitData g)
    (h4 : NormalizedMonomialsSpanIdeal g) (h5 : SharpAlgebraIsToroidalPoint g) (h6 : BlowupPointIsToroidal g) : ExistsLogGoodDilatation g := by
  intro A L 𝔰 G Y ξ φ h
  obtain ⟨D, hD⟩ := hQ A L 𝔰 G Y ξ φ h
  refine ⟨D.monomialLevelList, D.monomialList, hD.monomialLevelList_fst_mem_monomialsAtPoint, hD.monomialList_subset_monomialsAtPoint, ?_⟩
  intro K' _ _ ρ F' c' a hρ hres pp ha hsnc
  let X : DilatationContext g := ⟨A, L, 𝔰, G, Y, ξ, φ, K', ρ, F', c', a⟩
  have hX : X.Hypotheses D.monomialList := ⟨h, hρ, hres, pp, ha, hsnc⟩
  obtain ⟨Hf, hHf⟩ := hG X D hD hX
  obtain ⟨s, d, hs, k1⟩ := h1 X D hD hX
  obtain ⟨M, M', e₃, k3⟩ := h3 X D hD hX Hf hHf s d hs
  obtain ⟨M₁, e₂, k2⟩ := h2 X D hD hX Hf hHf s d hs M
  obtain ⟨e₁, k1⟩ := k1 M₁
  obtain ⟨e₄, k4⟩ := h4 X D hD hX Hf hHf s d hs M'
  obtain ⟨e₅, k5⟩ := h5 X D hD hX Hf hHf s d hs M'
  obtain ⟨e₆, k6⟩ := h6 X D hD hX Hf hHf s d hs M'
  refine ⟨s, d, e₁ + e₂ + e₃ + e₄ + e₅ + e₆, fun e he => ⟨fun R hR' h1R => hU X D hD hX s d e R hR' h1R, fun R' hR' hle => ?_⟩⟩
  obtain ⟨R, j, hP⟩ := hR X D hD hX s d e R' hR' hle
  obtain ⟨co, c1⟩ := k1 ⟨s, d, e, R, R', j⟩ rfl rfl (by show e₁ ≤ e; omega) hP
  obtain ⟨hh, c2⟩ := k2 ⟨s, d, e, R, R', j⟩ rfl rfl (by show e₂ ≤ e; omega) hP co c1
  obtain ⟨ν, c3⟩ := k3 ⟨s, d, e, R, R', j⟩ rfl rfl (by show e₃ ≤ e; omega) hP M₁ co hh c1 c2
  have c4 := k4 ⟨s, d, e, R, R', j⟩ rfl rfl (by show e₄ ≤ e; omega) hP M₁ M co hh ν c1 c2 c3
  have c5 := k5 ⟨s, d, e, R, R', j⟩ rfl rfl (by show e₅ ≤ e; omega) hP M₁ M co hh ν c1 c2 c3 c4
  exact k6 ⟨s, d, e, R, R', j⟩ rfl rfl (by show e₆ ≤ e; omega) hP M₁ M co hh ν c1 c2 c3 c4 c5

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
