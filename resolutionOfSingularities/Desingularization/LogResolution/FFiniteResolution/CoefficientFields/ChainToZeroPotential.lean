import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def ValuationHasSum (a : ℕ → Ω) (s : Ω) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ M, N ≤ M → w (s - ∑ j ∈ Finset.range M, a j) < ε

def IsZeroOfOrderAtLeast (Ψ : ℕ → Ω) (z : Ω) (m : ℕ) : Prop :=
  ∀ i < m, ValuationHasSum w (fun j => (j.choose i : Ω) * Ψ j * z ^ (j - i)) 0

def InPotentialRegion (l : Set Ω) (U z : Ω) : Prop := w z < 1 ∧ ∀ c ∈ l, w (U - z) < w (U - c)

noncomputable def potential (l : Set Ω) (U : Ω) (Ψ : ℕ → Ω) : ℕ∞ :=
  ⨆ (Z : Finset Ω) (m : Ω → ℕ) (_ : ∀ z ∈ Z, InPotentialRegion w l U z ∧ IsZeroOfOrderAtLeast w Ψ z (m z)), ((∑ z ∈ Z, m z : ℕ) : ℕ∞)

noncomputable def zeroDegreeSum (l : Set Ω) (U : Ω) (Ψ : ℕ → Ω) : ℕ∞ :=
  ⨆ (Z : Finset Ω) (_ : ∀ z ∈ Z, InPotentialRegion w l U z ∧ IsZeroOfOrderAtLeast w Ψ z 1),
    ((∑ z ∈ Z, (minpoly (closureSubfield w l) z).natDegree : ℕ) : ℕ∞)

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

structure CoordinateChart (κ : Subfield Ω) (l : IntermediateField κ Ω) where
  B : Subalgebra κ l
  S : Subalgebra κ l
  x : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → S
  c : ℕ
  y : Fin c → S
  s : ℕ
  W : Fin s → S
  fg : B.FG
  loc : ∀ f : l, f ∈ S ↔ ∃ g ∈ B, ∃ h ∈ B, Desingularization.restrict w l h = 1 ∧ f = g / h
  chart : Desingularization.IsValuationChart (Desingularization.restrict w l) S x
  regm : Desingularization.IsRegularLocalModel (Desingularization.restrict w l) S (Fin.append x y)
  resInd : ∀ a : (Fin s → Fin p) → S, (∃ I, Desingularization.restrict w l (a I) = 1) →
    Desingularization.restrict w l (∑ I, (∏ k, ((W k : S) : l) ^ (I k : ℕ)) * ((a I : S) : l) ^ p) = 1
  resSpan : ∀ f : S, ∃ a : (Fin s → Fin p) → S,
    Desingularization.restrict w l ((f : l) - ∑ I, (∏ k, ((W k : S) : l) ^ (I k : ℕ)) * ((a I : S) : l) ^ p) < 1

def CoordinateChart.ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) : Subring Ω :=
  (C.S.map l.val).toSubring

def CoordinateChart.boundary {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) :
    Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω := fun i => ((C.x i : C.S) : Ω)

def CoordinateChart.IsDenRefinement {κ : Subfield Ω} {l : IntermediateField κ Ω} (C C' : CoordinateChart p w κ l) : Prop :=
  C.S ≤ C'.S ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w l) C.B C'.S C'.x ∧ ∀ i, Desingularization.IsUnitTimesMonomial C'.S C'.x ((C.x i : C.S) : l)

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

structure UniformizationState (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω) where
  κ : Subfield Ω
  ι : κ₀ ≃+* κ
  ρ : ℝ≥0
  hρ : ρ < 1
  hι : ∀ a : κ₀, w (((ι a : κ) : Ω) - a) ≤ ρ
  triv : IsTriviallyValued w κ
  ffin : ThickLocalUniformization.IsFFinite κ p
  l : IntermediateField κ Ω
  vff : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)
  thick : ThickLocalUniformization.IsThick p (Desingularization.restrict w l)
  trdeg : Algebra.trdeg κ l + 1 = (n₀ : Cardinal)
  inF : ThickLocalUniformization.InValuationClosure w (l : Set Ω) K₀
  rr : Desingularization.rationalRank (Desingularization.restrict w l) = r₀
  dd : Desingularization.residueTrdeg κ (Desingularization.restrict w l) = d₀
  U : Ω
  Uin : ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K₀, w (U - g) < ε
  dense : ThickLocalUniformization.InValuationClosure w K₀ ((l ⊔ κ⟮U⟯ : IntermediateField κ Ω) : Set Ω)
  hU : w U < 1
  ch : CoordinateChart p w κ l
  Ψ : ℕ → Ω
  hΨ : ∀ j, Ψ j ∈ adicCompletion w ch.ambientSubring
  hψ : ValuationHasSum w (fun j => Ψ j * U ^ j) ψ

variable {p w} {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

noncomputable def UniformizationState.potential (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : ℕ∞ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.potential w (σ.l : Set Ω) σ.U σ.Ψ

noncomputable def UniformizationState.degree (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : ℕ∞ := zeroDegreeSum w (σ.l : Set Ω) σ.U σ.Ψ

noncomputable def UniformizationState.centerSubring (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : Subring Ω :=
  Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w ((σ.ch.S.map σ.l.val) ⊔ Algebra.adjoin σ.κ {σ.U}))

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def StableDiscsNear (E : Subfield Ω) (U : Ω) (ρ₁ : ℝ≥0) : Prop :=
  ∃ s₀ : ℝ≥0, s₀ < ρ₁ ∧ ∀ s : ℝ≥0, s₀ ≤ s → s < ρ₁ →
    (∃ τ, IsIntegral E τ ∧ w (τ - U) ≤ s) ∧
    ∀ τ, IsIntegral E τ → w (τ - U) ≤ s → ∀ τ', aeval τ' (minpoly E τ) = 0 → w (τ' - U) ≤ s

def IsPrepared (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) : Prop :=
  1 ≤ j ∧ a ∈ σ.l ∧ w (σ.U ^ p ^ j - a) < infDist w σ.U σ.l ^ p ^ j ∧
  (∀ j' < j, 1 ≤ j' → ∀ b ∈ σ.l, infDist w σ.U σ.l ^ p ^ j' ≤ w (σ.U ^ p ^ j' - b)) ∧
  StableDiscsNear w (closureSubfield w (σ.l : Set Ω)) σ.U (infDist w σ.U σ.l)

def BaseEqMonomialFractionRing {κ : Subfield Ω} {l : IntermediateField κ Ω} (A : Set Ω) (C' : CoordinateChart p w κ l) : Prop :=
  ∃ (s : Finset Ω) (b : Ω), (∀ a ∈ s, a ∈ Subring.closure A) ∧ b ∈ Subring.closure A ∧
    (∃ bl : l, (bl : Ω) = b ∧ Desingularization.IsUnitTimesMonomial C'.S C'.x bl) ∧
    ((C'.B.map l.val : Subalgebra κ Ω) : Set Ω) = Subring.closure (A ∪ (fun a => a / b) '' (s : Set Ω))

def IsMonomialInChart {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (g : Ω) : Prop :=
  ∃ gl : l, (gl : Ω) = g ∧ Desingularization.IsUnitTimesMonomial C.S C.x gl

structure StepRecord (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) where
  kind : Fin 4
  adj : Bool
  Sp : CoordinateChart p w σ.κ σ.l
  c : Ω
  b : Ω
  a : Ω
  j : ℕ
  f : Polynomial Ω
  β : Ω
  h : Ω
  δ₀ : Ω
  DDw : ℕ → Ω → Ω
  sig : Sp.ambientSubring →+* Ω
  wc : Sp.ambientSubring
  wlog : Bool
  e : ℕ
  ζ : Ω
  xn : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω
  fold : Bool := false
  κS : Subfield Ω := ⊥
  κ1 : Subfield Ω := ⊥
  l1 : IntermediateField κ1 Ω := ⊥
  S1 : Option (CoordinateChart p w κ1 l1) := none
  S1p : Option (CoordinateChart p w κ1 l1) := none
  c2 : Ω := 0
  j1 : ℕ := 0
  a1 : Ω := 0
  h1 : Ω := 0
  δ1 : Ω := 0
  DD1 : ℕ → Ω → Ω := fun _ g => g
  w1 : Ω := 0
  w1log : Bool := false
  sig1 : Ω → Ω := id

def IsRecentreStep (σ σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  rc.kind = 0 ∧ rc.adj = false ∧ σ.ch.IsDenRefinement p w rc.Sp ∧ σ'.κ = σ.κ ∧
(∀ i, rc.f.coeff i ∈ rc.Sp.ambientSubring) ∧
  (∃ lam : Ω, lam ≠ 0 ∧ rc.f = C lam * (minpoly (closureSubfield w (σ.l : Set Ω)) rc.c).map (closureSubfield w (σ.l : Set Ω)).subtype) ∧
  rc.f.eval rc.c = 0 ∧ (derivative rc.f).eval rc.c ≠ 0 ∧
  (∀ z, rc.f.eval z = 0 → z ≠ rc.c → w (σ.U - rc.c) < w (rc.c - z)) ∧
  w (σ.U - rc.c) < infDist w σ.U σ.l ∧
  (σ'.l : Set Ω) = (IntermediateField.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.c}) : Set Ω) ∧ σ'.U = σ.U - rc.c ∧
  BaseEqMonomialFractionRing p w (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.c}) σ'.ch ∧
  (∀ i, IsMonomialInChart p w σ'.ch (rc.Sp.boundary p w i)) ∧ IsMonomialInChart p w σ'.ch rc.c ∧
  (∀ i, 2 ≤ i → IsMonomialInChart p w σ'.ch ((hasseDeriv i rc.f).eval rc.c)) ∧ IsMonomialInChart p w σ'.ch ((derivative rc.f).eval rc.c)

def ConstantInFieldOrSimpleRoot (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  (rc.adj = false → rc.a ∈ σ.l) ∧
  (rc.adj = true → (∀ i, rc.f.coeff i ∈ rc.Sp.ambientSubring) ∧
    (∃ lam : Ω, lam ≠ 0 ∧ rc.f = C lam * (minpoly (closureSubfield w (σ.l : Set Ω)) rc.a).map (closureSubfield w (σ.l : Set Ω)).subtype) ∧
    (derivative rc.f).eval rc.a ≠ 0 ∧
    ∀ z, rc.f.eval z = 0 → z ≠ rc.a → infDist w σ.U σ.l ^ p ^ rc.j ≤ w (rc.a - z))

noncomputable def StepRecord.workingField (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : IntermediateField σ.κ Ω :=
  if rc.adj then IntermediateField.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.a}) else σ.l

def IsRamifiedStep (σ σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  rc.kind = 1 ∧ σ.ch.IsDenRefinement p w rc.Sp ∧ ConstantInFieldOrSimpleRoot p w σ rc ∧
  rc.c ∈ StepRecord.workingField p w σ rc ∧ w (σ.U - rc.c) = infDist w σ.U (StepRecord.workingField p w σ rc) ∧
  (∀ g ∈ StepRecord.workingField p w σ rc, w (σ.U - rc.c) ≠ w g) ∧
  (∃ i : ℕ, rc.e = p ^ i ∧ 1 ≤ i) ∧ w rc.ζ = 1 ∧
  (∃ ν : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ, rc.ζ = (σ.U - rc.c) ^ rc.e / ∏ i, rc.Sp.boundary p w i ^ ν i) ∧
  Desingularization.MultiplicativelyIndependentValues w rc.xn ∧ (∀ i, w (rc.xn i) < 1) ∧
  (∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℤ),
    rc.Sp.boundary p w i = (∏ k, rc.xn k ^ A k) * rc.ζ ^ B) ∧
  (∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℤ), (∀ k, 1 ≤ A k) ∧ σ.U - rc.c = (∏ k, rc.xn k ^ A k) * rc.ζ ^ B) ∧
  (∀ x : Ω, x ∈ σ'.κ → x ∈ adicCompletion w rc.Sp.ambientSubring) ∧
  (∀ x ∈ σ'.l, ∃ g ∈ adicCompletion w rc.Sp.ambientSubring, ∃ h ∈ adicCompletion w rc.Sp.ambientSubring, h ≠ 0 ∧ x = g / h) ∧
  (∀ i, IsMonomialInChart p w σ'.ch (rc.Sp.boundary p w i))

def IsExchangeStep (σ σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  rc.kind = 2 ∧ σ.ch.IsDenRefinement p w rc.Sp ∧ ConstantInFieldOrSimpleRoot p w σ rc ∧ 1 ≤ rc.j ∧
  w (σ.U ^ p ^ rc.j - rc.a) < infDist w σ.U (StepRecord.workingField p w σ rc) ^ p ^ rc.j ∧
  rc.c ∈ StepRecord.workingField p w σ rc ∧ rc.b ∈ StepRecord.workingField p w σ rc ∧ rc.b ≠ 0 ∧ w rc.b = w (σ.U - rc.c) ∧
  infDist w σ.U (StepRecord.workingField p w σ rc) ≤ w rc.b ∧
  (let T₁ := (σ.U - rc.c) / rc.b
   let a' := (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j
   a' ∈ rc.Sp.ambientSubring ∧ rc.h = rc.DDw 1 a' ∧ rc.h ≠ 0 ∧
   (∀ g ∈ rc.Sp.ambientSubring, ∀ i, rc.DDw i g ∈ adicCompletion w rc.Sp.ambientSubring) ∧
   (∀ g : rc.Sp.ambientSubring, ValuationHasSum w (fun i => rc.DDw i g * rc.δ₀ ^ i) (rc.sig g)) ∧
   ValuationHasSum w (fun i => rc.DDw i a' * rc.δ₀ ^ i) (T₁ ^ p ^ rc.j) ∧
   w rc.δ₀ < 1 ∧ w rc.δ₀ * w rc.h = w (T₁ ^ p ^ rc.j - a') ∧
   (∀ x : Ω, x ∈ σ'.κ ↔ ∃ g : rc.Sp.ambientSubring, (g : Ω) ∈ σ.κ ∧ rc.sig g = x) ∧
   (σ'.l : Set Ω) = (IntermediateField.adjoin σ'.κ (Set.range rc.sig ∪ {T₁}) : Set Ω) ∧
   (rc.wlog = false → σ'.U = rc.wc - rc.sig rc.wc) ∧ (rc.wlog = true → σ'.U = rc.wc / rc.sig rc.wc - 1) ∧
   BaseEqMonomialFractionRing p w ({x | ∃ g : rc.Sp.ambientSubring, (g : Ω) ∈ ((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
     rc.sig g = x} ∪ {T₁}) σ'.ch ∧
   (∀ g : rc.Sp.ambientSubring, (∃ i, (g : Ω) = rc.Sp.boundary p w i) → IsMonomialInChart p w σ'.ch (rc.sig g)) ∧
   ∃ hl : rc.Sp.ambientSubring, (hl : Ω) = rc.h ∧ IsMonomialInChart p w σ'.ch (rc.sig hl))

def IsStep (σ σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  IsRecentreStep p w σ σ' rc ∨ IsRamifiedStep p w σ σ' rc ∨ IsExchangeStep p w σ σ' rc

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def ForallStateContext (S : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ₀ : Subfield Ω) (K₀ : Set Ω)
    (n r₀ d₀ : ℕ) (ψ : Ω), Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
      S Ω w κ₀ K₀ n r₀ d₀ ψ

def ExistsPreparedOfDiscsStable : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ σ : UniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, 0 < σ.potential →
    StableDiscsNear w (closureSubfield w (σ.l : Set Ω)) σ.U (infDist w σ.U σ.l) → ∃ j a, IsPrepared p w σ j a

def PotentialAndDegreeFinite : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ σ : UniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, σ.potential < ⊤ ∧ σ.degree < ⊤

structure UniformizationChain (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω) where
  len : ℕ
  st : Fin (len + 1) → UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ
  rc : (i : Fin len) → StepRecord p w (st i.castSucc)
  rel : ∀ i : Fin len, IsStep p w (st i.castSucc) (st i.succ) (rc i)

variable {p w}

def RegularLocalChartData.boundaryProd {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Ω := ∏ i, ((d.x i : d.R) : Ω)

def QuotientsOfPairsIntegral {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) (P : Set (Ω × Ω)) : Prop :=
  ∀ pr ∈ P, pr.2 ≠ 0 → (w pr.1 ≤ w pr.2 → pr.1 / pr.2 ∈ adicCompletion w d.R.toSubring) ∧
    (w pr.1 < w pr.2 → pr.1 / pr.2 / d.boundaryProd ∈ adicCompletion w d.R.toSubring)

def IsMonomialFactorOfU {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (β : Ω) :
    Prop :=
  IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) β ∧ w β = w σ.U ∧ σ.U / β ∈ adicCompletion w d.R.toSubring

def RefinesStateBoundary {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : Prop :=
  adicCompletion w σ.centerSubring ⊆ adicCompletion w d.R.toSubring ∧
    ∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (σ.ch.boundary p w i)

def StateLiesIn (D : Set Ω) (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : Prop := (σ.ch.ambientSubring : Set Ω) ⊆ D ∧ σ.U ∈ D

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

structure ThickUniformizationState (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω) extends UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ where
  thickU : ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮U⟯))
  rrU : Desingularization.rationalRank (Desingularization.restrict w (l ⊔ κ⟮U⟯)) = r₀
  ddU : Desingularization.residueTrdeg κ (Desingularization.restrict w (l ⊔ κ⟮U⟯)) = d₀
  Utr : Transcendental l U

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def RefinesMonomially {κ : Subfield Ω} {l : IntermediateField κ Ω} (C C' : CoordinateChart p w κ l) : Prop :=
  C.IsDenRefinement p w C' ∧ ∀ i, Desingularization.IsUnitTimesMonomial C'.S C'.x ((C.y i : C.S) : l)

def BaseLeMonomialFractionRing {κ : Subfield Ω} {l : IntermediateField κ Ω} (A : Set Ω) (C' : CoordinateChart p w κ l) : Prop :=
  ∃ (s : Finset Ω) (b : Ω), (∀ a ∈ s, a ∈ Subring.closure A) ∧ b ∈ Subring.closure A ∧
    (∃ bl : l, (bl : Ω) = b ∧ Desingularization.IsUnitTimesMonomial C'.S C'.x bl) ∧
    ((C'.B.map l.val : Subalgebra κ Ω) : Set Ω) ⊆ Subring.closure (A ∪ (fun a => a / b) '' (s : Set Ω))

def IsHasseDerivationAlong {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (wc : Ω) (wlog : Bool)
    (DD : ℕ → Ω → Ω) : Prop :=
  (∀ g ∈ adicCompletion w S.ambientSubring, DD 0 g = g) ∧
  (∀ j, ∀ f ∈ adicCompletion w S.ambientSubring, ∀ g ∈ adicCompletion w S.ambientSubring, DD j (f + g) = DD j f + DD j g ∧
    DD j (f * g) = ∑ i ∈ Finset.range (j + 1), DD i f * DD (j - i) g) ∧
  (∀ j, ∀ g ∈ adicCompletion w S.ambientSubring, DD j g ∈ adicCompletion w S.ambientSubring) ∧
  ((wlog = true ∧ ∃ i, wc = S.boundary p w i) ∨
    (wlog = false ∧ ((∃ i, wc = ((S.y i : S.S) : Ω)) ∨ ∃ i, wc = ((S.W i : S.S) : Ω)))) ∧
  (∀ j, 1 ≤ j → ∀ t : Ω, t ≠ wc →
    ((∃ i, t = S.boundary p w i) ∨ (∃ i, t = ((S.y i : S.S) : Ω)) ∨ (∃ i, t = ((S.W i : S.S) : Ω))) → DD j t = 0) ∧
  DD 1 wc = (if wlog then wc else 1) ∧ ∀ j, 2 ≤ j → DD j wc = 0

def IsPBasisAwayFromBoundary (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {N : ℕ} (τ : Fin N → Ω) : Prop :=
  ∀ f ∈ adicCompletion w σ.centerSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w σ.centerSubring) ∧
    (∏ i, σ.ch.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p

def IsRecentreStepFull (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.kind = 0 ∧ RefinesMonomially p w σ.ch rc.Sp ∧ σ'.κ = σ.κ ∧
  (∀ i, rc.f.coeff i ∈ rc.Sp.ambientSubring) ∧
  (∃ lam : Ω, lam ≠ 0 ∧ rc.f = C lam * (minpoly (closureSubfield w (σ.l : Set Ω)) rc.c).map (closureSubfield w (σ.l : Set Ω)).subtype) ∧
  rc.f.eval rc.c = 0 ∧ (derivative rc.f).eval rc.c ≠ 0 ∧
  (∀ z, rc.f.eval z = 0 → z ≠ rc.c → w (σ.U - rc.c) < w (rc.c - z)) ∧
  w (σ.U - rc.c) < infDist w σ.U σ.l ∧
  (σ'.l : Set Ω) = (IntermediateField.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.c}) : Set Ω) ∧ σ'.U = σ.U - rc.c ∧
  (rc.Sp.ambientSubring : Set Ω) ⊆ σ'.ch.ambientSubring ∧ rc.c ∈ σ'.ch.ambientSubring ∧
  BaseLeMonomialFractionRing p w (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.c}) σ'.ch ∧
  (∀ i, IsMonomialInChart p w σ'.ch (rc.Sp.boundary p w i)) ∧ (∀ i, IsMonomialInChart p w σ'.ch ((rc.Sp.y i : rc.Sp.S) : Ω)) ∧
  (rc.c ≠ 0 → IsMonomialInChart p w σ'.ch rc.c) ∧
  (∀ i, 2 ≤ i → (hasseDeriv i rc.f).eval rc.c ≠ 0 → IsMonomialInChart p w σ'.ch ((hasseDeriv i rc.f).eval rc.c)) ∧
  IsMonomialInChart p w σ'.ch ((derivative rc.f).eval rc.c)

def IsAdjoinRootStep (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.kind = 3 ∧ RefinesMonomially p w σ.ch rc.Sp ∧ σ'.κ = σ.κ ∧ 1 ≤ rc.j ∧ rc.a ∉ σ.l ∧
  w (σ.U ^ p ^ rc.j - rc.a) < infDist w σ.U σ.l ^ p ^ rc.j ∧
  (∀ i, rc.f.coeff i ∈ rc.Sp.ambientSubring) ∧
  (∃ lam : Ω, lam ≠ 0 ∧ rc.f = C lam * (minpoly (closureSubfield w (σ.l : Set Ω)) rc.a).map (closureSubfield w (σ.l : Set Ω)).subtype) ∧
  rc.f.eval rc.a = 0 ∧ (derivative rc.f).eval rc.a ≠ 0 ∧
  (∀ z, rc.f.eval z = 0 → z ≠ rc.a → infDist w σ.U σ.l ^ p ^ rc.j ≤ w (rc.a - z)) ∧
  (σ'.l : Set Ω) = (IntermediateField.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.a}) : Set Ω) ∧ σ'.U = σ.U ∧
  (rc.Sp.ambientSubring : Set Ω) ⊆ σ'.ch.ambientSubring ∧ rc.a ∈ σ'.ch.ambientSubring ∧
  BaseLeMonomialFractionRing p w (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.a}) σ'.ch ∧
  (∀ i, IsMonomialInChart p w σ'.ch (rc.Sp.boundary p w i)) ∧ (∀ i, IsMonomialInChart p w σ'.ch ((rc.Sp.y i : rc.Sp.S) : Ω)) ∧
  IsMonomialInChart p w σ'.ch rc.a ∧
  (∀ i, 2 ≤ i → (hasseDeriv i rc.f).eval rc.a ≠ 0 → IsMonomialInChart p w σ'.ch ((hasseDeriv i rc.f).eval rc.a)) ∧
  IsMonomialInChart p w σ'.ch ((derivative rc.f).eval rc.a)

def IsRamifiedStepFull (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.kind = 1 ∧ (rc.c ≠ 0 → w (σ.U - rc.c) < w rc.c) ∧ (rc.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring ∧ 1 ≤ rc.j ∧
  w (σ.U ^ p ^ rc.j - rc.a) < infDist w σ.U σ.l ^ p ^ rc.j ∧ IsMonomialInChart p w rc.Sp (rc.a - rc.c ^ p ^ rc.j) ∧
  RefinesMonomially p w σ.ch rc.Sp ∧ rc.a ∈ σ.l ∧
  rc.c ∈ σ.l ∧ ((rc.c = 0 ∨ IsMonomialInChart p w rc.Sp rc.c) ∧ rc.c ∈ rc.Sp.ambientSubring) ∧
  w (σ.U - rc.c) = infDist w σ.U σ.l ∧ (∀ g ∈ σ.l, w (σ.U - rc.c) ≠ w g) ∧
  (∃ i : ℕ, rc.e = p ^ i ∧ 1 ≤ i) ∧ w rc.ζ = 1 ∧
  (∃ ν : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ, rc.ζ = (σ.U - rc.c) ^ rc.e / ∏ i, rc.Sp.boundary p w i ^ ν i) ∧
  Desingularization.MultiplicativelyIndependentValues w rc.xn ∧ (∀ i, w (rc.xn i) < 1) ∧
  (∀ k, ∃ (a : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ) (b : ℤ),
    rc.xn k = (∏ i, rc.Sp.boundary p w i ^ a i) * (σ.U - rc.c) ^ b) ∧
  (∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℤ), rc.Sp.boundary p w i = (∏ k, rc.xn k ^ A k) * rc.ζ ^ B) ∧
  (∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℤ), (∀ k, 1 ≤ A k) ∧ σ.U - rc.c = (∏ k, rc.xn k ^ A k) * rc.ζ ^ B) ∧
  (∀ x ∈ rc.κS, x ∈ adicCompletion w rc.Sp.ambientSubring) ∧ (∀ k, ((rc.Sp.W k : rc.Sp.S) : Ω) ∈ rc.κS) ∧
  (∀ f ∈ adicCompletion w rc.Sp.ambientSubring, ∃ g ∈ rc.κS, w (f - g) < 1) ∧
  rc.κ1 ≤ rc.κS ∧ IsTriviallyValued w rc.κ1 ∧ ThickLocalUniformization.IsFFinite rc.κ1 p ∧
  (∀ a ∈ σ.κ, ∃ b ∈ rc.κ1, w (a - b) < 1) ∧ (∀ b ∈ rc.κ1, ∃ a ∈ σ.κ, w (a - b) < 1) ∧
  (∃ G : Finset Ω, (rc.κS : Set Ω) = (IntermediateField.adjoin rc.κ1 (G : Set Ω) : Set Ω)) ∧
  (rc.l1 : Set Ω) = (IntermediateField.adjoin rc.κ1 ((rc.κS : Set Ω) ∪ Set.range rc.xn ∪
    Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) : Set Ω) ∧
  ∃ S1 : CoordinateChart p w rc.κ1 rc.l1, rc.S1 = some S1 ∧
    (∀ f : Ω, f ∈ S1.ambientSubring ↔ ∃ g ∈ Algebra.adjoin rc.κS (Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))),
      ∃ h ∈ Algebra.adjoin rc.κS (Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))),
        w h = 1 ∧ f = g / h) ∧
    (Set.range (S1.boundary p w) = Set.range rc.xn ∧
      Set.range (fun i => ((S1.y i : S1.S) : Ω)) = Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) ∧
    (∀ i, IsMonomialInCompletion w σ'.centerSubring (σ'.ch.boundary p w) (rc.Sp.boundary p w i)) ∧
    (rc.fold = false → rc.c2 ∈ rc.l1 ∧ rc.c2 ∈ σ'.ch.ambientSubring ∧ w (rc.ζ - rc.c2) < 1 ∧ σ'.κ = rc.κ1 ∧ (σ'.l : Set Ω) = rc.l1 ∧
      (S1.ambientSubring : Set Ω) ⊆ σ'.ch.ambientSubring ∧
      BaseLeMonomialFractionRing p w ((S1.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω) σ'.ch ∧
      (∀ i, IsMonomialInChart p w σ'.ch (S1.boundary p w i)) ∧ (∀ i, IsMonomialInChart p w σ'.ch ((S1.y i : S1.S) : Ω)) ∧
      (rc.c2 ≠ 0 → IsMonomialInChart p w σ'.ch rc.c2) ∧ σ'.U = rc.ζ - rc.c2) ∧
    (rc.fold = true → ∃ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p ∧ RefinesMonomially p w S1 S1p ∧
      (∀ c ∈ rc.l1, 1 ≤ w (rc.ζ - c)) ∧ 1 ≤ rc.j1 ∧ rc.a1 ∈ rc.l1 ∧ rc.a1 ∈ S1p.ambientSubring ∧
      w (rc.ζ ^ p ^ rc.j1 - rc.a1) < 1 ∧ (∀ j < rc.j1, ∀ b ∈ rc.l1, 1 ≤ w (rc.ζ ^ p ^ j - b)) ∧
      rc.w1 ∈ S1p.ambientSubring ∧ IsHasseDerivationAlong p w S1p rc.w1 rc.w1log rc.DD1 ∧ rc.h1 = rc.DD1 1 rc.a1 ∧
      rc.h1 ∈ S1p.ambientSubring ∧ w rc.h1 = 1 ∧
      (∀ g ∈ S1p.ambientSubring, ValuationHasSum w (fun i => rc.DD1 i g * rc.δ1 ^ i) (rc.sig1 g)) ∧
      (∀ f ∈ S1p.ambientSubring, ∀ g ∈ S1p.ambientSubring,
        rc.sig1 (f * g) = rc.sig1 f * rc.sig1 g ∧ rc.sig1 (f + g) = rc.sig1 f + rc.sig1 g) ∧
      rc.sig1 1 = 1 ∧
      ValuationHasSum w (fun i => rc.DD1 i rc.a1 * rc.δ1 ^ i) (rc.ζ ^ p ^ rc.j1) ∧ w rc.δ1 < 1 ∧
      w rc.δ1 * w rc.h1 = w (rc.ζ ^ p ^ rc.j1 - rc.a1) ∧
      (S1p.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring ∧
      (∀ x : Ω, x ∈ σ'.κ ↔ ∃ g ∈ rc.κ1, rc.sig1 g = x) ∧
      (σ'.l : Set Ω) = (IntermediateField.adjoin σ'.κ (rc.sig1 '' (S1p.ambientSubring : Set Ω) ∪ {rc.ζ}) : Set Ω) ∧
      (rc.w1log = false → σ'.U = rc.w1 - rc.sig1 rc.w1) ∧ (rc.w1log = true → σ'.U = rc.w1 / rc.sig1 rc.w1 - 1) ∧
      rc.sig1 '' (S1p.ambientSubring : Set Ω) ⊆ σ'.ch.ambientSubring ∧ rc.ζ ∈ σ'.ch.ambientSubring ∧
      BaseLeMonomialFractionRing p w (rc.sig1 '' ((S1p.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω) ∪ {rc.ζ}) σ'.ch ∧
      (∀ i, IsMonomialInChart p w σ'.ch (rc.sig1 (S1p.boundary p w i))) ∧ (∀ i, IsMonomialInChart p w σ'.ch (rc.sig1 ((S1p.y i : S1p.S) : Ω))) ∧
      IsMonomialInChart p w σ'.ch (rc.sig1 rc.h1))

def IsExchangeStepFull (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.kind = 2 ∧ (rc.c ≠ 0 → w (σ.U - rc.c) < w rc.c) ∧ (rc.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring ∧
  RefinesMonomially p w σ.ch rc.Sp ∧ rc.a ∈ σ.l ∧ 1 ≤ rc.j ∧
  w (σ.U ^ p ^ rc.j - rc.a) < infDist w σ.U σ.l ^ p ^ rc.j ∧
  rc.c ∈ σ.l ∧ rc.b ∈ σ.l ∧ rc.b ≠ 0 ∧ w rc.b = w (σ.U - rc.c) ∧ infDist w σ.U σ.l ≤ w rc.b ∧
  ((rc.c = 0 ∨ IsMonomialInChart p w rc.Sp rc.c) ∧ rc.c ∈ rc.Sp.ambientSubring) ∧ (IsMonomialInChart p w rc.Sp rc.b ∧ rc.b ∈ rc.Sp.ambientSubring) ∧
  IsHasseDerivationAlong p w rc.Sp (rc.wc : Ω) rc.wlog rc.DDw ∧
  (let T₁ := (σ.U - rc.c) / rc.b
   let a' := (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j
   a' ∈ rc.Sp.ambientSubring ∧ rc.h = rc.DDw 1 a' ∧ rc.h ≠ 0 ∧
   (∀ g : rc.Sp.ambientSubring, ValuationHasSum w (fun i => rc.DDw i g * rc.δ₀ ^ i) (rc.sig g)) ∧
   ValuationHasSum w (fun i => rc.DDw i a' * rc.δ₀ ^ i) (T₁ ^ p ^ rc.j) ∧
   w rc.δ₀ < w rc.h ∧ w rc.δ₀ * w rc.h = w (T₁ ^ p ^ rc.j - a') ∧
   (∀ x : Ω, x ∈ σ'.κ ↔ ∃ g : rc.Sp.ambientSubring, (g : Ω) ∈ σ.κ ∧ rc.sig g = x) ∧
   (σ'.l : Set Ω) = (IntermediateField.adjoin σ'.κ (Set.range rc.sig ∪ {T₁}) : Set Ω) ∧
   (rc.wlog = false → σ'.U = rc.wc - rc.sig rc.wc) ∧ (rc.wlog = true → σ'.U = rc.wc / rc.sig rc.wc - 1) ∧
   Set.range rc.sig ⊆ (σ'.ch.ambientSubring : Set Ω) ∧ T₁ ∈ σ'.ch.ambientSubring ∧
   BaseLeMonomialFractionRing p w ({x | ∃ g : rc.Sp.ambientSubring, (g : Ω) ∈ ((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
     rc.sig g = x} ∪ {T₁}) σ'.ch ∧
   (∀ g : rc.Sp.ambientSubring, ((∃ i, (g : Ω) = rc.Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((rc.Sp.y i : rc.Sp.S) : Ω)) →
     IsMonomialInChart p w σ'.ch (rc.sig g)) ∧
   ∃ hl : rc.Sp.ambientSubring, (hl : Ω) = rc.h ∧ IsMonomialInChart p w σ'.ch (rc.sig hl))

def IsStepFull (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  IsRecentreStepFull p w σ σ' rc ∨ IsAdjoinRootStep p w σ σ' rc ∨ IsRamifiedStepFull p w σ σ' rc ∨ IsExchangeStepFull p w σ σ' rc

def stepPairsFull (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (β β' βb : Ω) : Set (Ω × Ω) :=
  {pr | (∃ i, pr = (σ.ch.boundary p w i, 1)) ∨ (∃ i, pr = (((σ.ch.y i : σ.ch.S) : Ω), 1)) ∨
    (∃ i, pr = (rc.Sp.boundary p w i, 1)) ∨ (∃ i, pr = (((rc.Sp.y i : rc.Sp.S) : Ω), 1)) ∨ pr = (β, 1) ∨ pr = (β', 1) ∨
    (rc.kind = 0 ∧ (pr = (β', rc.c) ∨ ∃ j, 2 ≤ j ∧
      pr = (β' ^ (j - 1) * (hasseDeriv j rc.f).eval rc.c, (derivative rc.f).eval rc.c))) ∨
    (rc.kind = 1 ∧ (pr = (σ.U - rc.c, rc.c) ∨ ∃ S1 : CoordinateChart p w rc.κ1 rc.l1, rc.S1 = some S1 ∧
      ((∃ i, pr = (S1.boundary p w i, 1)) ∨ (∃ i, pr = (((S1.y i : S1.S) : Ω), 1)) ∨
        (rc.fold = true ∧ (pr = (β', rc.sig1 rc.h1) ∨ ∃ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p ∧
          ((∃ i, pr = (rc.sig1 (S1p.boundary p w i), 1)) ∨ ∃ i, pr = (rc.sig1 ((S1p.y i : S1p.S) : Ω), 1))))))) ∨
    (rc.kind = 2 ∧ (pr = (rc.b, rc.c) ∨ (∃ hl : rc.Sp.ambientSubring, (hl : Ω) = rc.h ∧ pr = (β', rc.sig hl)) ∨
      ∃ g : rc.Sp.ambientSubring, ((∃ i, (g : Ω) = rc.Sp.boundary p w i) ∨ (∃ i, (g : Ω) = ((rc.Sp.y i : rc.Sp.S) : Ω))) ∧
        pr = (rc.sig g, 1)))}

def chartPairs (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : Set (Ω × Ω) :=
  {pr | (∃ i, pr = (σ.ch.boundary p w i, 1)) ∨ (∃ i, pr = (((σ.ch.y i : σ.ch.S) : Ω), 1))}

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

structure ThickUniformizationChain (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω) where
  len : ℕ
  st : Fin (len + 1) → ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ
  rc : (i : Fin len) → StepRecord p w (st i.castSucc).toUniformizationState
  rel : ∀ i : Fin len, IsStepFull p w (st i.castSucc) (st i.succ) (rc i)

def ThickUniformizationChain.AdjoinFollowedByMatchingStep (ch : ThickUniformizationChain p w κ₀ K₀ n₀ r₀ d₀ ψ) : Prop :=
  ∀ i : Fin ch.len, (ch.rc i).kind = 3 → ∃ h : i.val + 1 < ch.len,
    ((ch.rc ⟨i.val + 1, h⟩).kind = 1 ∨ (ch.rc ⟨i.val + 1, h⟩).kind = 2) ∧
    (ch.rc ⟨i.val + 1, h⟩).j = (ch.rc i).j ∧ (ch.rc ⟨i.val + 1, h⟩).a = (ch.rc i).a

def ExistsChartedChainToZeroPotential : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ,
    ∃ ch : ThickUniformizationChain p w κ₀ K₀ (n + 1) r₀ d₀ ψ, ch.st 0 = σ ∧ (ch.st (Fin.last ch.len)).potential = 0

def ChartedClosureStableUnderStepKind (rel : ∀ {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ), StepRecord p w σ.toUniformizationState → Prop) : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    rel w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (A₀ : Subring Ω)
      (β β' βb : Ω), (A₀ : Set Ω) ⊆ adicCompletion w d.R.toSubring → RefinesStateBoundary d σ.toUniformizationState → RefinesStateBoundary d σ'.toUniformizationState →
      IsMonomialFactorOfU d σ.toUniformizationState β → IsMonomialFactorOfU d σ'.toUniformizationState β' →
      (rc.kind = 3 → βb ≠ 0 ∧ (σ.U ^ p ^ rc.j - rc.a) / βb ∈ adicCompletion w d.R.toSubring ∧
        ∀ j, 2 ≤ j → βb ^ (j - 1) * (hasseDeriv j rc.f).eval rc.a / (derivative rc.f).eval rc.a / d.boundaryProd ∈
          adicCompletion w d.R.toSubring) →
      QuotientsOfPairsIntegral d (stepPairsFull p w σ rc β β' βb) →
      StateLiesIn (monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) σ.toUniformizationState →
      StateLiesIn (monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) σ'.toUniformizationState

def ChartedClosureStableUnderStep : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsStepFull p w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (A₀ : Subring Ω)
      (β β' βb : Ω), (A₀ : Set Ω) ⊆ adicCompletion w d.R.toSubring → RefinesStateBoundary d σ.toUniformizationState → RefinesStateBoundary d σ'.toUniformizationState →
      IsMonomialFactorOfU d σ.toUniformizationState β → IsMonomialFactorOfU d σ'.toUniformizationState β' →
      (rc.kind = 3 → βb ≠ 0 ∧ (σ.U ^ p ^ rc.j - rc.a) / βb ∈ adicCompletion w d.R.toSubring ∧
        ∀ j, 2 ≤ j → βb ^ (j - 1) * (hasseDeriv j rc.f).eval rc.a / (derivative rc.f).eval rc.a / d.boundaryProd ∈
          adicCompletion w d.R.toSubring) →
      QuotientsOfPairsIntegral d (stepPairsFull p w σ rc β β' βb) →
      StateLiesIn (monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) σ.toUniformizationState →
      StateLiesIn (monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) σ'.toUniformizationState

def ChartedInitialStateInClosure : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (κ : Subfield Ω) (N : ℕ)
    (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (A₀ : Subring Ω), (A₀ : Set Ω) ⊆ adicCompletion w d.R.toSubring →
    BaseLeMonomialFractionRing p w (A₀ : Set Ω) σ.ch → σ.U ∈ A₀ → RefinesStateBoundary d σ.toUniformizationState →
    StateLiesIn (monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) σ.toUniformizationState

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

theorem chartedClosureStableUnderStep_of_stepKinds
    (ha : ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRecentreStepFull p w σ σ' rc))
    (hb : ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsAdjoinRootStep p w σ σ' rc))
    (hc : ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRamifiedStepFull p w σ σ' rc))
    (hd : ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsExchangeStepFull p w σ σ' rc)) : ChartedClosureStableUnderStep.{u} p := by
  intro Ω _ _ _ w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel
  rcases hrel with h | h | h | h
  · exact ha Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc h
  · exact hb Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc h
  · exact hc Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc h
  · exact hd Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc h

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def MonomialTransfersOfHatSubset : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) (R R' : Subring Ω) {r r' : ℕ} (x : Fin r → Ω) (x' : Fin r' → Ω),
    adicCompletion w R ⊆ adicCompletion w R' → (∀ i, IsMonomialInCompletion w R' x' (x i)) → ∀ f, IsMonomialInCompletion w R x f → IsMonomialInCompletion w R' x' f

def MonomialsTransferAlongStep : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsStepFull p w σ σ' rc → adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring ∧
      (∀ g : Ω, IsMonomialInChart p w σ.ch g → IsMonomialInCompletion w σ'.centerSubring (σ'.ch.boundary p w) g) ∧
      adicCompletion w rc.Sp.ambientSubring ⊆ adicCompletion w σ'.centerSubring ∧ ∀ g : Ω, IsMonomialInChart p w rc.Sp g → IsMonomialInCompletion w σ'.centerSubring (σ'.ch.boundary p w) g

variable {p}

noncomputable def backwardMonomial {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (β' : Ω) : Ω := by
  classical
  exact if rc.kind = 3 then β' else if rc.kind = 0 then rc.c else if rc.c ≠ 0 then rc.c
    else if rc.kind = 1 then σ.U else rc.b

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ForallStateContextOfSubfield (S : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ₀ : Subfield Ω) (K₀ : Set Ω)
    (n r₀ d₀ : ℕ) (ψ : Ω), Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
      (∃ F : Subfield Ω, (F : Set Ω) = K₀) → S Ω w κ₀ K₀ n r₀ d₀ ψ

def ExistsRecentreOrAdjoinStepFullOverField : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, 0 < σ.potential →
    ¬ StableDiscsNear w (closureSubfield w (σ.l : Set Ω)) σ.U (infDist w σ.U σ.l) →
    (∃ (σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState), IsRecentreStepFull p w σ σ' rc ∧ σ'.potential ≤ σ.potential ∧
      (σ'.potential < σ.potential ∨ σ'.degree < σ.degree)) ∨
    ∃ (σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState), IsAdjoinRootStep p w σ σ' rc ∧
      IsPrepared p w σ'.toUniformizationState rc.j rc.a ∧ σ'.potential ≤ σ.potential

def ExistsRamifiedStepFullOverField : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω),
    IsPrepared p w σ.toUniformizationState j a →
    (∃ c ∈ σ.l, w (σ.U - c) = infDist w σ.U σ.l ∧ ∀ g ∈ σ.l, w (σ.U - c) ≠ w g) →
    ∃ (σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState), IsRamifiedStepFull p w σ σ' rc ∧ rc.j = j ∧
      rc.a = a ∧ σ'.potential * p ≤ σ.potential

def ExistsExchangeStepFullOverField : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω),
    IsPrepared p w σ.toUniformizationState j a →
    ¬ (∃ c ∈ σ.l, w (σ.U - c) = infDist w σ.U σ.l ∧ ∀ g ∈ σ.l, w (σ.U - c) ≠ w g) →
    ∃ (σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState), IsExchangeStepFull p w σ σ' rc ∧ rc.j = j ∧
      rc.a = a ∧ σ'.potential * (p ^ j : ℕ) ≤ σ.potential

def ExistsAdmissibleChainToZeroPotential : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ,
    ∃ ch : ThickUniformizationChain p w κ₀ K₀ (n + 1) r₀ d₀ ψ, ch.st 0 = σ ∧ (ch.st (Fin.last ch.len)).potential = 0 ∧ ch.AdjoinFollowedByMatchingStep

def AdmissibleChainToZeroPotentialOfSteps : Prop :=
  ExistsRecentreOrAdjoinStepFullOverField.{u} p → ExistsPreparedOfDiscsStable.{u} p → ExistsRamifiedStepFullOverField.{u} p → ExistsExchangeStepFullOverField.{u} p → PotentialAndDegreeFinite.{u} p → ExistsAdmissibleChainToZeroPotential.{u} p

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def adjoinRootRecordPairs (σn : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rcn : StepRecord p w σn.toUniformizationState) (βnn : Ω) (f : Polynomial Ω) (a : Ω)
    (q : ℕ) : Set (Ω × Ω) :=
  {pr | ∃ j, 2 ≤ j ∧
    ((rcn.kind = 1 ∧ pr = ((σn.U - rcn.c) ^ (q * (j - 1)) * (hasseDeriv j f).eval a, (derivative f).eval a)) ∨
     (rcn.kind = 2 ∧ ∃ hl : rcn.Sp.ambientSubring, (hl : Ω) = rcn.h ∧
       pr = ((rcn.b ^ q * rcn.sig hl * βnn) ^ (j - 1) * (hasseDeriv j f).eval a, (derivative f).eval a)))}

def ExistsAdjoinRootRecordMonomial : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σn σnn : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (rcn : StepRecord p w σn.toUniformizationState), IsAdjoinRootStep p w σ σn rc → (IsRamifiedStepFull p w σn σnn rcn ∨ IsExchangeStepFull p w σn σnn rcn) →
    rcn.j = rc.j → rcn.a = rc.a →
    ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (βn βnn : Ω),
      RefinesStateBoundary d σn.toUniformizationState → RefinesStateBoundary d σnn.toUniformizationState → IsMonomialFactorOfU d σn.toUniformizationState βn → IsMonomialFactorOfU d σnn.toUniformizationState βnn →
      QuotientsOfPairsIntegral d (stepPairsFull p w σn rcn βn βnn 0) → QuotientsOfPairsIntegral d (adjoinRootRecordPairs p w σn rcn βnn rc.f rc.a (p ^ rc.j)) →
      QuotientsOfPairsIntegral d (chartPairs p w σnn) → QuotientsOfPairsIntegral d {(βnn, (1 : Ω))} →
      ∃ βb : Ω, βb ≠ 0 ∧ (σ.U ^ p ^ rc.j - rc.a) / βb ∈ adicCompletion w d.R.toSubring ∧
        ∀ j, 2 ≤ j → βb ^ (j - 1) * (hasseDeriv j rc.f).eval rc.a / (derivative rc.f).eval rc.a / d.boundaryProd ∈
          adicCompletion w d.R.toSubring

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
