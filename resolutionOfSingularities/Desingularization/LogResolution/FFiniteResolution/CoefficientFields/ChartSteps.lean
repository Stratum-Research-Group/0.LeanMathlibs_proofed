import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

noncomputable def CoordinateChart.absoluteCoords {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Ω :=
  Fin.append (Fin.append (S.boundary p w) (fun i => ((S.y i : S.S) : Ω))) (fun i => ((S.W i : S.S) : Ω))

def IsAbsoluteCoordinate {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (wc : Ω) (wlog : Bool) : Prop :=
  (wlog = true ∧ ∃ i, wc = S.boundary p w i) ∨
    (wlog = false ∧ ((∃ i, wc = ((S.y i : S.S) : Ω)) ∨ ∃ i, wc = ((S.W i : S.S) : Ω)))

def IsCoordPBasis {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) : Prop :=
  PBasisAndFrobeniusFiniteness.PSpansWithin p (S.ambientSubring : Set Ω) (S.absoluteCoords p w) ∧
    ∀ a : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → Ω, (∀ I, a I ∈ S.ambientSubring) →
      ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) I * a I ^ p = 0 → ∀ I, a I = 0

end

def ExistsHasseOperatorsPreservingChartRing : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
    ∀ (S : CoordinateChart p w κ l), IsCoordPBasis p w S → ∀ (wc : Ω) (wlog : Bool), IsAbsoluteCoordinate p w S wc wlog →
    ∃ DD : ℕ → Ω → Ω, IsHasseDerivationAlong p w S wc wlog DD ∧ ∀ i, ∀ g ∈ S.ambientSubring, DD i g ∈ S.ambientSubring

def NewtonUniqueRootOnDisc : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (c : ℕ → Ω) (T : Ω) (H : ℝ≥0), 0 < H → H ≤ 1 → w (c 1) = H → (∀ i, 2 ≤ i → w (c i) ≤ 1) →
    w (c 0 - T) < H ^ 2 →
    ∃ δ : Ω, w δ * H = w (c 0 - T) ∧ ValuationHasSum w (fun i => c i * δ ^ i) T ∧
      ∀ δ' : Ω, w δ' < H → ValuationHasSum w (fun i => c i * δ' ^ i) T → δ' = δ

def ExistsTwistedRingHom : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (S : CoordinateChart p w κ l) (wc : Ω) (wlog : Bool)
      (DD : ℕ → Ω → Ω), IsHasseDerivationAlong p w S wc wlog DD → (∀ i, ∀ g ∈ S.ambientSubring, DD i g ∈ S.ambientSubring) →
    ∀ δ : Ω, w δ < 1 →
      ∃ σ : S.ambientSubring →+* Ω, (∀ g : S.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (σ g)) ∧
        ∀ g : S.ambientSubring, w (σ g - g) ≤ w δ

def ExistsChartOverAlgebraWithMonomials : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω),
    ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) → Desingularization.MonomialChartUniformization κ (Desingularization.restrict w l) →
    ∀ (A : Subalgebra κ Ω) (Ψ : Finset Ω), A.FG → (∀ a ∈ A, a ∈ l ∧ w a ≤ 1) →
      (∀ f ∈ l, ∃ a ∈ A, ∃ b ∈ A, f = a / b) →
      (∀ g ∈ Ψ, g ∈ l ∧ g ≠ 0) →
      ∃ C : CoordinateChart p w κ l, BaseLeMonomialFractionRing p w (A : Set Ω) C ∧ (∀ a ∈ A, a ∈ C.ambientSubring) ∧ ∀ g ∈ Ψ, IsMonomialInChart p w C g

def DistToAlgebraicNotAttained : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ),
    (∃ F : Subfield Ω, (F : Set Ω) = K₀) →
    ∀ τ : Ω, IsIntegral (closureSubfield w (σ.l : Set Ω)) τ →
      (⨅ τ' : {z : Ω // IsIntegral (closureSubfield w (σ.l : Set Ω)) z}, w (σ.U - τ')) < w (σ.U - τ)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def IsRamifiedCase (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : Prop :=
  ∃ c ∈ σ.l, w (σ.U - c) = infDist w σ.U σ.l ∧ ∀ g ∈ σ.l, w (σ.U - c) ≠ w g

def RecentreStepData (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.kind = 0 ∧ RefinesMonomially p w σ.ch rc.Sp ∧ (∀ i, rc.f.coeff i ∈ rc.Sp.ambientSubring) ∧
  (∃ lam : Ω, lam ≠ 0 ∧ rc.f = C lam * (minpoly (closureSubfield w (σ.l : Set Ω)) rc.c).map (closureSubfield w (σ.l : Set Ω)).subtype) ∧
  rc.f.eval rc.c = 0 ∧ (derivative rc.f).eval rc.c ≠ 0 ∧
  (∀ z, rc.f.eval z = 0 → z ≠ rc.c → w (σ.U - rc.c) < w (rc.c - z)) ∧
  w (σ.U - rc.c) < infDist w σ.U σ.l

def AdjoinRootStepData (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.kind = 3 ∧ RefinesMonomially p w σ.ch rc.Sp ∧ 1 ≤ rc.j ∧ rc.a ∉ σ.l ∧
  w (σ.U ^ p ^ rc.j - rc.a) < infDist w σ.U σ.l ^ p ^ rc.j ∧
  (∀ i, rc.f.coeff i ∈ rc.Sp.ambientSubring) ∧
  (∃ lam : Ω, lam ≠ 0 ∧ rc.f = C lam * (minpoly (closureSubfield w (σ.l : Set Ω)) rc.a).map (closureSubfield w (σ.l : Set Ω)).subtype) ∧
  rc.f.eval rc.a = 0 ∧ (derivative rc.f).eval rc.a ≠ 0 ∧
  (∀ z, rc.f.eval z = 0 → z ≠ rc.a → infDist w σ.U σ.l ^ p ^ rc.j ≤ w (rc.a - z)) ∧
  infDist w σ.U (IntermediateField.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.a}) : Set Ω) = infDist w σ.U σ.l ∧
  (∀ j' < rc.j, 1 ≤ j' → ∀ b ∈ IntermediateField.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.a}),
    infDist w σ.U σ.l ^ p ^ j' ≤ w (σ.U ^ p ^ j' - b)) ∧
  StableDiscsNear w (closureSubfield w (IntermediateField.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.a}) : Set Ω)) σ.U (infDist w σ.U σ.l)

def ExchangeStepData (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.kind = 2 ∧ rc.j = j ∧ rc.a = a ∧ RefinesMonomially p w σ.ch rc.Sp ∧ rc.a ∈ σ.l ∧ 1 ≤ rc.j ∧
  w (σ.U ^ p ^ rc.j - rc.a) < infDist w σ.U σ.l ^ p ^ rc.j ∧
  rc.c ∈ σ.l ∧ rc.b ∈ σ.l ∧ rc.b ≠ 0 ∧ w rc.b = w (σ.U - rc.c) ∧ infDist w σ.U σ.l ≤ w rc.b ∧
  IsHasseDerivationAlong p w rc.Sp (rc.wc : Ω) rc.wlog rc.DDw ∧
  (let T₁ := (σ.U - rc.c) / rc.b
   let a' := (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j
   a' ∈ rc.Sp.ambientSubring ∧ rc.h = rc.DDw 1 a' ∧ rc.h ≠ 0 ∧
   (∀ g : rc.Sp.ambientSubring, ValuationHasSum w (fun i => rc.DDw i g * rc.δ₀ ^ i) (rc.sig g)) ∧
   ValuationHasSum w (fun i => rc.DDw i a' * rc.δ₀ ^ i) (T₁ ^ p ^ rc.j) ∧
   w rc.δ₀ < w rc.h ∧ w rc.δ₀ * w rc.h = w (T₁ ^ p ^ rc.j - a'))

end

def ExistsRecentreOrAdjoinData : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, 0 < σ.potential →
    ¬ StableDiscsNear w (closureSubfield w (σ.l : Set Ω)) σ.U (infDist w σ.U σ.l) →
    (∃ rc : StepRecord p w σ.toUniformizationState, RecentreStepData p w σ rc) ∨ ∃ rc : StepRecord p w σ.toUniformizationState, AdjoinRootStepData p w σ rc

def UnstableDiscsSuccessor : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    0 < σ.potential → ¬ StableDiscsNear w (closureSubfield w (σ.l : Set Ω)) σ.U (infDist w σ.U σ.l) → RecentreStepData p w σ rc →
    ∃ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, IsRecentreStepFull p w σ σ' rc ∧ σ'.potential ≤ σ.potential ∧
      (σ'.potential < σ.potential ∨ σ'.degree < σ.degree)

def PreparedSuccessor : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    0 < σ.potential → AdjoinRootStepData p w σ rc →
    ∃ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, IsAdjoinRootStep p w σ σ' rc ∧ IsPrepared p w σ'.toUniformizationState rc.j rc.a ∧
      σ'.potential ≤ σ.potential

variable {p}

theorem existsRecentreOrAdjoinOverField_of_unstableDiscsSuccessor_of_preparedSuccessor (hD : ExistsRecentreOrAdjoinData.{u} p) (ha : UnstableDiscsSuccessor.{u} p) (hb : PreparedSuccessor.{u} p) : ExistsRecentreOrAdjoinStepFullOverField.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ hpos hns
  rcases hD Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ hpos hns with h | h
  · refine h.elim fun rc hrc => ?_
    refine (ha Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ rc hpos hns hrc).elim fun σ' h' => ?_
    exact Or.inl ⟨σ', rc, h'⟩
  · refine h.elim fun rc hrc => ?_
    refine (hb Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ rc hpos hrc).elim fun σ' h' => ?_
    exact Or.inr ⟨σ', rc, h'⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def HasMonomialFrobeniusExpansion {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (Ψ : ℕ → Ω) (c b a : Ω) (j : ℕ) :
    Prop :=
  c ∈ S.ambientSubring ∧ b ∈ S.ambientSubring ∧
  ∃ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω),
    IsMonomialInCompletion w S.ambientSubring (S.boundary p w) ψ0 ∧
    (∀ i, uu i ∈ adicCompletion w S.ambientSubring) ∧ w (uu 0) = 1 ∧ (∀ i, 1 ≤ i → w (uu i) < 1) ∧
    Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0) ∧
    (∀ k i, (Pk k).coeff i ∈ adicCompletion w S.ambientSubring) ∧ (∀ k, (Pk k).natDegree < p ^ j) ∧
    (∀ k, K < k → Pk k = 0) ∧ (Pk K).Monic ∧
    (∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun i => Ψ i * (c + b * z) ^ i)
        (ψ0 * sU * ∑ k ∈ Finset.range (K + 1), (Pk k).eval z * (z ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) ^ k)) ∧
    ∀ k i, (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval ((a - c ^ p ^ j) / b ^ p ^ j) = 0 ∨
      IsMonomialInCompletion w S.ambientSubring (S.boundary p w) ((Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval
        ((a - c ^ p ^ j) / b ^ p ^ j))

def RamifiedStepData (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.kind = 1 ∧ rc.j = j ∧ rc.a = a ∧ RefinesMonomially p w σ.ch rc.Sp ∧ rc.a ∈ σ.l ∧
  rc.c ∈ σ.l ∧ w (σ.U - rc.c) = infDist w σ.U σ.l ∧ (∀ g ∈ σ.l, w (σ.U - rc.c) ≠ w g) ∧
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
    (rc.fold = false → rc.c2 ∈ rc.l1 ∧ w (rc.ζ - rc.c2) < 1) ∧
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
      ∃ Ψζ : ℕ → Ω, (∀ i, Ψζ i ∈ adicCompletion w S1.ambientSubring) ∧ ValuationHasSum w (fun i => Ψζ i * rc.ζ ^ i) ψ ∧
        HasMonomialFrobeniusExpansion p w S1p Ψζ 0 1 rc.a1 rc.j1)

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsCoefficientField : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (S : CoordinateChart p w κ l), ThickLocalUniformization.IsFFinite κ p → IsTriviallyValued w κ →
    IsCoordPBasis p w S →
    ∃ (κS κ1 : Subfield Ω), (∀ x ∈ κS, x ∈ adicCompletion w S.ambientSubring) ∧ (∀ k, ((S.W k : S.S) : Ω) ∈ κS) ∧
      (∀ f ∈ adicCompletion w S.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) ∧ κ1 ≤ κS ∧ IsTriviallyValued w κ1 ∧ ThickLocalUniformization.IsFFinite κ1 p ∧
      (∀ a ∈ κ, ∃ b ∈ κ1, w (a - b) < 1) ∧ (∀ b ∈ κ1, ∃ a ∈ κ, w (a - b) < 1) ∧
      ∃ G : Finset Ω, (κS : Set Ω) = (IntermediateField.adjoin κ1 (G : Set Ω) : Set Ω)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def HassePreservingTwistNearId (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  (∀ i, ∀ g ∈ rc.Sp.ambientSubring, rc.DDw i g ∈ rc.Sp.ambientSubring) ∧ ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀

end

def ExistsRefinedChartWithMonomials : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
    Desingularization.MonomialChartUniformization κ (Desingularization.restrict w l) → ∀ (S : CoordinateChart p w κ l) (G M : Finset Ω), (∀ g ∈ G, g ∈ l ∧ w g ≤ 1) →
      (∀ m ∈ M, m ∈ l ∧ m ≠ 0) →
      ∃ S' : CoordinateChart p w κ l, RefinesMonomially p w S S' ∧ (∀ g ∈ G, g ∈ S'.ambientSubring) ∧ ∀ m ∈ M, IsMonomialInChart p w S' m

def ChartCoordsArePBasis : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω),
    ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ∀ S : CoordinateChart p w κ l, IsCoordPBasis p w S

def FirstHasseOperatorIsDerivation : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω)
    (S : CoordinateChart p w κ l) (wc : Ω) (wlog : Bool) (DD : ℕ → Ω → Ω), IsHasseDerivationAlong p w S wc wlog DD →
    (∀ i, ∀ g ∈ S.ambientSubring, DD i g ∈ S.ambientSubring) →
    ∃ D : Derivation ℤ l l, ∀ g : l, (g : Ω) ∈ S.ambientSubring → ((D g : l) : Ω) = DD 1 g

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def ExchangeStepDataWithRecord (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  ExchangeStepData p w σ j a rc ∧ (rc.c ≠ 0 → w (σ.U - rc.c) < w rc.c) ∧ (rc.c = 0 ∨ IsMonomialInChart p w rc.Sp rc.c) ∧
    IsMonomialInChart p w rc.Sp rc.b

def RamifiedStepDataWithRecord (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  RamifiedStepData p w σ j a rc ∧ (rc.c ≠ 0 → w (σ.U - rc.c) < w rc.c) ∧ (rc.c = 0 ∨ IsMonomialInChart p w rc.Sp rc.c) ∧
    IsMonomialInChart p w rc.Sp (rc.a - rc.c ^ p ^ rc.j) ∧
    (rc.fold = true → ∀ S1 : CoordinateChart p w rc.κ1 rc.l1, rc.S1 = some S1 →
      ∃ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p ∧ RefinesMonomially p w S1 S1p ∧ rc.h1 ∈ S1p.ambientSubring)

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
