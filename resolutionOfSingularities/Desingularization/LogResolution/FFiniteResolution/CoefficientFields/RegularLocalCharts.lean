import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ValuedFieldDefs
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def adicCompletion (R : Subring Ω) : Set Ω :=
  {f | ∃ r : ℕ → R, (∀ N, r (N + 1) - r N ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ N) ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - r N) < ε}

def IsMonomialInCompletion (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) (f : Ω) : Prop :=
  ∃ e : Ω, e ∈ adicCompletion w R ∧ e ≠ 0 ∧ e⁻¹ ∈ adicCompletion w R ∧ ∃ a : Fin r → ℤ, f = e * ∏ i, x i ^ a i

def monomialFractionClosure (A : Set Ω) (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) : Set Ω :=
  {f | f ∈ adicCompletion w R ∧ ∀ j : ℕ, ∃ a ∈ A, ∃ m ∈ A, IsMonomialInCompletion w R x m ∧ a / m ∈ adicCompletion w R ∧
    (f - a / m) / (∏ i, x i) ^ j ∈ adicCompletion w R}

noncomputable def closureSubfield (S : Set Ω) : Subfield Ω :=
  Subfield.closure {f | ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ S, w (f - g) < ε}

end

def PIndependentWithin (p : ℕ) {Ω : Type u} [Field Ω] (S : Set Ω) {n : ℕ} (t : Fin n → Ω) : Prop :=
  ∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ S) → ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p = 0 → ∀ I, a I = 0

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

structure RegularLocalChartData (κ : Subfield Ω) {n : ℕ} (τ : Fin n → Ω) where
  κ'' : Subfield Ω
  R : Subalgebra κ'' Ω
  r : ℕ
  c : ℕ
  x : Fin r → R
  y : Fin c → R
  triv : IsTriviallyValued w κ''
  res : (∀ a : κ, ∃ b : κ'', w ((a : Ω) - b) < 1) ∧ ∀ b : κ'', ∃ a : κ, w ((a : Ω) - b) < 1
  reg : IsRegularLocalRing R
  eft : Algebra.EssFiniteType κ'' R
  dom : ∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)
  rsp : Ideal.span (Set.range (Fin.append x y)) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = r + c
  s : ℕ
  W : Fin s → R
  resP : ThickLocalUniformization.IsPBasis p (fun k => IsLocalRing.residue R (W k))
  rpos : 0 < r
  val : Desingularization.MultiplicativelyIndependentValues w (fun i => ((x i : R) : Ω))
  inv : ∀ f ∈ adicCompletion w R.toSubring, ∃ (K : ℕ) (a : (Fin n → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w R.toSubring) ∧
    (∏ i, ((x i : R) : Ω)) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p

def IsAdjoinModel (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) :
    Prop :=
  ∃ (Al : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (T' : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)),
    Al.FG ∧ (∀ g ∈ Al, ((g : Ω)) ∈ l ∧ w g ≤ 1) ∧ (∀ f ∈ l, ∃ a ∈ Al, ∃ b ∈ Al, f = (a : Ω) / b) ∧
    w (T' : Ω) < 1 ∧ (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) = l ⊔ κ⟮T⟯ ∧
    ∀ g, g ∈ A₀ ↔ g ∈ Al ⊔ Algebra.adjoin κ {T'}

def HasRankAndResidueCoords {κ : Subfield Ω} (K : IntermediateField κ Ω) {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  d.r = Desingularization.rationalRank (Desingularization.restrict w K) ∧ ∃ W' : Fin (Desingularization.residueTrdeg κ (Desingularization.restrict w K)) → d.R,
    ∀ P : MvPolynomial (Fin (Desingularization.residueTrdeg κ (Desingularization.restrict w K))) d.κ'', P ≠ 0 →
      w (MvPolynomial.aeval (fun i => ((W' i : d.R) : Ω)) P) = 1

def CoordsIsPBasisOfClosure {κ : Subfield Ω} (K : IntermediateField κ Ω) {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  let t : Fin (d.r + d.c + d.s) → Ω := Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω))
  PBasisAndFrobeniusFiniteness.PSpansWithin p (closureSubfield w (K : Set Ω) : Set Ω) t ∧ PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) t

end

variable (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def LocalUniformizationOfMonomialCharts : Prop :=
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    Transcendental l T → ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮T⟯)) → Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ⟮T⟯) →
    (∀ A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), IsAdjoinModel w κ l T A₀ → ∀ ψ ∈ A₀, ψ ≠ 0 →
      ∃ (R : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (x : Fin (Desingularization.rationalRank (Desingularization.restrict w (l ⊔ κ⟮T⟯))) → R),
        Desingularization.IsValuationChart (Desingularization.restrict w (l ⊔ κ⟮T⟯)) R x ∧ A₀ ≤ R ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w (l ⊔ κ⟮T⟯)) A₀ R x ∧ Desingularization.IsUnitTimesMonomial R x ψ) →
    Desingularization.MonomialChartUniformization κ (Desingularization.restrict w (l ⊔ κ⟮T⟯))

def ExistsRegularChartInClosure : Prop :=
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (n : ℕ), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    Algebra.trdeg κ l = n → Transcendental l T → ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮T⟯)) →
    Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ⟮T⟯) → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), IsAdjoinModel w κ l T A₀ → ∀ ψ ∈ A₀, ψ ≠ 0 →
      ∃ (N : ℕ) (τ : Fin N → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))),
        (∀ i, τ i ∈ A₀) ∧ ThickLocalUniformization.IsPBasis p τ ∧ (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) ∧
        CoordsIsPBasisOfClosure p w (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) d ∧ HasRankAndResidueCoords p w (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) d ∧
        (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) d.R.toSubring
          (fun i => ((d.x i : d.R) : Ω))) ∧
        IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (ψ : Ω)

def ExistsChartDenMonomialOfLiesInClosure : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      ∀ ψ ∈ A₀, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (ψ : Ω) →
      ∃ (R : Subalgebra κ K) (x : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → R),
        Desingularization.IsValuationChart (Desingularization.restrict w K) R x ∧ A₀ ≤ R ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w K) A₀ R x ∧ Desingularization.IsUnitTimesMonomial R x ψ

def AdjoinModelFiniteIntegral : Prop :=
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω), Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → Transcendental l T →
    Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w (l ⊔ κ⟮T⟯)) ∧
    ∀ A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), IsAdjoinModel w κ l T A₀ →
      A₀.FG ∧ (∀ f : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) ∧
        ∀ g ∈ A₀, w (g : Ω) ≤ 1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def IsPSpanningMultiplier {κ : Type u} [Field κ] {K : Type u} [Field K] [Algebra κ K] (A₀ : Subalgebra κ K) {N : ℕ} (τ : Fin N → K)
    (b₀ : K) : Prop :=
  b₀ ∈ A₀ ∧ b₀ ≠ 0 ∧ ∀ a ∈ A₀, ∃ c : (Fin N → Fin p) → K, (∀ I, c I ∈ A₀) ∧
    b₀ ^ p * a = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * c I ^ p

variable (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ExistsRegularChartInClosureWithMultiplier : Prop :=
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (n : ℕ), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    Algebra.trdeg κ l = n → Transcendental l T → ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮T⟯)) →
    Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ⟮T⟯) → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), IsAdjoinModel w κ l T A₀ → ∀ ψ ∈ A₀, ψ ≠ 0 →
      ∃ (N : ℕ) (τ : Fin N → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))),
        (∀ i, τ i ∈ A₀) ∧ ThickLocalUniformization.IsPBasis p τ ∧ (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) ∧
        CoordsIsPBasisOfClosure p w (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) d ∧ HasRankAndResidueCoords p w (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) d ∧
        (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) d.R.toSubring
          (fun i => ((d.x i : d.R) : Ω))) ∧
        IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (ψ : Ω) ∧
        ∃ b₀ : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), IsPSpanningMultiplier p A₀ τ b₀ ∧
          IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)

def ExistsChartDenMonomialOfMultiplier : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∀ ψ ∈ A₀, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (ψ : Ω) →
      ∃ (R : Subalgebra κ K) (x : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → R),
        Desingularization.IsValuationChart (Desingularization.restrict w K) R x ∧ A₀ ≤ R ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w K) A₀ R x ∧ Desingularization.IsUnitTimesMonomial R x ψ

variable {p Ω w}

theorem localUniformizationAdjoinTranscendental_of_chartWithMultiplier (hR : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → LocalUniformizationOfMonomialCharts p Ω w)
    (hM : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsRegularChartInClosureWithMultiplier p Ω w)
    (hC : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsChartDenMonomialOfMultiplier p Ω w)
    (hA : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → AdjoinModelFiniteIntegral Ω w) :
    ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ThickLocalUniformization.LocalUniformizationAdjoinTranscendental p Ω w := by
  intro Ω _ _ _ w hc κ l T n hκ hl hn hT hth hrs hE
  refine hR Ω w hc κ l T hκ hl hT hth hrs fun A₀ hA₀ ψ hψ hψ0 => ?_
  have h := hM Ω w hc κ l T n hκ hl hn hT hth hrs hE A₀ hA₀ ψ hψ hψ0
  refine h.elim fun N h => h.elim fun τ h => h.elim fun d hd => ?_
  have h0 := hA Ω w hc κ l T hl hT
  have h1 := h0.2 A₀ hA₀
  exact hC Ω w hc κ (l ⊔ κ⟮T⟯) hκ h0.1 hth A₀ h1.1 h1.2.1 h1.2.2 N τ d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.2 ψ hψ hd.2.2.2.2.2.2.1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
