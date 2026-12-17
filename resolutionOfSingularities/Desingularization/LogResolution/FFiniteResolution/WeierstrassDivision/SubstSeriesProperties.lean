import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesDefs

universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

open Filter Topology

variable {Ω : Type u} [NontriviallyNormedField Ω] (F₁ : Subfield Ω)

def TriviallyValuedLeCoefficientField : Prop :=
  ∀ F₀ : Subfield Ω, (∀ x ∈ F₀, x ≠ 0 → ‖x‖ = 1) → ∃ F : Subfield Ω, F₀ ≤ F ∧ IsCoefficientField F

def ContainsConstantsAndVariables : Prop :=
  ∀ a : ℕ, (∀ c : Ω, ‖c‖ ≤ 1 → MemIntegralSubstSeries F₁ (MvPowerSeries.C c : MvPowerSeries (Fin a) Ω)) ∧
    (∀ H : MvPowerSeries (Fin a) F₁, MemIntegralSubstSeries F₁ (mapCoeffField F₁ H)) ∧
    ∀ i, MemIntegralSubstSeries F₁ (MvPowerSeries.X i : MvPowerSeries (Fin a) Ω)

def EvalSummableRingHom : Prop :=
  ∀ (a : ℕ) (z : Fin a → Ω), z ∈ OpenUnitPolydisc a →
    (∀ f, MemSubstSeries F₁ f → Summable fun m : Fin a →₀ ℕ => MvPowerSeries.coeff m f * ∏ i, z i ^ m i) ∧
    eval (1 : MvPowerSeries (Fin a) Ω) z = 1 ∧
    (∀ f g, MemSubstSeries F₁ f → MemSubstSeries F₁ g → eval (f + g) z = eval f z + eval g z ∧ eval (f * g) z = eval f z * eval g z) ∧
    (∀ c : Ω, eval (MvPowerSeries.C c : MvPowerSeries (Fin a) Ω) z = c) ∧
    ∀ i, eval (MvPowerSeries.X i : MvPowerSeries (Fin a) Ω) z = z i

def EvalLipschitzBoundNonneg : Prop :=
  ∀ (a : ℕ) (f : MvPowerSeries (Fin a) Ω), MemIntegralSubstSeries F₁ f → ∀ z ∈ OpenUnitPolydisc a, ‖eval f z‖ ≤ 1 ∧
    ∀ z' ∈ OpenUnitPolydisc a, ∀ δ : ℝ, 0 ≤ δ → (∀ i, ‖z' i - z i‖ ≤ δ) → ‖eval f z' - eval f z‖ ≤ δ

def NonzeroReductionSupNormOne : Prop :=
  ∀ (a : ℕ) (f : MvPowerSeries (Fin a) Ω) (H : MvPowerSeries (Fin a) F₁), MemIntegralSubstSeries F₁ f → ReducesTo F₁ f H → H ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∃ z ∈ OpenUnitPolydisc a, 1 - ε < ‖eval f z‖

def WeierstrassDivisionExists : Prop :=
  ∀ (a : ℕ) (f g : MvPowerSeries (Fin (a + 1)) Ω) (H : MvPowerSeries (Fin (a + 1)) F₁) (D : ℕ),
    MemIntegralSubstSeries F₁ f → MemIntegralSubstSeries F₁ g → ReducesTo F₁ f H → IsRegularInLastVar H D →
    ∃ q r, MemIntegralSubstSeries F₁ q ∧ MemIntegralSubstSeries F₁ r ∧ DegreeLtInLastVar r D ∧ g = q * f + r

def WeierstrassDivisionUnique : Prop :=
  ∀ (a : ℕ) (f q r : MvPowerSeries (Fin (a + 1)) Ω) (H : MvPowerSeries (Fin (a + 1)) F₁) (D : ℕ),
    MemIntegralSubstSeries F₁ f → ReducesTo F₁ f H → IsRegularInLastVar H D → MemSubstSeries F₁ q → MemSubstSeries F₁ r → DegreeLtInLastVar r D → q * f + r = 0 →
    q = 0 ∧ r = 0

def WeierstrassPreparation : Prop :=
  ∀ (a : ℕ) (f : MvPowerSeries (Fin (a + 1)) Ω), MemSubstSeries F₁ f → f ≠ 0 →
    ∃ (c : Ω) (A : Matrix (Fin (a + 1)) (Fin (a + 1)) F₁) (H : MvPowerSeries (Fin (a + 1)) F₁) (D : ℕ),
      c ≠ 0 ∧ IsUnit A ∧ MemIntegralSubstSeries F₁ (c • linearSubst (A.map (↑)) f) ∧ ReducesTo F₁ (c • linearSubst (A.map (↑)) f) H ∧
        IsRegularInLastVar H D

def LinearSubstPreserves : Prop :=
  ∀ (a : ℕ) (A : Matrix (Fin a) (Fin a) F₁), IsUnit A → ∀ f : MvPowerSeries (Fin a) Ω,
    (MemSubstSeries F₁ f → MemSubstSeries F₁ (linearSubst (A.map (↑)) f)) ∧ (MemIntegralSubstSeries F₁ f → MemIntegralSubstSeries F₁ (linearSubst (A.map (↑)) f)) ∧
    ∀ z ∈ OpenUnitPolydisc a, MemSubstSeries F₁ f → eval (linearSubst (A.map (↑)) f) z = eval f (fun i => ∑ j, (A i j : Ω) * z j)

variable {F₁}

def SubstSeriesNoetherian (hS : SubstSeriesIsSubring F₁) : Prop := ∀ a : ℕ, IsNoetherianRing (substSeries F₁ hS a)

noncomputable def idealZeroLocus (hS : SubstSeriesIsSubring F₁) {a : ℕ}
    (I : Ideal (substSeries F₁ hS a)) : Set (Fin a → Ω) :=
  zeroLocus (Subtype.val '' (I : Set (substSeries F₁ hS a)))

def MaximalIdealsEvalKernels (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ a : ℕ, (∀ m : Ideal (substSeries F₁ hS a), m.IsMaximal → ∃ z ∈ OpenUnitPolydisc a, ∀ f : substSeries F₁ hS a, f ∈ m ↔ eval (f : MvPowerSeries (Fin a) Ω) z = 0) ∧
    ∀ z ∈ OpenUnitPolydisc a, ∃ m : Ideal (substSeries F₁ hS a), m.IsMaximal ∧ ∀ f : substSeries F₁ hS a, f ∈ m ↔ eval (f : MvPowerSeries (Fin a) Ω) z = 0

def NoetherNormalization (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)), q.IsPrime → ∃ (d : ℕ) (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁),
    IsUnit A ∧
    (∀ g : MvPowerSeries (Fin d) Ω, MemSubstSeries F₁ g → ∀ x : substSeries F₁ hS a, (x : MvPowerSeries (Fin a) Ω) =
        linearSubst (A.map (↑)) (embedFirstVars h g) → x ∈ q → g = 0) ∧
    ∃ s : Finset (substSeries F₁ hS a), ∀ f : substSeries F₁ hS a, ∃ (c : substSeries F₁ hS a → MvPowerSeries (Fin d) Ω)
      (y : substSeries F₁ hS a → substSeries F₁ hS a), (∀ x, MemSubstSeries F₁ (c x)) ∧
      (∀ x, (y x : MvPowerSeries (Fin a) Ω) = linearSubst (A.map (↑)) (embedFirstVars h (c x))) ∧ f - ∑ x ∈ s, y x * x ∈ q

def IsolatedZerosFinite (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (I : Ideal (substSeries F₁ hS a)), {z | IsIsolatedZero (Subtype.val '' (I : Set (substSeries F₁ hS a))) z}.Finite

variable (F₁) in
def ScaleTranslateClosed : Prop :=
  ∀ a : ℕ, (∀ (H : MvPowerSeries (Fin a) F₁) (lam : Fin a → Ω), (∀ i, ‖lam i‖ ≤ 1) →
      MemIntegralSubstSeries F₁ (fun m => MvPowerSeries.coeff m (mapCoeffField F₁ H) * ∏ i, lam i ^ m i : MvPowerSeries (Fin a) Ω)) ∧
    ∀ z ∈ OpenUnitPolydisc a, ∀ f : MvPowerSeries (Fin a) Ω,
      let g : MvPowerSeries (Fin a) Ω := fun m => ∑' n : Fin a →₀ ℕ,
        MvPowerSeries.coeff (m + n) f * ((∏ i, ((m i + n i).choose (m i) : Ω)) * ∏ i, z i ^ n i)
      (MemSubstSeries F₁ f → MemSubstSeries F₁ g) ∧ (MemIntegralSubstSeries F₁ f → MemIntegralSubstSeries F₁ g) ∧
      ∀ w ∈ OpenUnitPolydisc a, MemSubstSeries F₁ f → eval g w = eval f (fun i => w i + z i)

def HasDimension (hS : SubstSeriesIsSubring F₁) {a : ℕ} (q : Ideal (substSeries F₁ hS a)) (d : ℕ) : Prop :=
  ∃ (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁), IsUnit A ∧
    (∀ g : MvPowerSeries (Fin d) Ω, MemSubstSeries F₁ g → ∀ x : substSeries F₁ hS a, (x : MvPowerSeries (Fin a) Ω) =
        linearSubst (A.map (↑)) (embedFirstVars h g) → x ∈ q → g = 0) ∧
    ∃ s : Finset (substSeries F₁ hS a), ∀ f : substSeries F₁ hS a, ∃ (c : substSeries F₁ hS a → MvPowerSeries (Fin d) Ω)
      (y : substSeries F₁ hS a → substSeries F₁ hS a), (∀ x, MemSubstSeries F₁ (c x)) ∧
      (∀ x, (y x : MvPowerSeries (Fin a) Ω) = linearSubst (A.map (↑)) (embedFirstVars h (c x))) ∧ f - ∑ x ∈ s, y x * x ∈ q

def PrimeHasDimensionExists (hS : SubstSeriesIsSubring F₁) : Prop := ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)), q.IsPrime → ∃ d, HasDimension hS q d
def HasDimensionUnique (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)) (d d' : ℕ), q.IsPrime → HasDimension hS q d → HasDimension hS q d' → d = d'
def HasDimensionZeroIsMaximal (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)), q.IsPrime → HasDimension hS q 0 → q.IsMaximal

def SubstSeriesIntegrallyClosed (hS : SubstSeriesIsSubring F₁) : Prop := ∀ a : ℕ, IsIntegrallyClosed (substSeries F₁ hS a)

variable (F₁) in
def IntegralOfBoundedByOne : Prop :=
  ∀ (a : ℕ) (f : MvPowerSeries (Fin a) Ω), MemSubstSeries F₁ f → (∀ z ∈ OpenUnitPolydisc a, ‖eval f z‖ ≤ 1) → MemIntegralSubstSeries F₁ f

def ZeroLocusUnionPrimes (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (I : Ideal (substSeries F₁ hS a)), ∃ P : Finset (Ideal (substSeries F₁ hS a)), (∀ p ∈ P, p.IsPrime ∧ I ≤ p) ∧
    idealZeroLocus hS I = ⋃ p ∈ P, idealZeroLocus hS p

def NotMaximalOfTwoZeros (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)) (z z' : Fin a → Ω), q.IsPrime → z ∈ idealZeroLocus hS q → z' ∈ idealZeroLocus hS q →
    z ≠ z' → ¬ q.IsMaximal

def PosHasDimNoIsolatedZero (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)) (d : ℕ), q.IsPrime → HasDimension hS q d → 0 < d →
    ∀ z, ¬ IsIsolatedZero (Subtype.val '' (q : Set (substSeries F₁ hS a))) z

def HasDimTwoCutNoIsolatedZero (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)) (d : ℕ), q.IsPrime → HasDimension hS q d → 2 ≤ d →
    ∀ (h : substSeries F₁ hS a) (z : Fin a → Ω), z ∈ idealZeroLocus hS q → eval (h : MvPowerSeries (Fin a) Ω) z = 0 →
      ¬ IsIsolatedZero (Subtype.val '' (q : Set (substSeries F₁ hS a)) ∪ {(h : MvPowerSeries (Fin a) Ω)}) z

def HasDimOneLogRatioBounded (hS : SubstSeriesIsSubring F₁) : Prop :=
  ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)), q.IsPrime → HasDimension hS q 1 →
    ∀ (c c' : Fin a → F₁) (zs : ℕ → Fin a → Ω), (∀ ν, zs ν ∈ idealZeroLocus hS q) →
      (∀ ν, linearForm (fun i => (c i : Ω)) (zs ν) ≠ 0) → (∀ ν, linearForm (fun i => (c' i : Ω)) (zs ν) ≠ 0) →
      Tendsto (fun ν => ‖linearForm (fun i => (c i : Ω)) (zs ν)‖) atTop (𝓝 1) →
      Tendsto (fun ν => ‖linearForm (fun i => (c' i : Ω)) (zs ν)‖) atTop (𝓝 1) →
      ∃ C : ℝ, ∀ᶠ ν in atTop, Real.log ‖linearForm (fun i => (c' i : Ω)) (zs ν)‖ /
        Real.log ‖linearForm (fun i => (c i : Ω)) (zs ν)‖ ≤ C

variable (F₁) in
def SubstSeriesBaseProperties : Prop :=
  ContainsConstantsAndVariables F₁ ∧ ScaleTranslateClosed F₁ ∧ EvalSummableRingHom F₁ ∧ EvalLipschitzBoundNonneg F₁ ∧ NonzeroReductionSupNormOne F₁ ∧ WeierstrassDivisionExists F₁ ∧ WeierstrassDivisionUnique F₁ ∧
    WeierstrassPreparation F₁ ∧ LinearSubstPreserves F₁

def SubstSeriesRingProperties (hS : SubstSeriesIsSubring F₁) : Prop :=
  SubstSeriesNoetherian hS ∧ PrimeHasDimensionExists hS ∧ HasDimensionUnique hS ∧ HasDimensionZeroIsMaximal hS ∧ MaximalIdealsEvalKernels hS ∧ SubstSeriesIntegrallyClosed hS ∧ IntegralOfBoundedByOne F₁

variable (F₁)

def NoetherianOfBase : Prop := ∀ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ → SubstSeriesNoetherian hS
def HasDimensionPropertiesOfNoetherian : Prop :=
  ∀ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ → SubstSeriesNoetherian hS → PrimeHasDimensionExists hS ∧ HasDimensionUnique hS ∧ HasDimensionZeroIsMaximal hS
def MaximalIdealsOfHasDimension : Prop :=
  ∀ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ → SubstSeriesNoetherian hS → PrimeHasDimensionExists hS → HasDimensionZeroIsMaximal hS → MaximalIdealsEvalKernels hS
def IntegrallyClosedOfBase : Prop :=
  ∀ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ → SubstSeriesNoetherian hS → PrimeHasDimensionExists hS → MaximalIdealsEvalKernels hS → SubstSeriesIntegrallyClosed hS
def IntegralOfBoundedByOneOfBase : Prop := SubstSeriesBaseProperties F₁ → IntegralOfBoundedByOne F₁
def ZeroLocusPropertiesOfRingProperties : Prop := ∀ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ → SubstSeriesRingProperties hS → ZeroLocusUnionPrimes hS ∧ NotMaximalOfTwoZeros hS
def IsolatedZerosFiniteOfRingProperties : Prop := ∀ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ → SubstSeriesRingProperties hS → IsolatedZerosFinite hS ∧ PosHasDimNoIsolatedZero hS
def HasDimTwoCutNoIsolatedZeroOfRingProperties : Prop := ∀ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ → SubstSeriesRingProperties hS → PosHasDimNoIsolatedZero hS → HasDimTwoCutNoIsolatedZero hS
def HasDimOneLogRatioBoundedOfRingProperties : Prop := ∀ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ → SubstSeriesRingProperties hS → HasDimOneLogRatioBounded hS

def SubstSeriesZeroLocusHasDimProperties : Prop :=
  ∃ hS : SubstSeriesIsSubring F₁, SubstSeriesBaseProperties F₁ ∧ SubstSeriesRingProperties hS ∧ ZeroLocusUnionPrimes hS ∧ NotMaximalOfTwoZeros hS ∧ IsolatedZerosFinite hS ∧
    PosHasDimNoIsolatedZero hS ∧ HasDimTwoCutNoIsolatedZero hS ∧ HasDimOneLogRatioBounded hS

theorem substSeriesZeroLocusHasDim_of_ringProperties (hS : SubstSeriesIsSubring F₁) (hB : SubstSeriesBaseProperties F₁) (hN : NoetherianOfBase F₁) (hFO : HasDimensionPropertiesOfNoetherian F₁)
    (hM : MaximalIdealsOfHasDimension F₁) (hNo : IntegrallyClosedOfBase F₁) (hI : IntegralOfBoundedByOneOfBase F₁) (hZ : ZeroLocusPropertiesOfRingProperties F₁) (h1 : IsolatedZerosFiniteOfRingProperties F₁)
    (h2 : HasDimTwoCutNoIsolatedZeroOfRingProperties F₁) (h3 : HasDimOneLogRatioBoundedOfRingProperties F₁) : SubstSeriesZeroLocusHasDimProperties F₁ := by
  have hNs : SubstSeriesNoetherian hS := hN hS hB
  have hF : PrimeHasDimensionExists hS ∧ HasDimensionUnique hS ∧ HasDimensionZeroIsMaximal hS := hFO hS hB hNs
  have hMa : MaximalIdealsEvalKernels hS := hM hS hB hNs hF.1 hF.2.2
  have hMid : SubstSeriesRingProperties hS := ⟨hNs, hF.1, hF.2.1, hF.2.2, hMa, hNo hS hB hNs hF.1 hMa, hI hB⟩
  have hS1 := h1 hS hB hMid
  have hZs := hZ hS hB hMid
  exact ⟨hS, hB, hMid, hZs.1, hZs.2, hS1.1, hS1.2, h2 hS hB hMid hS1.2, h3 hS hB hMid⟩

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
