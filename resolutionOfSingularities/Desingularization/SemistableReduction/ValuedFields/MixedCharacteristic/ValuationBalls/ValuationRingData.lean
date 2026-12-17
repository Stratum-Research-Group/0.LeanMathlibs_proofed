import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.SquareRootNorm
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltSubring.CompletedAlgebraicClosureTilt
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.GoodBasis
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

section
variable (p : ℕ) [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) [MixedCharValuedField p w]

variable {p w} in
theorem valuation_le_one_of_half {x a : Ω} (hx : w x ≤ 1) (h : w (x - a) ≤ tiltToQuotient p w) : w a ≤ 1 := by
  have e : a = x - (x - a) := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le hx (h.trans sqrtNormP_lt_one.le))

def valuationBoundTower (F : ℕ → IntermediateField k Ω) : Subring (tiltIntegers p w) where
  carrier := {z | ∀ N, ∃ a ∈ F N, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w}
  mul_mem' := by
    intro x y hx hy N
    obtain ⟨a, ha, h1⟩ := hx N
    obtain ⟨b, hb, h2⟩ := hy N
    refine ⟨a * b, (F N).mul_mem ha hb, ?_⟩
    have : (pthRoot N (x * y) : Ω) - a * b = ((pthRoot N x : Ω) - a) * (pthRoot N y : Ω) + a * ((pthRoot N y : Ω) - b) := by
      rw [root_mul]; push_cast; ring
    rw [this]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (norm_root_le_one N y)).trans h1
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (valuation_le_one_of_half (norm_root_le_one N x) h1)).trans h2
  one_mem' := fun N => ⟨1, (F N).one_mem, by simp⟩
  add_mem' := by
    intro x y hx hy N
    obtain ⟨a, ha, h1⟩ := hx N
    obtain ⟨b, hb, h2⟩ := hy N
    refine ⟨a + b, (F N).add_mem ha hb, ?_⟩
    have : (pthRoot N (x + y) : Ω) - (a + b) = ((pthRoot N (x + y) : Ω) - ((pthRoot N x : Ω) + (pthRoot N y : Ω))) +
      (((pthRoot N x : Ω) - a) + ((pthRoot N y : Ω) - b)) := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le ((root_add_le N x y).trans norm_p_le_sqrtNormP)
      ((w.map_add _ _).trans (max_le h1 h2)))
  zero_mem' := fun N => ⟨0, (F N).zero_mem, by simp⟩
  neg_mem' := by
    intro x hx N
    obtain ⟨a, ha, h1⟩ := hx N
    refine ⟨-a, (F N).neg_mem ha, ?_⟩
    have : (pthRoot N (-x) : Ω) - -a = ((pthRoot N (-x) : Ω) + (pthRoot N x : Ω)) - ((pthRoot N x : Ω) - a) := by ring
    rw [this]
    exact (w.map_sub _ _).trans (max_le ((root_neg_le N x).trans norm_p_le_sqrtNormP) h1)

variable {p w} in
theorem boundedSubring_mono {F G : ℕ → IntermediateField k Ω} (h : ∀ N, F N ≤ G N) : valuationBoundTower p w F ≤ valuationBoundTower p w G :=
  fun _ hz N => let ⟨a, ha, h'⟩ := hz N; ⟨a, h N ha, h'⟩

variable {p w} in
noncomputable def tauPow {n : ℕ} (τb : Fin n → tiltIntegers p w) (N : ℕ) : Fin n → Ω := fun i => (pthRoot N (τb i) : Ω)

variable {p w} in
noncomputable def level (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) : ℕ → IntermediateField k Ω
  | 0 => L
  | N + 1 => sumNorm (level L τb N) (tauPow τb (N + 1))

def constantBound (k : Type u) [Field k] [Algebra k Ω] : Subring (tiltIntegers p w) := valuationBoundTower p w fun _ => (⊥ : IntermediateField k Ω)

variable {p w} in
noncomputable def valuationBound (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) : Subring (tiltIntegers p w) := valuationBoundTower p w (level L τb)

variable {p w} in
noncomputable def valuationBoundMonomial (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (M : ℕ) : Subring (tiltIntegers p w) :=
  valuationBoundTower p w fun N => level L τb (M + N)

variable {p w} in
noncomputable def limitValuation (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) : Subring (tiltIntegers p w) :=
  valuationBoundTower p w fun _ => ⨆ M, level L τb M

noncomputable def fractionTower (k : Type u) [Field k] [Algebra k Ω] (R : Subring (tiltIntegers p w)) :
    IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) :=
  IntermediateField.adjoin (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) '' (R : Set (tiltIntegers p w)))

variable {p w} in
noncomputable def lattice (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) :
    IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) := fractionTower p w k (valuationBound L τb)

variable {p w} in
noncomputable def latticeLimit (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) :
    IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) := fractionTower p w k (limitValuation L τb)

variable {p w} in
noncomputable def monomialBound {n : ℕ} (τb : Fin n → tiltIntegers p w) (M : ℕ) {q : ℕ} (a : Fin n → Fin q) : tiltMaximalIdeal p w :=
  algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) (∏ i, tiltPthRoot M (τb i) ^ (a i : ℕ))

end

section
variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

def denseGenerationOf (w : Valuation Ω ℝ≥0) (p : ℕ) (L : IntermediateField k Ω) {n : ℕ} (τ τ₁ : Fin n → Ω) (E E₁ : ℝ≥0)
    (d : Fin n → Derivation k L L) (d₁ : Fin n → Derivation k (sumNorm L τ₁) (sumNorm L τ₁)) : Prop :=
  GoodFrame w (sumNorm L τ₁) τ₁ E₁ d₁ ∧
    (∀ (i : Fin n) (h : L) (h' : sumNorm L τ₁), (h' : Ω) = h →
      ((d₁ i h' : sumNorm L τ₁) : Ω) = (p : Ω) * ((d i h : L) : Ω)) ∧
    ∀ (i : Fin n) (x : (Fin n → Fin p) → L) (z : sumNorm L τ₁) (y : L), (z : Ω) = xCoord τ₁ x →
      (y : Ω) = yCoord τ x →
      w (((d₁ i z : sumNorm L τ₁) : Ω) ^ p - ((d i y : L) : Ω)) ≤ w (p : Ω) * E ^ constantSeq p n * w (y : Ω)

structure Tower (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (E : ℝ≥0) (Es : ℕ → ℝ≥0)
    (d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)) : Prop where
  small : E ^ constantSeq p n * tiltToQuotient p w < 1
  E0 : Es 0 = E
  Esucc : ∀ N, Es (N + 1) ^ p = Es N
  frame : ∀ N, GoodFrame w (level L τb N) (tauPow τb N) (Es N) (d N)
  existsSemistableLocally : ∀ N, ExistsSemistableModelLocally w p (level L τb N) (tauPow τb N) (tauPow τb (N + 1)) (Es N)
  existsSemistableGlobally : ∀ N, ExistsSemistableModelGlobally w p (level L τb N) (tauPow τb N) (tauPow τb (N + 1)) (Es N) (tiltToQuotient p w)
  denseGeneration : ∀ N, denseGenerationOf w p (level L τb N) (tauPow τb N) (tauPow τb (N + 1)) (Es N) (Es (N + 1)) (d N) (d (N + 1))

end

section
variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

structure ValuationRingData (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) : Prop where
  base : constantBound p w k ≤ valuationBound L τb
  tau : ∀ i, τb i ∈ valuationBound L τb
  closed : ∀ z, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ valuationBound L τb, tiltValuation p w (z - y) < ε) → z ∈ valuationBound L τb
  valring : ∀ z ∈ valuationBound L τb, ∀ z' ∈ valuationBound L τb, tiltValuation p w z ≤ tiltValuation p w z' → ∃ u ∈ valuationBound L τb, z = z' * u
  onto : ∀ N, ∀ a ∈ level L τb N, w a ≤ 1 → ∃ z ∈ valuationBound L τb, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w
  ker : ∀ N, ∀ z ∈ valuationBound L τb, w (pthRoot N z : Ω) ≤ tiltToQuotient p w ↔ tiltValuation p w z ≤ tiltToQuotient p w ^ p ^ N
  ker0 : ∀ ϖc ∈ constantBound p w k, tiltValuation p w ϖc = tiltToQuotient p w → ∀ z ∈ valuationBound L τb, w (untilt p w z) ≤ tiltToQuotient p w →
    ∃ u ∈ valuationBound L τb, z = ϖc * u
  varpi : ∃ ϖc ∈ constantBound p w k, untilt p w ϖc ^ 2 = (p : Ω)
  values : ∀ t : ℝ≥0, (∃ z ∈ valuationBound L τb, tiltValuation p w z = t) ↔ ∃ a ∈ L, w a ≤ 1 ∧ w a = t
  res : (∀ z ∈ valuationBound L τb, ∃ a ∈ L, w (untilt p w z - a) < 1) ∧
    ∀ a ∈ L, w a ≤ 1 → ∃ z ∈ valuationBound L τb, w (untilt p w z - a) < 1

structure DerivationBasis (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (E : ℝ≥0) : Prop where
  der : ∃ (t : Fin n → lattice L τb) (d : Fin n → Derivation (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (lattice L τb) (lattice L τb)),
    (∀ i, (t i : tiltMaximalIdeal p w) = algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) (τb i)) ∧
    (∀ i j, d i (t j) = if i = j then t j else 0) ∧
    ∀ i (g : lattice L τb), tiltFieldValuation p w (d i g : tiltMaximalIdeal p w) ≤ E * tiltFieldValuation p w (g : tiltMaximalIdeal p w)
  gen : ∀ z ∈ lattice L τb, ∃ c : (Fin n → Fin p) → tiltMaximalIdeal p w, (∀ a, c a ∈ lattice L τb) ∧ z = ∑ a, c a ^ p * monomialBound τb 0 a
  indep : ∀ c : (Fin n → Fin p) → tiltMaximalIdeal p w, (∀ a, c a ∈ lattice L τb) → ∑ a, c a ^ p * monomialBound τb 0 a = 0 → c = 0

structure ProjectiveDenseGenerators (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (E : ℝ≥0) : Prop where
  onto : ∀ a ∈ ⨆ M, level L τb M, w a ≤ 1 → ∃ z ∈ limitValuation L τb, w (untilt p w z - a) ≤ tiltToQuotient p w
  root : ∀ M z, z ∈ valuationBoundMonomial L τb M ↔ z ^ p ^ M ∈ valuationBound L τb
  dense : ∀ z ∈ limitValuation L τb, ∀ ε : ℝ≥0, 0 < ε → ∃ M, ∃ y ∈ valuationBoundMonomial L τb M, tiltValuation p w (z - y) < ε
  gen : ∀ M, ∀ x ∈ fractionTower p w k (valuationBoundMonomial L τb M), ∃ c : (Fin n → Fin (p ^ M)) → tiltMaximalIdeal p w, (∀ a, c a ∈ lattice L τb) ∧
    x = ∑ a, c a * monomialBound τb M a
  indep : ∀ M, ∀ c : (Fin n → Fin (p ^ M)) → tiltMaximalIdeal p w, (∀ a, c a ∈ lattice L τb) → ∑ a, c a * monomialBound τb M a = 0 → c = 0
  proj : ∃ P : tiltMaximalIdeal p w → tiltMaximalIdeal p w,
    (∀ x ∈ latticeLimit L τb, P x ∈ lattice L τb ∧ tiltFieldValuation p w (P x) ≤ E ^ n * tiltFieldValuation p w x) ∧
    (∀ x ∈ latticeLimit L τb, ∀ y ∈ latticeLimit L τb, P (x + y) = P x + P y) ∧
    (∀ x ∈ lattice L τb, P x = x) ∧
    ∀ x ∈ lattice L τb, ∀ (M : ℕ) (a : Fin n → Fin (p ^ M)), (∃ i, (a i : ℕ) ≠ 0) → P (x * monomialBound τb M a) = 0

end

def valuationRingDataOfSemistable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
    (w : Valuation Ω ℝ≥0) [MixedCharValuedField p w] (L : IntermediateField k Ω) (n : ℕ) (τb : Fin n → tiltIntegers p w) (E : ℝ≥0) (Es : ℕ → ℝ≥0)
    (d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)), Tower L τb E Es d →
    ValuationRingData L τb ∧ DerivationBasis L τb E ∧ ProjectiveDenseGenerators L τb E

def towerOfSemistable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) [MixedCharValuedField p w]
    (L : IntermediateField k Ω) (n : ℕ) (τb : Fin n → tiltIntegers p w) (E : ℝ≥0) (d₀ : Fin n → Derivation k L L),
    GoodBasisData w L (tauPow τb 0) E d₀ → GoodFrame w L (tauPow τb 0) E d₀ → E ^ constantSeq p n * tiltToQuotient p w < 1 →
    (∀ (M : IntermediateField k Ω) (τ τ₁ : Fin n → Ω) (E' : ℝ≥0) (d : Fin n → Derivation k M M),
      GoodBasisData w M τ E' d → (∀ i, τ₁ i ^ p = τ i) → E' ^ constantSeq p n * tiltToQuotient p w < 1 → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis.ExistsSemistableReduction w p M τ τ₁ E' (tiltToQuotient p w) d) →
    (∀ (M : IntermediateField k Ω) (τ τ₁ : Fin n → Ω) (E' E₁ : ℝ≥0) (d : Fin n → Derivation k M M)
      (d₁ : Fin n → Derivation k (sumNorm M τ₁) (sumNorm M τ₁)), GoodBasisData w M τ E' d → (∀ i, τ₁ i ^ p = τ i) →
      GoodFrame w (sumNorm M τ₁) τ₁ E₁ d₁ → GoodBasisData w (sumNorm M τ₁) τ₁ E₁ d₁) →
    ∃ (Es : ℕ → ℝ≥0) (d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)), d 0 = d₀ ∧ Tower L τb E Es d

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
