import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

noncomputable abbrev extension (K : IntermediateField k Ω) (b : Ω) : IntermediateField k Ω := K ⊔ k⟮b⟯

def IsKummerPair (K : IntermediateField k Ω) (b h c : Ω) : Prop := h ∈ K ∧ c ∈ K ∧ c ≠ 0 ∧ w (b - h) ≤ w c

def IsInAdjoinRoot (K : IntermediateField k Ω) (n : ℕ) (z y : Ω) : Prop :=
  ∃ f : K[X], HasIntegralCoeffs w f ∧ f.natDegree < n ∧ aeval z f = y

noncomputable def polynomial {K : IntermediateField k Ω} (n : ℕ) (a h c : K) : K[X] :=
  C (c⁻¹ ^ n) * ((C h + C c * X) ^ n - C a)

structure IsKummer (p n : ℕ) (K : IntermediateField k Ω) (b : Ω) : Prop where
  prime : n.Prime
  pow : b ^ n ∈ K
  dist : 0 < LocalUniformization.dist w b K
  tame : n ≠ p → ∀ c ∈ K, w c ≠ w b

def minimalPolynomial (p : ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField k Ω) (b : Ω) (hb : IsKummer w p n K b) (h c : Ω) (hP : IsKummerPair w K b h c),
    minpoly K ((b - h) / c) = polynomial n ⟨b ^ n, hb.pow⟩ ⟨h, hP.1⟩ ⟨c, hP.2.1⟩ ∧
    HasIntegralCoeffs w (polynomial n (⟨b ^ n, hb.pow⟩ : K) ⟨h, hP.1⟩ ⟨c, hP.2.1⟩) ∧
    (polynomial n (⟨b ^ n, hb.pow⟩ : K) ⟨h, hP.1⟩ ⟨c, hP.2.1⟩).Monic ∧
    (polynomial n (⟨b ^ n, hb.pow⟩ : K) ⟨h, hP.1⟩ ⟨c, hP.2.1⟩).natDegree = n ∧
    aeval ((b - h) / c) (derivative (polynomial n (⟨b ^ n, hb.pow⟩ : K) ⟨h, hP.1⟩ ⟨c, hP.2.1⟩)) = n * b ^ (n - 1) / c ^ (n - 1) ∧
    (n : Ω) * b ^ (n - 1) / c ^ (n - 1) ≠ 0

def directLimit : Prop :=
  ∀ (n : ℕ) (K : IntermediateField k Ω) (b h c h' c' : Ω), IsKummerPair w K b h c → IsKummerPair w K b h' c' → w c' ≤ w c →
    (∃ e ∈ K, ∃ d ∈ K, w e ≤ 1 ∧ w d ≤ 1 ∧ (b - h) / c = e + d * ((b - h') / c')) ∧
    ∀ y, IsInAdjoinRoot w K n ((b - h) / c) y → IsInAdjoinRoot w K n ((b - h') / c') y

def generator (p : ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField k Ω) (b : Ω), IsKummer w p n K b → ∀ y ∈ extension K b, w y ≤ 1 →
    ∃ h c, IsKummerPair w K b h c ∧ IsInAdjoinRoot w K n ((b - h) / c) y

def degree (p : ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField k Ω) (b : Ω), IsKummer w p n K b → ∀ s : Finset Ω, (∀ y ∈ s, y ∈ extension K b ∧ w y ≤ 1) →
    ∀ h₀ c₀, IsKummerPair w K b h₀ c₀ →
      ∃ h c, IsKummerPair w K b h c ∧ w c ≤ w c₀ ∧ (w b ≤ 1 → w c₀ ≤ 1 → w h ≤ 1) ∧ ∀ y ∈ s, IsInAdjoinRoot w K n ((b - h) / c) y

def simpleGenerator (p : ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField k Ω) (b : Ω), IsKummer w p n K b → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.simpleGenerator w K (extension K b)

def standardPresentation (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) : Prop :=
  minimalPolynomial (k := k) w p ∧ directLimit (k := k) w ∧ generator (k := k) w p ∧ degree (k := k) w p ∧ simpleGenerator (k := k) w p

def allRoots : Prop := SemistableReductionMixedChar.{u} fun p k _ Ω _ _ w => standardPresentation k Ω w p

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
