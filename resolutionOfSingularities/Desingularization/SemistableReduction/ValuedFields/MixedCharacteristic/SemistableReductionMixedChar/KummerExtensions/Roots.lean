import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ThinThickDichotomy.HenselizationValueGroup
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.DifferenceBound
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure

section
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_primitive_root (n : ℕ) (hn : 0 < n) : ∃ ζ : k, IsPrimitiveRoot (algebraMap k Ω ζ) n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : k) := ⟨Nat.cast_ne_zero.2 hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  exact ⟨ζ, hζ.map_of_injective (algebraMap k Ω).injective⟩

theorem rootOfUnity_mem (M : IntermediateField k Ω) {n : ℕ} (hn : 0 < n) {ξ : Ω} (hξ : ξ ^ n = 1) : ξ ∈ M := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_primitive_root (k := k) (Ω := Ω) n hn
  obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  exact pow_mem (M.algebraMap_mem ζ) i

theorem isIntegral_root (M : IntermediateField k Ω) {n : ℕ} (hn : 0 < n) {b : Ω} (hpow : b ^ n ∈ M) : IsIntegral M b :=
  IsIntegral.of_pow hn (isIntegral_algebraMap (R := M) (x := ⟨b ^ n, hpow⟩))

theorem minpoly_root_eq (M : IntermediateField k Ω) {n : ℕ} (hn : n.Prime) {b : Ω} (hb : b ∉ M) (hpow : b ^ n ∈ M) :
    minpoly M b = X ^ n - C (⟨b ^ n, hpow⟩ : M) := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ M.zero_mem)
  have hirr : Irreducible (X ^ n - C (⟨b ^ n, hpow⟩ : M)) := by
    apply X_pow_sub_C_irreducible_of_prime hn
    intro γ hγ
    have h1 : (γ : Ω) ^ n = b ^ n := congrArg Subtype.val hγ
    have h2 : ((γ : Ω) / b) ^ n = 1 := by rw [div_pow, h1, div_self (pow_ne_zero _ hb0)]
    have h3 := rootOfUnity_mem M hn.pos h2
    have hγ0 : (γ : Ω) ≠ 0 := by
      intro h; rw [h, zero_pow hn.ne_zero] at h1; exact pow_ne_zero _ hb0 h1.symm
    apply hb
    have : b = (γ : Ω) / ((γ : Ω) / b) := by field_simp
    rw [this]; exact M.div_mem γ.2 h3
  symm
  apply minpoly.eq_of_irreducible_of_monic hirr _ (monic_X_pow_sub_C _ hn.ne_zero)
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  exact sub_self _

theorem conj_root_mem_roots (M : IntermediateField k Ω) {n : ℕ} (hn : n.Prime) {b : Ω} (hb : b ∉ M) (hpow : b ^ n ∈ M)
    {ξ : Ω} (hξ : ξ ^ n = 1) {h : Ω} (hh : h ∈ M) : aeval (ξ * b - h) (minpoly M (b - h)) = 0 := by
  have e : b - h = b - algebraMap M Ω ⟨h, hh⟩ := rfl
  rw [e, minpoly.sub_algebraMap, minpoly_root_eq M hn hb hpow, aeval_comp]
  simp only [map_sub, map_pow, aeval_X, aeval_C, map_add]
  change (ξ * b - h + h) ^ n - b ^ n = 0
  rw [sub_add_cancel, mul_pow, hξ, one_mul, sub_self]

theorem algEquiv_adjoin_root {w : Valuation Ω ℝ≥0} (M : IntermediateField k Ω) (hM : HasIsomorphicValueGroup w M) {n : ℕ} (hn : n.Prime) {b : Ω} (hb : b ∉ M)
    (hpow : b ^ n ∈ M) {ξ : Ω} (hξ : ξ ^ n = 1) {h : Ω} (hh : h ∈ M) : w (ξ * b - h) = w (b - h) :=
  hM _ _ ((isIntegral_root M hn.pos hpow).sub (isIntegral_algebraMap (R := M) (x := ⟨h, hh⟩))) (conj_root_mem_roots M hn hb hpow hξ hh)

end

section
variable {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

theorem henselian_root_lift (K : IntermediateField k Ω) :
    K ≤ henselizationField w K ∧ HasIsomorphicValueGroup w (henselizationField w K) ∧ (∀ c ∈ henselizationField w K, MemAlgebraicClosure w K c) ∧ ∀ T, LocalUniformization.dist w T (henselizationField w K) = LocalUniformization.dist w T K := by
  have := InfinitePerfectField.of_perfectField k
  have h := henselization_isHenselian_of_closure (k := k) w K
  have h2 := h.2.2.2 (henselizationField w K) rfl
  exact ⟨h.2.1, Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy.hasIsomorphicValueGroup_henselization _ h2.2.1, fun c hc => hc.2, h2.2.2⟩

theorem not_mem_of_dist {K : IntermediateField k Ω} {b : Ω} (h : 0 < LocalUniformization.dist w b K) : b ∉ K := fun hb => by
  have := dist_le w b K hb
  rw [sub_self, map_zero] at this
  exact absurd h (not_lt.2 this)

variable [IsAlgClosed k]

theorem wild_inv {K : IntermediateField k Ω} {n : ℕ} (hn : n.Prime) {b : Ω} (hpow : b ^ n ∈ K) (hd : 0 < LocalUniformization.dist w b K)
    {ξ : Ω} (hξ : ξ ^ n = 1) {h : Ω} (hh : h ∈ K) : w (ξ * b - h) = w (b - h) := by
  obtain ⟨h1, h2, _, h4⟩ := henselian_root_lift w K
  exact algEquiv_adjoin_root _ h2 hn (not_mem_of_dist w (by rw [h4]; exact hd)) (h1 hpow) hξ (h1 hh)

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
