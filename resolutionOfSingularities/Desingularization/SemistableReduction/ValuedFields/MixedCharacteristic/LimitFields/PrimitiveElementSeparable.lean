import Mathlib
open IntermediateField

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem finite_of_algDependent {KK LL : IntermediateField k Ω} (hKL : KK ≤ LL)
    (hfin : ∃ m : ℕ, ∀ x : Fin (m + 1) → Ω, (∀ i, x i ∈ LL) →
      ∃ c : Fin (m + 1) → Ω, (∀ i, c i ∈ KK) ∧ c ≠ 0 ∧ ∑ i, c i * x i = 0) :
    FiniteDimensional KK (extendScalars hKL) := by
  obtain ⟨m, hm⟩ := hfin
  have hr : Module.rank KK (extendScalars hKL) ≤ (m : ℕ) := by
    refine rank_le fun s hs => ?_
    by_contra hcard
    rw [not_le] at hcard
    let f : Fin (m + 1) ↪ s :=
      (Fin.castLEEmb (by rw [Fintype.card_coe]; omega)).trans
        (Fintype.equivFin s).symm.toEmbedding
    have hli := hs.comp f f.injective
    obtain ⟨c, hc, hc0, hsum⟩ :=
      hm (fun i => ((f i : extendScalars hKL) : Ω)) (fun i => (f i : extendScalars hKL).2)
    have h0 := Fintype.linearIndependent_iff.1 hli (fun i => ⟨c i, hc i⟩) (by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, ← hsum]
      simp [Algebra.smul_def])
    exact hc0 (funext fun i => congrArg Subtype.val (h0 i))
  letI : Module.Free KK (extendScalars hKL) := Module.Free.of_divisionRing _ _
  exact Module.rank_lt_aleph0_iff.1 (hr.trans_lt Cardinal.natCast_lt_aleph0)

theorem isSeparable_of_powerBasis (p : ℕ) [Fact p.Prime] [CharP k p] {KK LL : IntermediateField k Ω}
    (hKL : KK ≤ LL)
    [FiniteDimensional KK (extendScalars hKL)] {ι : Type*} [Fintype ι] (mo : ι → Ω)
    (hmo : ∀ a, mo a ∈ KK)
    (hgen : ∀ z ∈ LL, ∃ c : ι → Ω, (∀ a, c a ∈ LL) ∧ z = ∑ a, c a ^ p * mo a) :
    Algebra.IsSeparable KK (extendScalars hKL) := by
  have : CharP (extendScalars hKL) p :=
    charP_of_injective_algebraMap (algebraMap k (extendScalars hKL)).injective p
  rw [← Algebra.FormallyUnramified.iff_isSeparable]
  constructor
  have hD : ∀ x : extendScalars hKL, KaehlerDifferential.D KK (extendScalars hKL) x = 0 := by
    intro x
    obtain ⟨c, hc, hx⟩ := hgen x x.2
    have hx' : x = ∑ a, (⟨c a, hc a⟩ : extendScalars hKL) ^ p *
        algebraMap KK (extendScalars hKL) ⟨mo a, hmo a⟩ := by
      apply Subtype.ext
      rw [hx]
      simp
    rw [hx', map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add, Derivation.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul (extendScalars hKL), CharP.cast_eq_zero, zero_smul, smul_zero]
  have htop := KaehlerDifferential.span_range_derivation KK (extendScalars hKL)
  have hbot : Submodule.span (extendScalars hKL)
      (Set.range (KaehlerDifferential.D KK (extendScalars hKL))) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact hD x
  rw [hbot] at htop
  exact (Submodule.subsingleton_iff _).1 (subsingleton_of_bot_eq_top htop)

theorem exists_primitiveElement {KK LL : IntermediateField k Ω} (hKL : KK ≤ LL)
    [FiniteDimensional KK (extendScalars hKL)]
    [Algebra.IsSeparable KK (extendScalars hKL)] :
    ∃ θ₀ : Ω, adjoin KK {θ₀} = extendScalars hKL := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element KK (extendScalars hKL)
  refine ⟨α, ?_⟩
  rw [← lift_adjoin_simple, hα, lift_top]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
