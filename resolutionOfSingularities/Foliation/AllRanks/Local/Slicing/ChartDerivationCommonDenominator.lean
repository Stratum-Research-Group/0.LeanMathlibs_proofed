import Foliation.AllRanks.Local.Slicing.ConjugatedDerivationDenominators
import Foliation.AllRanks.Local.Slicing.HenselizationDerivations
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts

variable {k EH : Type u} [Field k] [CharZero k] [Field EH] [Algebra k EH]

theorem derivation_mapsTo_hensOrigin (κ : IntermediateField k EH) (O : Subalgebra k EH) {V : Type*} (y : V → O)
    (hH : IsHenselizationAtOrigin κ O y) {d : ℕ} (tt : Fin d → EH) (htt : ∀ j, tt j ∈ κ)
    (halg : ∀ c ∈ κ, IsAlgebraic (IntermediateField.adjoin k (Set.range tt)) c) (Δ : Derivation k EH EH)
    (ht : ∀ j, Δ (tt j) ∈ O) (hy : ∀ v, Δ (y v) ∈ O) : ∀ z ∈ O, Δ z ∈ O := by
  have hκO : ∀ x ∈ κ, x ∈ O := hH.1
  have hK0 : IntermediateField.adjoin k (Set.range tt) ≤ derivationPreimageSubfield Δ κ O hκO := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact ⟨htt j, ht j⟩
  apply derivation_mem_of_isHenselizationAtOrigin κ O y hH Δ _ hy
  intro c hc
  exact derivation_mem_of_isAlgebraic_subfield Δ κ O hκO _ hK0 c hc (halg c hc)

theorem exists_common_denominator_derivation (κ : IntermediateField k EH) (O : Subalgebra k EH) {V : Type*} [Fintype V] (y : V → O)
    (hH : IsHenselizationAtOrigin κ O y) {d : ℕ} (tt : Fin d → EH) (htt : ∀ j, tt j ∈ κ)
    (halg : ∀ c ∈ κ, IsAlgebraic (IntermediateField.adjoin k (Set.range tt)) c) (θ : Derivation k EH EH)
    (hθ : ∀ z ∈ O, θ z ∈ IntermediateField.adjoin k (O : Set EH)) {ι : Type*} [Fintype ι] (bd : ι → O)
    (hbd : ∀ b, (bd b : EH) ≠ 0) :
    ∃ c ∈ O, c ≠ 0 ∧ (∀ z ∈ O, (c • θ) z ∈ O) ∧ ∀ b, ∃ w ∈ O, (c • θ) (bd b) = bd b * w := by
  classical
  have hκO : ∀ x ∈ κ, x ∈ O := hH.1
  let x : Fin d ⊕ V → EH := Sum.elim (fun j => θ (tt j)) (fun v => θ (y v))
  have hx : ∀ i, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x i * b = a := by
    rintro (j | v)
    · exact exists_den_of_mem_adjoin O (hθ _ (hκO _ (htt j)))
    · exact exists_den_of_mem_adjoin O (hθ _ (y v).2)
  obtain ⟨c0, hc0, hc00, hc0x⟩ := exists_common_denominator O x hx
  have hΔ0 : ∀ z ∈ O, (c0 • θ) z ∈ O := by
    apply derivation_mapsTo_hensOrigin κ O y hH tt htt halg
    · intro j; exact hc0x (.inl j)
    · intro v; exact hc0x (.inr v)
  set p : EH := ∏ b, (bd b : EH) with hpdef
  have hp : p ∈ O := O.prod_mem fun b _ => (bd b).2
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hbd b
  refine ⟨p * c0, O.mul_mem hp hc0, mul_ne_zero hp0 hc00, fun z hz => ?_, fun b => ?_⟩
  · rw [mul_smul, Derivation.smul_apply, smul_eq_mul]
    exact O.mul_mem hp (hΔ0 z hz)
  · refine ⟨(∏ b' ∈ Finset.univ.erase b, (bd b' : EH)) * (c0 • θ) (bd b),
      O.mul_mem (O.prod_mem fun b' _ => (bd b').2) (hΔ0 _ (bd b).2), ?_⟩
    rw [mul_smul, Derivation.smul_apply, smul_eq_mul, hpdef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    ring

theorem derivation_mem_fractionField_of_algebraic (O : Subalgebra k EH) (K0 : IntermediateField k EH)
    (hK0 : K0 ≤ IntermediateField.adjoin k (O : Set EH)) (θ : Derivation k EH EH) (hθK0 : ∀ x ∈ K0, θ x ∈ K0)
    (halg : ∀ z ∈ O, IsAlgebraic K0 z) : ∀ z ∈ O, θ z ∈ IntermediateField.adjoin k (O : Set EH) := by
  set L := IntermediateField.adjoin k (O : Set EH)
  have hLL : ∀ x ∈ L, x ∈ L.toSubalgebra := fun x hx => hx
  have h : K0 ≤ derivationPreimageSubfield θ L L.toSubalgebra hLL := fun x hx => ⟨hK0 hx, hK0 (hθK0 x hx)⟩
  intro z hz
  exact derivation_mem_of_isAlgebraic_subfield θ L L.toSubalgebra hLL K0 h z (IntermediateField.subset_adjoin k _ hz) (halg z hz)

theorem hensOrigin_var_ne_zero (κ : IntermediateField k EH) (O : Subalgebra k EH) {V : Type} [Finite V] (y : V → O)
    (hH : IsHenselizationAtOrigin κ O y) (v : V) : (y v : EH) ≠ 0 := by
  obtain ⟨-, -, -, -, hUP⟩ := hH
  haveI : HenselianLocalRing (MvPowerSeries V κ) := Curves.Local.Derivations.mvPowerSeries_henselian V κ
  have hXm : ∀ w, (MvPowerSeries.X w : MvPowerSeries V κ) ∈ IsLocalRing.maximalIdeal (MvPowerSeries V κ) := by
    intro w
    rw [Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X]; exact Ideal.subset_span ⟨w, rfl⟩
  obtain ⟨ψ, ⟨-, hψy⟩, -⟩ := hUP (MvPowerSeries V κ) (fun w => MvPowerSeries.X w) hXm
  intro h0
  have h1 : y v = 0 := Subtype.ext h0
  have := hψy v
  rw [h1, map_zero] at this
  have h2 := congrArg (MvPowerSeries.coeff (Finsupp.single v 1)) this
  classical
  simp [MvPowerSeries.coeff_X] at h2

end Foliation.AllRanks.Local.Slicing
