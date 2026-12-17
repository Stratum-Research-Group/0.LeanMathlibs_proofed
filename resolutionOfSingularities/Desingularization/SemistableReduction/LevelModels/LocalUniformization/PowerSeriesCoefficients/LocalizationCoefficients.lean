import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RadicalCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffLifting
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem coe_ne_zero_of_not_mem {A : Subalgebra vk.integer K} {p : Ideal A} {c : A} (hc : c ∉ p) : (c : K) ≠ 0 := by
  intro h
  apply hc
  have : c = 0 := Subtype.ext h
  rw [this]; exact p.zero_mem

theorem exists_eq_div_of_mem_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : x ∈ localizationAt A p) :
    ∃ b c : A, c ∉ p ∧ x = (b : K) / c := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, hc, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, c, hc, by simp⟩
  | algebraMap r => exact ⟨algebraMap vk.integer A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, c, hc, rfl⟩ := hx
    obtain ⟨b', c', hc', rfl⟩ := hy
    refine ⟨b * c' + b' * c, c * c', fun h => (hp.mem_or_mem h).elim hc hc', ?_⟩
    push_cast
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem hc) (coe_ne_zero_of_not_mem hc')]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨b, c, hc, rfl⟩ := hx
    obtain ⟨b', c', hc', rfl⟩ := hy
    refine ⟨b * b', c * c', fun h => (hp.mem_or_mem h).elim hc hc', ?_⟩
    push_cast
    rw [div_mul_div_comm]

theorem isUnitIn_localizationAt_iff {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    IsUnitIn (localizationAt A p) (a : K) ↔ a ∉ p := by
  constructor
  · rintro ⟨-, ha0, hinv⟩ hap
    obtain ⟨b, c, hc, he⟩ := exists_eq_div_of_mem_localizationAt hp hinv
    have hc0 := coe_ne_zero_of_not_mem hc
    have e : (c : K) = a * b := by
      rw [eq_div_iff hc0] at he
      calc (c : K) = a * ((a : K)⁻¹ * c) := by field_simp
        _ = a * b := by rw [he]
    have e' : c = a * b := Subtype.ext (by push_cast; exact e)
    exact hc (e' ▸ p.mul_mem_right b hap)
  · intro hap
    refine ⟨Algebra.subset_adjoin (Or.inl a.2), coe_ne_zero_of_not_mem hap,
      Algebra.subset_adjoin (Or.inr ⟨a, hap, rfl⟩)⟩

theorem exists_isGenericTranslate_of_mapsCoeffsInto (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (τ : PowerSeriesHom vk K σ) {z : Subalgebra vk.integer K} (hz : IsPoint z) (hk : MapsCoeffsInto τ z) :
    ∃ ξ, IsGenericTranslate τ z ξ := by
  haveI : IsLocalRing z := hB.loc_iff.mp (hB.pt hz).1
  let ψ : z →+* MvPowerSeries σ (IsLocalRing.ResidueField z) :=
    (MvPowerSeries.map (IsLocalRing.residue z)).comp (liftRingHom τ hk)
  haveI : IsDomain (MvPowerSeries σ (IsLocalRing.ResidueField z)) := NoZeroDivisors.to_isDomain _
  have hp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hc : ∀ (f : z) (d : σ →₀ ℕ), coeff d (ψ f) = 0 ↔ ¬ IsUnitIn z (coeff d (τ f)) := by
    intro f d
    change coeff d (MvPowerSeries.map (IsLocalRing.residue z) (liftRingHom τ hk f)) = 0 ↔ _
    rw [coeff_map, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← hB.isU_iff]
    rfl
  refine ⟨localizationAt z (RingHom.ker ψ), ⟨_, hp, rfl⟩, fun f hf => ?_⟩
  change IsUnitIn _ ((⟨f, hf⟩ : z) : K) ↔ _
  rw [isUnitIn_localizationAt_iff hp, RingHom.mem_ker]
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    apply h
    ext d
    rw [coeff_zero]
    exact (hc _ d).mpr (hn d)
  · rintro ⟨d, hd⟩ h
    have := congrArg (coeff d) h
    rw [coeff_zero] at this
    exact (hc _ d).mp this hd

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffLifting
