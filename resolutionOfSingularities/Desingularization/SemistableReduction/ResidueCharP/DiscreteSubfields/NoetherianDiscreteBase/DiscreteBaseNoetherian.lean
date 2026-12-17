import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IsDiscreteBase {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk = ⊤

theorem isDiscreteBase_discreteSubfieldOver {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : IsDiscreteBase L.valuation := rfl

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem IsDiscreteBase.exists_eq_uniformizer_mul_of_lt_one (hD : IsDiscreteBase vk) (x : k) (hx : vk x < 1) : ∃ y, vk y ≤ 1 ∧ x = Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk * y := by
  obtain ⟨y, -, hy, h⟩ := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.unif (vk := vk) x (by rw [hD]; trivial) hx
  exact ⟨y, hy, h⟩

private theorem exists_eq_uniformizer_pow_mul_of_pow_lt (hD : IsDiscreteBase vk) : ∀ (N : ℕ) (x : k), vk x ≤ 1 → vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N < vk x →
    ∃ (n : ℕ) (w : k), vk w = 1 ∧ x = Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * w := by
  intro N
  induction N with
  | zero => intro x h1 h; rw [pow_zero] at h; exact absurd h1 (not_le.2 h)
  | succ N ih =>
    intro x h1 h
    rcases lt_or_eq_of_le h1 with h2 | h2
    · obtain ⟨y, hy, rfl⟩ := hD.exists_eq_uniformizer_mul_of_lt_one x h2
      rw [map_mul, pow_succ'] at h
      obtain ⟨n, w, hw, rfl⟩ := ih y hy (lt_of_mul_lt_mul_left' h)
      exact ⟨n + 1, w, hw, by rw [pow_succ']; ring⟩
    · exact ⟨0, x, h2, by simp⟩

theorem IsDiscreteBase.eq_uniformizer_pow_mul (hD : IsDiscreteBase vk) (x : k) (h0 : x ≠ 0) (h1 : vk x ≤ 1) :
    ∃ (n : ℕ) (w : k), vk w = 1 ∧ x = Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * w := by
  have hx : 0 < vk x := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 h0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hx (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
  exact exists_eq_uniformizer_pow_mul_of_pow_lt hD N x h1 hN

def IsDiscreteBase.uniformizer (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : vk.integer := ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩

theorem IsDiscreteBase.ideal_eq_bot_or_span_uniformizer_pow (hD : IsDiscreteBase vk) (I : Ideal vk.integer) : I = ⊥ ∨ ∃ n : ℕ, I = Ideal.span {IsDiscreteBase.uniformizer vk ^ n} := by
  classical
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  have key : ∀ x : vk.integer, x ∈ I → x ≠ 0 → ∃ n : ℕ, IsDiscreteBase.uniformizer vk ^ n ∈ I ∧ x ∈ Ideal.span {IsDiscreteBase.uniformizer vk ^ n} := by
    intro x hx h0
    obtain ⟨n, w, hw, h⟩ := hD.eq_uniformizer_pow_mul (x : k) (fun h => h0 (Subtype.ext h)) x.2
    have hwi : vk w⁻¹ = 1 := by rw [map_inv₀, hw, inv_one]
    have hw0 : w ≠ 0 := (Valuation.ne_zero_iff vk).1 (by rw [hw]; exact one_ne_zero)
    refine ⟨n, ?_, ?_⟩
    · have : IsDiscreteBase.uniformizer vk ^ n = (⟨w⁻¹, hwi.le⟩ : vk.integer) * x := by
        apply Subtype.ext
        show (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n = w⁻¹ * (x : k)
        rw [h]; field_simp
      rw [this]; exact I.mul_mem_left _ hx
    · have : x = (⟨w, hw.le⟩ : vk.integer) * IsDiscreteBase.uniformizer vk ^ n := by
        apply Subtype.ext
        show (x : k) = w * (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n
        rw [h]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hex : ∃ n : ℕ, IsDiscreteBase.uniformizer vk ^ n ∈ I := by
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨n, hn, -⟩ := key x hx h0
    exact ⟨n, hn⟩
  refine ⟨Nat.find hex, le_antisymm (fun x hx => ?_) ?_⟩
  · by_cases h0 : x = 0
    · rw [h0]; exact Ideal.zero_mem _
    obtain ⟨n, hn, hxn⟩ := key x hx h0
    have hle : Nat.find hex ≤ n := Nat.find_min' hex hn
    refine Ideal.span_le.2 ?_ hxn
    rintro _ rfl
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    show IsDiscreteBase.uniformizer vk ^ n ∈ Ideal.span {IsDiscreteBase.uniformizer vk ^ Nat.find hex}
    rw [hd, pow_add, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le]; rintro _ rfl; exact Nat.find_spec hex

theorem IsDiscreteBase.isPrincipalIdealRing_integer (hD : IsDiscreteBase vk) : IsPrincipalIdealRing vk.integer :=
  ⟨fun I => by
    rcases hD.ideal_eq_bot_or_span_uniformizer_pow I with rfl | ⟨n, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨_, rfl⟩⟩

theorem IsDiscreteBase.isNoetherianRing_integer (hD : IsDiscreteBase vk) : IsNoetherianRing vk.integer :=
  haveI := hD.isPrincipalIdealRing_integer
  inferInstance

variable {K : Type u} [Field K] [Algebra k K]

theorem IsDiscreteBase.isNoetherianRing_of_fg (hD : IsDiscreteBase vk) (A : Subalgebra vk.integer K) (hA : A.FG) : IsNoetherianRing A :=
  haveI := hD.isNoetherianRing_integer
  haveI : Algebra.FiniteType vk.integer A := A.fg_iff_finiteType.1 hA
  Algebra.FiniteType.isNoetherianRing vk.integer A

theorem isNoetherianRing_localizationAt_of_isPrime (S : Subalgebra vk.integer K) (q : Ideal S) (hq : q.IsPrime) (hN : IsNoetherianRing S) :
    IsNoetherianRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q) := by
  have hle : S ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hL : IsLocalization q.primeCompl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationAtPrime_localizationAt hq hle
  exact IsLocalization.isNoetherianRing q.primeCompl _ hN

theorem IsDiscreteBase.isNoetherianRing_of_isPoint (hD : IsDiscreteBase vk) (R : Subalgebra vk.integer K) (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R) : IsNoetherianRing R := by
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  exact isNoetherianRing_localizationAt_of_isPrime A p hp (hD.isNoetherianRing_of_fg A hA.1)

theorem IsDiscreteBase.isNoetherianRing_of_fg_or_isPoint (hD : IsDiscreteBase vk) (A : Subalgebra vk.integer K) (h : A.FG ∨ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint A) : IsNoetherianRing A :=
  h.elim (hD.isNoetherianRing_of_fg A) (hD.isNoetherianRing_of_isPoint A)

end

theorem isNoetherianRingChartsAtLevels : IsNoetherianRingChartsAtLevels.{u} := fun _ _ _ _ L _ _ _ A h => (isDiscreteBase_discreteSubfieldOver L).isNoetherianRing_of_fg_or_isPoint A h

end Desingularization.SemistableReduction.LevelIdeals
