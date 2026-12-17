import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFieldFiniteType
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem residue_mul {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) :
    rationalRank w (a * b) = rationalRank w a * rationalRank w b := by
  have hab : w (a * b) ≤ 1 := by rw [map_mul]; exact mul_le_one' ha hb
  unfold rationalRank
  rw [dif_pos hab, dif_pos ha, dif_pos hb, ← map_mul]
  rfl

theorem residue_pow {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {a : Ω} (ha : w a ≤ 1) (n : ℕ) :
    rationalRank w (a ^ n) = rationalRank w a ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]; unfold rationalRank; rw [dif_pos (by simp)]; exact map_one (IsLocalRing.residue _)
  | succ n ih =>
    rw [pow_succ, residue_mul w (by rw [map_pow]; exact pow_le_one' ha n) ha, ih, pow_succ]

theorem perfectField_residueField (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hp : p.Prime) (hS : LocalUniformizationSetting p w C) : PerfectField (residueFieldAt w (⊥ : IntermediateField C Ω)) := by
  haveI := Fact.mk hp
  haveI : CharP Ω p := hS.1
  haveI : IsAlgClosed C := hS.2.2.2.1
  have hpA : ((p : w.valuationSubring) : Ω) = 0 := by push_cast; exact CharP.cast_eq_zero Ω p
  have hpk : ((p : ℕ) : residueFieldKaehler w) = 0 := by
    rw [← map_natCast (IsLocalRing.residue w.valuationSubring) p,
      show ((p : ℕ) : w.valuationSubring) = 0 from Subtype.ext hpA, map_zero]
  haveI : CharP (residueFieldKaehler w) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  set k := residueFieldAt w (⊥ : IntermediateField C Ω)
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 (Subtype.ext (by push_cast; exact hpk))
  have hsurj : ∀ y ∈ k, ∃ z ∈ k, z ^ p = y := by
    intro y hy
    induction hy using Subfield.closure_induction with
    | mem y hy =>
      obtain ⟨c, ⟨hc, hc1⟩, rfl⟩ := hy
      obtain ⟨γ, rfl⟩ := IntermediateField.mem_bot.1 hc
      obtain ⟨γ', hγ'⟩ := IsAlgClosed.exists_pow_nat_eq γ hp.pos
      have hc' : w (algebraMap C Ω γ') ≤ 1 := by
        have h := hc1
        rw [← hγ', map_pow, map_pow] at h
        exact (pow_le_one_iff_of_nonneg (by positivity) hp.ne_zero).1 h
      refine ⟨rationalRank w (algebraMap C Ω γ'), Subfield.subset_closure ⟨_, ⟨⟨γ', rfl⟩, hc'⟩, rfl⟩, ?_⟩
      rw [← residue_pow w hc', ← map_pow, hγ']
    | one => exact ⟨1, one_mem _, one_pow _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, hz, rfl⟩ := ha
      obtain ⟨z', hz', rfl⟩ := hb
      exact ⟨z + z', add_mem hz hz', add_pow_char _ _ _⟩
    | neg a _ ha =>
      obtain ⟨z, hz, rfl⟩ := ha
      refine ⟨-z, neg_mem hz, ?_⟩
      have := map_neg (frobenius (residueFieldKaehler w) p) z
      simpa [frobenius_def] using this
    | mul a b _ _ ha hb =>
      obtain ⟨z, hz, rfl⟩ := ha
      obtain ⟨z', hz', rfl⟩ := hb
      exact ⟨z * z', mul_mem hz hz', mul_pow _ _ _⟩
    | inv a _ ha =>
      obtain ⟨z, hz, rfl⟩ := ha
      exact ⟨z⁻¹, inv_mem hz, inv_pow _ _⟩
  haveI : PerfectRing k p := PerfectRing.ofSurjective k p fun y => by
    obtain ⟨z, hz, hzy⟩ := hsurj y y.2
    exact ⟨⟨z, hz⟩, Subtype.ext (by simpa [frobenius_def] using hzy)⟩
  exact PerfectRing.toPerfectField k p

theorem finiteType_residueField (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (h : ResidueFieldFinite p w C) : ResidueFieldFiniteType p w C := by
  intro hp hS L r s hL hI
  obtain ⟨K, hK, hfg⟩ := h hp hS L r s hL hI
  exact ⟨K, hK, hfg, perfectField_residueField p w C hp hS⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
