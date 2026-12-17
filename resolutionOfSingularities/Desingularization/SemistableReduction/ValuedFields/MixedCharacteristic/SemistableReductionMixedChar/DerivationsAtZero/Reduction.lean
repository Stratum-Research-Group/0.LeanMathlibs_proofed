import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.DerivationsAtZero.DerivationExistence
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.DerivationsAtZero.RingStructure
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationClosure
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {p : ℕ}

theorem dist_pow (hp : p.Prime) : powValuation w p := by
  intro b h hb hh
  have hu : w (b - h) ≤ 1 := (w.map_sub _ _).trans (max_le hb hh)
  have h1 := RootCloseness.valuation_add_pow_sub_le w hp h (b - h) 1 hh hu
  rw [pow_one, one_pow, mul_one, add_sub_cancel] at h1
  have e : b ^ p - h ^ p = (b ^ p - (h ^ p + (b - h) ^ p)) + (b - h) ^ p := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le (h1.trans (le_max_right _ _)) ?_)
  rw [map_pow]; exact le_max_left _ _

theorem of_reduced_case (hp : p.Prime) : ImpliesSemistableReductionMixedChar (k := k) w p := by
  intro K π a b hpπ hba ⟨h, hhK, hh⟩
  letI := closureAlgebra w K
  have hp0 : p ≠ 0 := hp.ne_zero
  have hb1 : w b ≤ 1 := by
    have : w b ^ p ≤ 1 := by rw [← map_pow, hba]; exact a.2
    exact (pow_le_one_iff hp0).1 this
  have hu1 : w (b - h) ≤ 1 := (pow_le_one_iff hp0).1 (hh.trans π.2)
  have hh1 : w h ≤ 1 := by
    have : h = b - (b - h) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le hb1 hu1)
  have hle : w (((a : K) : Ω) - h ^ p) ≤ w (algebraMap k Ω π) := by
    rw [← hba]; exact (dist_pow hp b h hb1 hh1).trans (max_le hh hpπ)
  let hK : K := ⟨h, hhK⟩
  let cK : K := ((a : K) - hK ^ p) / algebraMap k K π
  have hcΩ : (cK : Ω) = (((a : K) : Ω) - h ^ p) / algebraMap k Ω π := rfl
  have hc1 : w (cK : Ω) ≤ 1 := by
    rw [hcΩ, map_div₀]; exact div_le_one_of_le₀ hle zero_le
  refine ⟨⟨hK, hh1⟩, ⟨cK, hc1⟩, ?_⟩
  apply Subtype.ext
  change (a : K) - hK ^ p = algebraMap k K π * cK
  by_cases hπ : (π : k) = 0
  · have h0 : ((a : K) : Ω) - h ^ p = 0 := by
      rw [hπ, map_zero, map_zero] at hle
      exact (map_eq_zero w).1 (le_antisymm hle zero_le)
    have h0' : (a : K) - hK ^ p = 0 := Subtype.ext h0
    rw [h0', hπ, map_zero, zero_mul]
  · have : algebraMap k K π ≠ 0 := by simpa using hπ
    exact (mul_div_cancel₀ _ this).symm

theorem inductive_reduction (hMin : KummerExtension.minimalPolynomial (k := k) w p) (hFin : KummerExtension.degree (k := k) w p) : ReductionToSemistableReductionMixedChar (k := k) w p := by
  intro K π a b hpπ hba hK hTf hω
  have hp0 : p ≠ 0 := hK.prime.ne_zero
  have hb1 : w b ≤ 1 := by
    have : w b ^ p ≤ 1 := by rw [← map_pow, hba]; exact a.2
    exact (pow_le_one_iff hp0).1 this
  have P0 : KummerExtension.IsKummerPair w K b 0 1 := ⟨K.zero_mem, K.one_mem, one_ne_zero, by simpa using hb1⟩
  have hne := (hMin p K b hK 0 1 P0).2.2.2.2.2
  have hpΩ : (p : Ω) ≠ 0 := fun h => hne (by rw [h]; simp)
  have hbp : b ^ (p - 1) ≠ 0 := fun h => hne (by rw [h]; simp)
  have hwp : 0 < w (p : Ω) := pos_iff_ne_zero.2 (by simpa using hpΩ)
  have hwπ : 0 < w (algebraMap k Ω π) := lt_of_lt_of_le hwp hpπ
  have hπk : (π : k) ≠ 0 := fun h => by rw [h, map_zero, map_zero] at hwπ; exact lt_irrefl _ hwπ
  obtain ⟨K', hK'⟩ : ∃ K', K' = KummerExtension.extension K b := ⟨_, rfl⟩
  rw [← hK'] at hTf
  have hle : K ≤ K' := hK' ▸ le_sup_left
  have hbK' : b ∈ K' := hK' ▸ (le_sup_right : k⟮b⟯ ≤ KummerExtension.extension K b) (mem_adjoin_simple_self k b)
  obtain ⟨dd, hL, h0, h1⟩ := exists_derivation hMin hFin K K' b hb1 hK hK'
  letI := closureAlgebra w K
  letI := closureAlgebra w K'
  letI := valuationRingAlgebra w hle
  haveI := isTower_closure w hle
  obtain ⟨ω, hω⟩ := hω
  have hq1 : w (algebraMap k Ω ((p : k) / π)) ≤ 1 := by
    rw [map_div₀, map_div₀, map_natCast]; exact div_le_one_of_le₀ hpπ zero_le
  let q : valuationRingOfClosure (k := k) w := ⟨(p : k) / π, hq1⟩
  let β : IsAdmissibleExtension w K' := ⟨⟨b, hbK'⟩, hb1⟩
  have hkey := ring_structure (O := valuationRingOfClosure (k := k) w) (V := IsAdmissibleExtension w K) (V' := IsAdmissibleExtension w K') dd hL (fun v => h0 _ v.1.2) hTf p π q
    (Subtype.ext (by
      change ((p : valuationRingOfClosure (k := k) w) : k) = (π : k) * ((p : k) / π)
      rw [mul_div_cancel₀ _ hπk]; simp))
    (fun h => hπk (by
      have h2 := congrArg (fun t : IsAdmissibleExtension w K' => ((t : K') : Ω)) h
      have h3 : algebraMap k Ω (π : k) = 0 := h2
      simpa using h3))
    a β (Subtype.ext (Subtype.ext (by
      change (((β ^ p : IsAdmissibleExtension w K') : K') : Ω) = ((a : K) : Ω)
      rw [← hba]; simp [β]))) ω hω
  rw [h1 β rfl, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkey
  obtain ⟨h, c, P, hc⟩ := hkey
  refine ⟨h, c, P, ?_⟩
  have e : ((((algebraMap (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K') q * β ^ (p - 1)) • (1 : K') : K')) : Ω) = (p : Ω) / algebraMap k Ω π * b ^ (p - 1) := by
    change (((algebraMap (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K') q * β ^ (p - 1) : IsAdmissibleExtension w K') : K') : Ω) * 1 = _
    rw [mul_one]
    change algebraMap k Ω ((p : k) / π) * (((β ^ (p - 1) : IsAdmissibleExtension w K') : K') : Ω) = _
    rw [map_div₀, map_natCast]; simp [β]
  rw [e, map_mul, map_div₀, map_pow] at hc
  have hB : 0 < w b ^ (p - 1) := by rw [← map_pow]; exact pos_iff_ne_zero.2 (by simpa using hbp)
  have h2 : w (p : Ω) * w b ^ (p - 1) * w c ^ p ≤ w (p : Ω) * w b ^ (p - 1) * w (algebraMap k Ω π) := by
    calc w (p : Ω) * w b ^ (p - 1) * w c ^ p = (w (p : Ω) / w (algebraMap k Ω π) * w b ^ (p - 1) * w c ^ p) * w (algebraMap k Ω π) := by
          field_simp
      _ ≤ w (p : Ω) * w b ^ (p - 1) * w (algebraMap k Ω π) := by gcongr
  exact le_of_mul_le_mul_left h2 (mul_pos hwp hB)

theorem of_semistableReduction_mixedChar [IsAlgClosed Ω] [CharZero k] (hp : p.Prime) : ofSemistableReductionMixedChar k Ω w p := by
  intro hA1 hTf K π hpπ hπ1 a hω
  have hpπ' : w (p : Ω) ≤ w (algebraMap k Ω π) := by
    have : w (algebraMap k Ω (p : k)) ≤ w (algebraMap k Ω π) := hpπ
    rwa [map_natCast] at this
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (((a : K) : Ω)) hp.pos
  by_cases hex : ∃ h ∈ K, w (b - h) ^ p ≤ w (algebraMap k Ω π)
  · exact of_reduced_case hp K π a b hpπ' hb hex
  · push Not at hex
    have hwπ1 : w (algebraMap k Ω π) < 1 := hπ1
    have hge : ∀ c ∈ K, w (algebraMap k Ω π) ≤ w (b - c) := by
      intro c hc
      rcases le_total 1 (w (b - c)) with h1 | h1
      · exact hwπ1.le.trans h1
      · exact (hex c hc).le.trans (pow_le_of_le_one zero_le h1 hp.ne_zero)
    have hpΩ : (p : Ω) ≠ 0 := by
      have h1 : (p : k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      have h2 : algebraMap k Ω (p : k) ≠ 0 := fun h => h1 ((map_eq_zero (algebraMap k Ω)).1 h)
      rwa [map_natCast] at h2
    have hπpos : 0 < w (algebraMap k Ω π) := lt_of_lt_of_le (pos_iff_ne_zero.2 (by simpa using hpΩ)) hpπ'
    have hKum : KummerExtension.IsKummer w p p K b :=
      ⟨hp, hb ▸ a.1.2, lt_of_lt_of_le hπpos (ValuedFieldExtensions.HenselizationClosure.le_dist w b K hge), fun h => absurd rfl h⟩
    obtain ⟨h, c, P, hc⟩ := inductive_reduction hA1.1 hA1.2.2.2.1 K π a b hpπ' hb hKum (hTf _) hω
    exact absurd ((pow_le_pow_left₀ zero_le P.2.2.2 p).trans hc) (not_le.2 (hex h P.1))

theorem iff_reduction : restrictMap.{u} := fun _ hp _ _ _ _ _ _ _ _ _ _ => of_semistableReduction_mixedChar hp.out

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction
