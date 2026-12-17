import Desingularization.SemistableReduction.SameTranscendenceDegree.GaloisConjugateDistance
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.RootDistance

theorem existsFarRootApprox_of_henselization_krasner {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed Ω]
    (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (hI : ImmediateExtensions.HenselizationIsConjugateIsometric k Ω w) (hU : ImmediateExtensions.ConjugateIsometricHenselianAndGoesUp k Ω w) (hK : ImmediateExtensions.KrasnerLemma k Ω w)
    (hKA : ImmediateExtensions.SeparableGeneratorApproxFromBase k Ω w) (h1 : LocalMonomialization.FrobeniusApproxOfStableDiscs k Ω w p) : ExistsFarRootApprox k Ω w p := by
  classical
  intro l U τ hτ hUτ
  set ρ := infDist w U l with hρdef
  have hρ : 0 < ρ := lt_of_le_of_lt zero_le hUτ
  obtain ⟨⟨E0, hE0⟩, hsub, -, hrest⟩ := hB l
  obtain ⟨-, -, hdist⟩ := hrest E0 hE0
  have hfE : henselizationField w l = E0 := by
    show adjoin k (Desingularization.henselization w l) = E0
    rw [← hE0, adjoin_self]
  have hlE : l ≤ E0 := fun x hx => by
    have : x ∈ (E0 : Set Ω) := hE0 ▸ hsub hx
    exact this
  have hG : IsConjugateIsometric w E0 := hI l E0 hE0
  have hdE : infDist w U E0 = ρ := hdist U
  have hτE : IsIntegral E0 τ := isIntegral_mono hlE hτ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP E0 p := charP_of_injective_algebraMap (algebraMap k E0).injective p
  obtain ⟨e, hse⟩ := exists_isSeparable_pow_prime_pow p hτE
  set r := p ^ e with hr
  set ts := τ ^ r with hts
  let M := minpolySplittingField E0 ts
  have : FiniteDimensional E0 M := minpolySplittingField_finiteDimensional E0 ts
  have : IsGalois E0 M := minpolySplittingField_isGalois E0 ts hse
  let t : M := ⟨ts, mem_minpolySplittingField E0 ts hse⟩
  have hρr : 0 < ρ ^ r := pow_pos hρ r
  let H := subgroupMovingLessThan w hG t (ρ ^ r) hρr
  let E' := invariantFieldRestrictScalars E0 M H
  have hEE' : E0 ≤ E' := le_invariantFieldRestrictScalars H
  have hG' : IsConjugateIsometric w E' := (hU E0 hG).2 E' hEE' (fun a ha => isIntegral_coe (⟨a, mem_of_mem_invariantFieldRestrictScalars ha⟩ : M))
  have hτE' : IsIntegral E' τ := isIntegral_mono hEE' hτE
  have hconj : ∀ τs, aeval τs (minpoly E' τ) = 0 → w (U - τs) < ρ := by
    intro τs hτs
    have hz : aeval (τs ^ r) (minpoly E' (t : Ω)) = 0 := by
      have hd : minpoly E' τ ∣ expand E' r (minpoly E' ts) := by
        apply minpoly.dvd
        rw [expand_aeval]; exact minpoly.aeval _ _
      obtain ⟨S, hS⟩ := hd
      have := congrArg (aeval τs) hS
      rw [expand_aeval, map_mul, hτs, zero_mul] at this
      exact this
    obtain ⟨σ, hσH, hσ⟩ := exists_mem_subgroup_apply_eq_root H t (τs ^ r) hz
    have h2 : w (τs ^ r - τ ^ r) < ρ ^ r := by
      have := (mem_subgroupMovingLessThan_iff w).1 hσH
      rw [hσ] at this; exact this
    rw [hr, valuation_sub_pow_prime_pow w p, pow_prime_pow_lt_iff p] at h2
    exact valuation_sub_lt_of_lt_of_lt w hUτ (by rw [w.map_sub_swap]; exact h2)
  have hex : ∃ j : ℕ, ∃ b ∈ E', w (U ^ p ^ j - b) < ρ ^ p ^ j := by
    by_cases hlt : infDist w U E' < ρ
    · obtain ⟨c, hc, hcl⟩ := exists_valuation_sub_lt_of_infDist_lt w hlt
      exact ⟨0, c, hc, by simpa using hcl⟩
    · have hd' : infDist w U E' = ρ := le_antisymm (hdE ▸ infDist_antitone w hEE' U) (not_lt.1 hlt)
      obtain ⟨j, -, -, b, hb, hbl⟩ := h1 E' U τ hG' hτE' (fun τs hτs => hd' ▸ hconj τs hτs)
      exact ⟨j, b, hb, hd' ▸ hbl⟩
  set j := Nat.find hex with hj
  obtain ⟨a0, ha0, hUa0⟩ := Nat.find_spec hex
  set q := p ^ j with hq
  have ha0M : a0 ∈ M := mem_of_mem_invariantFieldRestrictScalars ha0
  have hsep0 : IsSeparable E0 a0 := isSeparable_coe (⟨a0, ha0M⟩ : M)
  obtain ⟨a, hwa, hsepl, hEa, hmin⟩ := hKA l E0 a0 (ρ ^ q) hE0 hsep0 (pow_pos hρ q)
  have haE' : a ∈ E' := by
    have : a ∈ E0 ⊔ k⟮a0⟯ := hEa ▸ (le_sup_right : k⟮a⟯ ≤ E0 ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
    exact (sup_le hEE' (adjoin_simple_le_iff.2 ha0)) this
  have hUa : w (U ^ q - a) < ρ ^ q := valuation_sub_lt_of_lt_of_lt w hUa0 (by rw [w.map_sub_swap]; exact hwa)
  have hfar : ∀ a', aeval a' (minpoly E0 a) = 0 → a' ≠ a → ρ ^ q ≤ w (a' - a) := by
    intro a' ha' hne
    by_contra hlt
    replace hlt := not_le.1 hlt
    let am : M := ⟨a, mem_of_mem_invariantFieldRestrictScalars haE'⟩
    obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_root am a' ha'
    have hσH : σ ∈ H := by
      rw [mem_subgroupMovingLessThan_iff]
      have hτa : w (τ ^ q - a) < ρ ^ q := valuation_sub_lt_of_lt_of_lt w (g := U ^ q)
        (by rw [hq, valuation_sub_pow_prime_pow w p, pow_prime_pow_lt_iff p, w.map_sub_swap]; exact hUτ) hUa
      have hX : w ((t : Ω) ^ q - a ^ r) < (ρ ^ q) ^ r := by
        have e1 : (t : Ω) ^ q = (τ ^ q) ^ r := by
          show (τ ^ r) ^ q = _
          rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, hr, valuation_sub_pow_prime_pow w p, pow_prime_pow_lt_iff p]; exact hτa
      have hσX : w (((σ t : M) : Ω) ^ q - a' ^ r) < (ρ ^ q) ^ r := by
        have h3 := valuation_algEquiv_apply_eq w hG σ (t ^ q - am ^ r)
        have e2 : ((σ (t ^ q - am ^ r) : M) : Ω) = ((σ t : M) : Ω) ^ q - a' ^ r := by
          rw [map_sub, map_pow, map_pow]; push_cast; rw [hσ]
        have e3 : ((t ^ q - am ^ r : M) : Ω) = (t : Ω) ^ q - a ^ r := by push_cast; rfl
        rw [e2, e3] at h3
        rw [h3]; exact hX
      have haa : w (a' ^ r - a ^ r) < (ρ ^ q) ^ r := by
        rw [hr, valuation_sub_pow_prime_pow w p, pow_prime_pow_lt_iff p]; exact hlt
      have hsum : w (((σ t : M) : Ω) ^ q - (t : Ω) ^ q) < (ρ ^ q) ^ r := by
        have e4 : ((σ t : M) : Ω) ^ q - (t : Ω) ^ q =
            (((σ t : M) : Ω) ^ q - a' ^ r) + ((a' ^ r - a ^ r) + (a ^ r - (t : Ω) ^ q)) := by ring
        rw [e4]
        exact w.map_add_lt hσX (w.map_add_lt haa (by rw [w.map_sub_swap]; exact hX))
      have e5 : (ρ ^ q) ^ r = (ρ ^ r) ^ p ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [e5, hq, valuation_sub_pow_prime_pow w p, pow_prime_pow_lt_iff p] at hsum
      exact hsum
    have hfix : σ am = am := by
      obtain ⟨x, hx, hxa⟩ := mem_invariantFieldRestrictScalars_iff.1 haE'
      have : x = am := Subtype.ext hxa
      rw [← this]; exact hx σ hσH
    apply hne
    rw [← hσ, hfix]
  refine ⟨j, a, (minpoly l a).map (algebraMap l Ω), ?_, ?_, ?_, ?_⟩
  · intro i; rw [coeff_map]; exact ((minpoly l a).coeff i).2
  · apply isIsolatedSimpleRoot_of_roots
    · rw [eval_map, ← aeval_def, minpoly.aeval]
    · rw [derivative_map, eval_map, ← aeval_def]
      exact hsepl.aeval_derivative_ne_zero (minpoly.aeval l a)
    · intro b hb hba
      have hb' : eval b ((minpoly l a).map (algebraMap l Ω)) = 0 := (mem_roots'.1 hb).2
      rw [hmin] at hb'
      exact hfar b (by rw [aeval_def, ← eval_map]; exact hb') hba
  · refine ⟨?_, hUa, ?_⟩
    · exact (le_sup_right : k⟮a⟯ ≤ l ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
    · intro i hi b hb
      have hle : l ⊔ k⟮a⟯ ≤ E' := sup_le (hlE.trans hEE') (adjoin_simple_le_iff.2 haE')
      by_contra hcon
      replace hcon := not_le.1 hcon
      exact Nat.find_min hex hi ⟨b, hle hb, hcon⟩
  · intro τ' hτ' hU'
    rw [hfE]
    have hτ'E := isIntegral_mono hlE hτ'
    have hGL : IsConjugateIsometric w (E0 ⊔ k⟮τ'⟯) := (hU E0 hG).2 _ le_sup_left (isIntegral_of_mem_sup_adjoin hτ'E)
    refine hK E0 (E0 ⊔ k⟮τ'⟯) a (τ' ^ q) le_sup_left hGL
      (isSeparable_coe (⟨a, mem_of_mem_invariantFieldRestrictScalars haE'⟩ : M))
      (pow_mem ((le_sup_right : k⟮τ'⟯ ≤ E0 ⊔ k⟮τ'⟯) (mem_adjoin_simple_self k τ')) q) ?_
    intro a' ha' hne
    have h1' : w (a - τ' ^ q) < ρ ^ q := valuation_sub_lt_of_lt_of_lt w (g := U ^ q) (by rw [w.map_sub_swap]; exact hUa)
      (by rw [hq, valuation_sub_pow_prime_pow w p, pow_prime_pow_lt_iff p]; exact hU')
    calc w (a - τ' ^ q) < ρ ^ q := h1'
      _ ≤ w (a' - a) := hfar a' ha' hne
      _ = w (a - a') := w.map_sub_swap _ _

end Desingularization.SemistableReduction.GoodCharts
