import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.RootContinuityEstimates
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RootContinuity
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

lemma isRoot_conj (F : IntermediateField k Ω) (τ τ' : Ω) (hτ : IsIntegral F τ)
    (hτ' : aeval τ' (minpoly F τ) = 0) (g : F[X]) (hg : aeval τ g = 0) : aeval τ' g = 0 := by
  obtain ⟨r, rfl⟩ := minpoly.dvd F τ hg
  rw [map_mul, hτ', zero_mul]

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RootContinuity

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RootContinuity

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem exists_root_near_of_coeff_near (hw : trivialValuation k Ω w) : LocalUniformization.LocalUniformizationOfAlgebraic k Ω w p := by
  intro E T τ _ hτ h
  exact exists_root_near_of_monic_coeff_near w p hw E T τ hτ h

theorem valuation_sub_root_le (hw : trivialValuation k Ω w) : LocalUniformizationOfHasPositiveCorank k Ω w p := by
  intro E T a j hE ha hlt hmin G hG0 hGE hdeg τ hτ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hp : p.Prime := Fact.out
  by_contra hcon
  push Not at hcon
  have hq0 : p ^ j ≠ 0 := (pow_pos hp.pos j).ne'
  obtain ⟨hint, hdegτ⟩ := valuation_minpoly_le_of_isRoot E G hG0 hGE τ hτ
  have hu : w (τ ^ p ^ j - a) < LocalUniformization.dist w T E ^ p ^ j := by
    have e : τ ^ p ^ j - a = (T ^ p ^ j - a) - (T - τ) ^ p ^ j := by rw [sub_pow_char_pow]; ring
    rw [e]
    refine (w.map_sub _ _).trans_lt (max_lt hlt ?_)
    rw [map_pow]; exact pow_lt_pow_left₀ hcon zero_le hq0
  have hconj : ∀ τ', aeval τ' (minpoly E τ) = 0 → w (T - τ') < LocalUniformization.dist w T E := by
    intro τ' hτ'
    have huint : IsIntegral E (τ ^ p ^ j - a) :=
      (hint.pow _).sub (isIntegral_algebraMap (x := (⟨a, ha⟩ : E)))
    have h1 : aeval τ ((minpoly E (τ ^ p ^ j - a)).comp (X ^ p ^ j - C (⟨a, ha⟩ : E))) = 0 := by
      simp [aeval_comp]
    have h2 := isRoot_conj E τ τ' hint hτ' _ h1
    have h3 : aeval (τ' ^ p ^ j - a) (minpoly E (τ ^ p ^ j - a)) = 0 := by
      simpa [aeval_comp] using h2
    have h4 := hE _ _ huint h3
    have e : (T - τ') ^ p ^ j = (T ^ p ^ j - a) - (τ' ^ p ^ j - a) := by rw [sub_pow_char_pow]; ring
    have : w (T - τ') ^ p ^ j < LocalUniformization.dist w T E ^ p ^ j := by
      rw [← map_pow, e]
      exact (w.map_sub _ _).trans_lt (max_lt hlt (by rw [h4]; exact hu))
    exact lt_of_pow_lt_pow_left₀ _ zero_le this
  obtain ⟨j', _, hj'le, a'', ha'', hlt''⟩ := exists_root_near_of_monic_coeff_near w p hw E T τ hint hconj
  have hjj : j' < j := by
    by_contra hjj
    push Not at hjj
    have := Nat.pow_le_pow_right hp.pos hjj
    omega
  exact absurd (hmin j' hjj a'' ha'') (not_le.mpr hlt'')

theorem valuation_coeff_le_of_roots (hw : trivialValuation k Ω w) : LocalUniformizationOfIsImmediate k Ω w p := by
  intro E T a j hlt ha hmin b hb
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  by_contra hcon
  push Not at hcon
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, pow_one] at hlt
    exact absurd (RootContinuity.dist_root_le w E T a ha) (not_le.mpr hlt)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 : w (T ^ p ^ (i + 1) - b ^ p) < LocalUniformization.dist w T E ^ p ^ (i + 1) := by
      have e : T ^ p ^ (i + 1) - b ^ p = (T ^ p ^ (i + 1) - a) + (a - b ^ p) := by ring
      rw [e]; exact (w.map_add _ _).trans_lt (max_lt hlt hcon)
    have e2 : T ^ p ^ (i + 1) - b ^ p = (T ^ p ^ i - b) ^ p := by
      rw [sub_pow_char, ← pow_mul, ← pow_succ]
    rw [e2, map_pow, pow_succ, pow_mul] at h1
    exact absurd (hmin i (by omega) b hb) (not_le.mpr (lt_of_pow_lt_pow_left₀ p zero_le h1))

theorem exists_root_mem_ball (hw : trivialValuation k Ω w) (hHBasic : HenselizationUniversalProperty k Ω w) (hHIso : HenselizationHasIsomorphicValueGroup k Ω w) :
    LocalUniformization.LocalUniformizationOfSeparable k Ω w p := by
  classical
  intro E z τ hzp hz hτ hdeg
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hp : p.Prime := Fact.out
  obtain ⟨E', hE'⟩ := (hHBasic E).1
  have hsub : (E : Set Ω) ⊆ henselization w E := (hHBasic E).2.1
  obtain ⟨-, -, hdist⟩ := (hHBasic E).2.2.2 E' hE'
  have hG : HasIsomorphicValueGroup w E' := hHIso E E' hE'
  have hEE' : ∀ x ∈ E, x ∈ E' := fun x hx => by
    rw [← SetLike.mem_coe, hE']; exact hsub hx
  have hP0 : (minpoly E τ).map (algebraMap E Ω) ≠ 0 := ((minpoly.monic hτ).map _).ne_zero
  obtain ⟨hint, hdeg'⟩ := valuation_minpoly_le_of_isRoot E' _ hP0
    (fun i => by rw [coeff_map]; exact hEE' _ (SetLike.coe_mem _)) τ
    (by rw [eval_map_algebraMap]; exact minpoly.aeval E τ)
  rw [natDegree_map] at hdeg'
  set f := minpoly E' τ with hfdef
  set m := f.natDegree
  have hm0 : 0 < m := minpoly.natDegree_pos hint
  have hmp : m < p := lt_of_le_of_lt hdeg' hdeg
  have hmk : (m : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro hd; exact absurd (Nat.le_of_dvd hm0 hd) (not_le.mpr hmp)
  have hmw : w (m : Ω) = 1 := by
    haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
    refine Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_natCast_eq_one p m ?_
    rw [← map_natCast (algebraMap k Ω)]; exact (_root_.map_ne_zero _).2 hmk
  have hm0Ω : (m : Ω) ≠ 0 := by intro h0; rw [h0, map_zero] at hmw; exact zero_ne_one hmw
  set P := f.map (algebraMap E' Ω)
  have hPm : P.Monic := (minpoly.monic hint).map _
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : Multiset.card P.roots = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  have hsum : P.roots.sum ∈ E' := by
    have h1 := hsplit.nextCoeff_eq_neg_sum_roots_of_monic hPm
    rw [nextCoeff_map (algebraMap E' Ω).injective] at h1
    have e : P.roots.sum = -(algebraMap E' Ω f.nextCoeff) := by rw [h1, neg_neg]
    rw [e]; exact neg_mem (SetLike.coe_mem _)
  have hzpE' : z ^ p ∈ E' := hEE' _ hzp
  have hconj : ∀ x ∈ P.roots, w (z - x) = w (z - τ) := by
    intro x hx
    have hx' : aeval x f = 0 := by
      rw [← eval_map_algebraMap]; exact (mem_roots hPm.ne_zero).mp hx
    have huint : IsIntegral E' (z ^ p - τ ^ p) :=
      (isIntegral_algebraMap (x := (⟨z ^ p, hzpE'⟩ : E'))).sub (hint.pow p)
    have h1 : aeval τ ((minpoly E' (z ^ p - τ ^ p)).comp (C (⟨z ^ p, hzpE'⟩ : E') - X ^ p)) = 0 := by
      simp [aeval_comp]
    have h2 := isRoot_conj E' τ x hint hx' _ h1
    have h3 : aeval (z ^ p - x ^ p) (minpoly E' (z ^ p - τ ^ p)) = 0 := by
      simpa [aeval_comp] using h2
    have h4 := hG _ _ huint h3
    have e1 : z ^ p - x ^ p = (z - x) ^ p := by rw [sub_pow_char]
    have e2 : z ^ p - τ ^ p = (z - τ) ^ p := by rw [sub_pow_char]
    rw [e1, e2, map_pow, map_pow] at h4
    rcases lt_trichotomy (w (z - x)) (w (z - τ)) with hl | he | hg
    · exact absurd h4 (pow_lt_pow_left₀ hl zero_le hp.ne_zero).ne
    · exact he
    · exact absurd h4 (pow_lt_pow_left₀ hg zero_le hp.ne_zero).ne'
  set c := P.roots.sum / (m : Ω)
  have hcE' : c ∈ E' := E'.div_mem hsum (_root_.natCast_mem E' m)
  have hzc : w (z - c) ≤ w (z - τ) := by
    have e : z - c = (P.roots.map fun x => z - x).sum / (m : Ω) := by
      rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard,
        Multiset.map_id', nsmul_eq_mul]
      simp only [c]; field_simp
    rw [e, map_div₀, hmw, div_one]
    apply valuation_multiset_sum_le
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    exact (hconj x hx).le
  have hdle : LocalUniformization.dist w z E ≤ w (z - c) := by rw [← hdist z]; exact dist_root_le w E' z c hcE'
  have hDistLe : LocalUniformization.dist w z E ≤ w (z - τ) := hdle.trans hzc
  refine ⟨hDistLe, fun hna => lt_of_le_of_ne hDistLe fun heq => ?_⟩
  rcases eq_zero_or_pos (LocalUniformization.dist w z E) with h0 | hpos
  · have hzτ : z = τ := sub_eq_zero.mp ((Valuation.zero_iff w).mp (h0 ▸ heq).symm)
    have hirr : Irreducible (X ^ p - C (⟨z ^ p, hzp⟩ : E)) := by
      refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hz ?_
      have h5 : (b : Ω) ^ p = z ^ p := by simpa using congrArg Subtype.val hb
      have h6 : ((b : Ω) - z) ^ p = 0 := by rw [sub_pow_char, h5, sub_self]
      have h7 : (b : Ω) = z := sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp h6)
      exact h7 ▸ b.2
    have hmin : X ^ p - C (⟨z ^ p, hzp⟩ : E) = minpoly E z :=
      minpoly.eq_of_irreducible_of_monic hirr (by simp) (monic_X_pow_sub_C _ hp.ne_zero)
    have hdz : (minpoly E z).natDegree = p := by rw [← hmin, natDegree_X_pow_sub_C]
    rw [hzτ] at hdz
    omega
  · have hch : c ∈ henselization w E := by rw [← hE']; exact hcE'
    obtain ⟨c₁, hc₁, hcc⟩ := hch.2 _ hpos
    have hzc_eq : w (z - c) = LocalUniformization.dist w z E := le_antisymm (hzc.trans heq.ge) hdle
    apply hna c₁ hc₁
    have e : z - c₁ = (z - c) + (c - c₁) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hzc_eq]; exact hcc), hzc_eq]

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
