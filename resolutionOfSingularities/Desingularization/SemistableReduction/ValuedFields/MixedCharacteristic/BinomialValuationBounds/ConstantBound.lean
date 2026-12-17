import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.RootCenter
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.ValuationEstimate
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ConstantReduction
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.FarRoot
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicallyClosedValuedField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.Henselization.HenselLemmaKrasner
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.ChartExpansion.GaloisDescent

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem pow_sub_pow_close_of_valuation_lt {p : ℕ} (hp : p.Prime) {U c τ : Ω} {j : ℕ} {ρ R : ℝ≥0} (hR : w (U - c) ≤ R) (hρR : ρ ≤ R)
    (hτ : w (U - τ) < ρ) (hadm : 0 < j → w (p : Ω) * R ^ p ^ j < ρ ^ p ^ j) :
    w ((τ - c) ^ p ^ j - (U - c) ^ p ^ j) < ρ ^ p ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, pow_one]
    have : τ - c - (U - c) = -(U - τ) := by ring
    rw [this, Valuation.map_neg]; exact hτ
  · exact pow_sub_pow_close w hp hR hρR hτ (hadm hj)

theorem exists_root_close_of_valuation_lt {p : ℕ} (hp : p.Prime) {x y : Ω} {j : ℕ} {ρ R : ℝ≥0} (hx : w x ≤ R) (hy : w y ≤ R)
    (h : w (x ^ p ^ j - y ^ p ^ j) < ρ ^ p ^ j) (hadm : 0 < j → w (p : Ω) * R ^ p ^ j < ρ ^ p ^ j) : w (x - y) < ρ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using h
  · exact exists_root_close w hp hx hy h (hadm hj)

end

theorem constant_bound_at_zero {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Fact p.Prime] [IsAlgClosed Ω] {ϑ : ℝ≥0} (hpϑ : w (p : Ω) < ϑ) (hϑ : ϑ < 1)
    (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) (hI : ValuedFieldExtensions.HenselizationHasIsomorphicValueGroup k Ω w) (hU : ValuedFieldExtensions.IsomorphismLifts k Ω w) (hK : ValuedFieldExtensions.KrasnerLemma k Ω w)
    (hKA : ValuedFieldExtensions.KrasnerApproximation k Ω w) (h1 : IsAffineOneReducible k Ω w p) : IsConstantReducible k Ω w p ϑ := by
  classical
  intro l U τ _ _ hτ hUτ
  have hp : p.Prime := Fact.out
  set ρ := dist w U l with hρdef
  have hρ : 0 < ρ := lt_of_le_of_lt zero_le hUτ
  obtain ⟨⟨E0, hE0⟩, hsub, -, hrest⟩ := hB l
  obtain ⟨-, -, hdist⟩ := hrest E0 hE0
  have hfE : heightFunction w l = E0 := by
    show adjoin k (henselization w l) = E0
    rw [← hE0, adjoin_self]
  have hlE : l ≤ E0 := fun x hx => by
    have : x ∈ (E0 : Set Ω) := hE0 ▸ hsub hx
    exact this
  have hG : HasIsomorphicValueGroup w E0 := hI l E0 hE0
  have hdE : dist w U E0 = ρ := hdist U
  have hτE : IsIntegral E0 τ := isIntegral_mono hlE hτ
  have : CharZero E0 := charZero_of_injective_algebraMap (algebraMap k E0).injective
  have hse : IsSeparable E0 τ := (minpoly.irreducible hτE).separable
  let M := galoisAction E0 τ
  have : FiniteDimensional E0 M := finiteDimensional_splittingField E0 τ
  have : IsGalois E0 M := isGalois_splittingField E0 τ hse
  let t : M := ⟨τ, mem_splittingField E0 τ hse⟩
  let H := GaloisSubgroup w hG t ρ hρ
  let E' := invariantField E0 M H
  have hEE' : E0 ≤ E' := le_invariantField H
  have hG' : HasIsomorphicValueGroup w E' := (hU E0 hG).2 E' hEE' (fun a ha => isIntegral_coe (⟨a, mem_of_mem_invariantField ha⟩ : M))
  have hτE' : IsIntegral E' τ := isIntegral_mono hEE' hτE
  have hconj : ∀ τs, aeval τs (minpoly E' τ) = 0 → w (U - τs) < ρ := by
    intro τs hτs
    obtain ⟨σ, hσH, hσ⟩ := exists_of_isRoot H t τs hτs
    have h2 : w (τs - τ) < ρ := by
      have := (mem_subgroup w).1 hσH
      rw [hσ] at this; exact this
    exact sub_lt w hUτ (by rw [w.map_sub_swap]; exact h2)
  have hP0 : (minpoly E' τ).map (algebraMap E' Ω) ≠ 0 := ((minpoly.monic hτE').map _).ne_zero
  have hτs : τ ∈ ((minpoly E' τ).map (algebraMap E' Ω)).roots := by
    rw [mem_roots hP0, IsRoot, eval_map_algebraMap]; exact minpoly.aeval E' τ
  obtain ⟨τm, hτm, hmax⟩ := Finset.exists_max_image ((minpoly E' τ).map (algebraMap E' Ω)).roots.toFinset
    (fun x => w (U - x)) ⟨τ, Multiset.mem_toFinset.mpr hτs⟩
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ', ρ' = w (U - τm) := ⟨_, rfl⟩
  have hρ' : ρ' < ρ := by
    rw [hρ'def]
    refine hconj τm ?_
    rw [← eval_map_algebraMap]; exact (mem_roots hP0).mp (Multiset.mem_toFinset.mp hτm)
  have hle' : ∀ τs, aeval τs (minpoly E' τ) = 0 → w (U - τs) ≤ ρ' := fun τs h => by
    rw [hρ'def]
    exact hmax τs (Multiset.mem_toFinset.mpr ((mem_roots hP0).2 (by rw [IsRoot, eval_map_algebraMap]; exact h)))
  obtain ⟨m, hm⟩ : ∃ m, m = (minpoly E' τ).natDegree := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by rw [hm]; exact (minpoly.natDegree_pos hτE').ne'
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = m.factorization p := ⟨_, rfl⟩
  obtain ⟨m', hm'def⟩ : ∃ m', m' = m / p ^ j0 := ⟨_, rfl⟩
  have hqm : p ^ j0 * m' = m := by rw [hm'def, hj0]; exact Nat.ordProj_mul_ordCompl_eq_self m p
  have hm' : ¬ p ∣ m' := by rw [hm'def, hj0]; exact Nat.not_dvd_ordCompl hp hm0
  obtain ⟨c, hcl, hconv, hc0, hadm0, hc2⟩ :=
    exists_center w l U (w (p : Ω)) ϑ ρ' (p ^ j0) hρ hpϑ hρ' (pow_pos hp.pos j0)
  have hex : ∃ j : ℕ, j ≤ j0 ∧ ∃ c' ∈ E', ∃ b ∈ E',
      w (p : Ω) * w (U - c') ^ p ^ j < ϑ * ρ ^ p ^ j ∧ w ((U - c') ^ p ^ j - b) < ρ ^ p ^ j := by
    by_cases hlt : dist w U E' < ρ
    · obtain ⟨c', hc', hcl'⟩ := exists_lt_dist w hlt
      refine ⟨0, Nat.zero_le _, c', hc', 0, E'.zero_mem, ?_, by simpa using hcl'⟩
      simp only [pow_zero, pow_one]
      exact mul_lt_mul'' hpϑ hcl' zero_le zero_le
    · have hd' : dist w U E' = ρ := le_antisymm (hdE ▸ dist_antitone w hEE' U) (not_lt.1 hlt)
      have hA := (h1 E' U τ ρ' j0 m' hτE' (by rw [hd']; exact hρ') hle' (by rw [hqm, hm]) hm').2
        c (hEE' (hlE hcl)) (by rw [hd']; exact hc2)
      obtain ⟨b, hb, hbl⟩ := hA
      exact ⟨j0, le_rfl, c, hEE' (hlE hcl), b, hb, hadm0, hbl.trans_lt hc2⟩
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨hjle, c1, hc1, b1, hb1, hadm1, hlt1⟩ := Nat.find_spec hex
  rw [← hjdef] at hjle hadm1 hlt1
  have hmin : ∀ i < j, ∀ c' ∈ E', ∀ b ∈ E', w (p : Ω) * w (U - c') ^ p ^ i < ϑ * ρ ^ p ^ i →
      ρ ^ p ^ i ≤ w ((U - c') ^ p ^ i - b) := by
    intro i hi c' hc' b hb hA
    by_contra hcon
    exact Nat.find_min hex (hjdef ▸ hi) ⟨hi.le.trans hjle, c', hc', b, hb, hA, not_le.1 hcon⟩
  set q := p ^ j with hq
  have hϑρ : ϑ * ρ ^ q ≤ ρ ^ q := mul_le_of_le_one_left zero_le hϑ.le
  obtain ⟨cf, hcfl, a0, ha0, hconvf, hc0f, hj0f, hadmf, hUa0⟩ : ∃ cf ∈ l, ∃ a0 ∈ E', IsConvergent w U cf ∧ (ρ = w U → cf = 0) ∧
      (j = 0 → cf = 0) ∧ (0 < j → w (p : Ω) * w (U - cf) ^ q < ϑ * ρ ^ q) ∧ w ((U - cf) ^ q - a0) < ρ ^ q := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · refine ⟨0, l.zero_mem, b1 + c1, E'.add_mem hb1 hc1, Or.inl rfl, fun _ => rfl, fun _ => rfl,
        fun h => absurd hj h.ne', ?_⟩
      have e : (U - 0) ^ q - (b1 + c1) = (U - c1) ^ q - b1 := by
        rw [hq, hj]; ring
      rw [e]; exact hlt1
    · have hcR : ρ ≤ w (U - c) := dist_le w hcl
      have hadmc : w (p : Ω) * w (U - c) ^ q < ϑ * ρ ^ q :=
        (bound_mono w hp hjle hcR (⟨hcl, hadm0⟩ : IsAdmissible w p ϑ ρ l U c j0)).2
      refine ⟨c, hcl, b1 + (c1 - c) ^ q, E'.add_mem hb1 (pow_mem (E'.sub_mem hc1 (hEE' (hlE hcl))) q), hconv, hc0,
        fun h => absurd h hj.ne', fun _ => hadmc, ?_⟩
      have hcc : w (c1 - c) ≤ max (w (U - c1)) (w (U - c)) := by
        have : c1 - c = (U - c) - (U - c1) := by ring
        rw [this]; exact (w.map_sub _ _).trans (le_of_eq (max_comm _ _))
      have h3 := valuation_add_pow_sub_le w hp (U - c1) (c1 - c) j (le_max_left _ (w (U - c))) hcc
      have hmx : w (p : Ω) * max (w (U - c1)) (w (U - c)) ^ p ^ j < ρ ^ q := by
        rcases le_total (w (U - c1)) (w (U - c)) with h | h
        · rw [max_eq_right h]; exact hadmc.trans_le hϑρ
        · rw [max_eq_left h]; exact hadm1.trans_le hϑρ
      have e : (U - c) ^ q - (b1 + (c1 - c) ^ q) =
          ((U - c1 + (c1 - c)) ^ q - ((U - c1) ^ q + (c1 - c) ^ q)) + ((U - c1) ^ q - b1) := by
        have : U - c1 + (c1 - c) = U - c := by ring
        rw [this]; ring
      rw [e]
      exact (w.map_add _ _).trans_lt (max_lt (h3.trans_lt hmx) hlt1)
  obtain ⟨R, hRdef⟩ : ∃ R, R = w (U - cf) := ⟨_, rfl⟩
  have hRle : w (U - cf) ≤ R := hRdef.ge
  have hρR : ρ ≤ R := hRdef ▸ dist_le w hcfl
  have hadm' : 0 < j → w (p : Ω) * R ^ p ^ j < ρ ^ p ^ j := fun h => hRdef ▸ (hadmf h).trans_le hϑρ
  have ha0M : a0 ∈ M := mem_of_mem_invariantField ha0
  have hsep0 : IsSeparable E0 a0 := isSeparable_coe (⟨a0, ha0M⟩ : M)
  obtain ⟨a, hwa, hsepl, hEa, hminp⟩ := hKA l E0 a0 (ρ ^ q) hE0 hsep0 (pow_pos hρ q)
  have haE' : a ∈ E' := by
    have : a ∈ E0 ⊔ k⟮a0⟯ := hEa ▸ (le_sup_right : k⟮a⟯ ≤ E0 ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
    exact (sup_le hEE' (adjoin_simple_le_iff.2 ha0)) this
  have hUa : w ((U - cf) ^ q - a) < ρ ^ q := sub_lt w hUa0 (by rw [w.map_sub_swap]; exact hwa)
  have hfar : ∀ a', aeval a' (minpoly E0 a) = 0 → a' ≠ a → ρ ^ q ≤ w (a' - a) := by
    intro a' ha' hne
    by_contra hlt
    replace hlt := not_le.1 hlt
    let am : M := ⟨a, mem_of_mem_invariantField haE'⟩
    let cm : M := algebraMap E0 M ⟨cf, hlE hcfl⟩
    obtain ⟨σ, hσ⟩ := exists_conj am a' ha'
    have hσH : σ ∈ H := by
      rw [mem_subgroup]
      have hτa : w ((τ - cf) ^ q - a) < ρ ^ q :=
        sub_lt w (g := (U - cf) ^ q) (pow_sub_pow_close_of_valuation_lt w hp hRle hρR hUτ hadm') hUa
      have hσc : ((σ (t - cm) : M) : Ω) = ((σ t : M) : Ω) - cf := by
        rw [map_sub, σ.commutes]; rfl
      have hσX : w ((((σ t : M) : Ω) - cf) ^ q - a') < ρ ^ q := by
        have h3 := nonempty_algEquiv w hG σ ((t - cm) ^ q - am)
        have e2 : ((σ ((t - cm) ^ q - am) : M) : Ω) = (((σ t : M) : Ω) - cf) ^ q - a' := by
          rw [map_sub, map_pow]; push_cast; rw [hσ, hσc]
        have e3 : (((t - cm) ^ q - am : M) : Ω) = (τ - cf) ^ q - a := by push_cast; rfl
        rw [e2, e3] at h3
        rw [h3]; exact hτa
      have hsum : w ((((σ t : M) : Ω) - cf) ^ q - (τ - cf) ^ q) < ρ ^ q := by
        have e4 : (((σ t : M) : Ω) - cf) ^ q - (τ - cf) ^ q =
            ((((σ t : M) : Ω) - cf) ^ q - a') + ((a' - a) + (a - (τ - cf) ^ q)) := by ring
        rw [e4]
        exact w.map_add_lt hσX (w.map_add_lt hlt (by rw [w.map_sub_swap]; exact hτa))
      have hwτ : w (τ - cf) ≤ R := by
        have : τ - cf = (U - cf) - (U - τ) := by ring
        rw [this]; exact (w.map_sub _ _).trans (max_le hRle (hUτ.le.trans hρR))
      have hwσ : w (((σ t : M) : Ω) - cf) ≤ R := by
        have h3 := nonempty_algEquiv w hG σ (t - cm)
        rw [hσc] at h3
        rw [h3]; exact hwτ
      have h5 := exists_root_close_of_valuation_lt w hp hwσ hwτ hsum hadm'
      rwa [sub_sub_sub_cancel_right] at h5
    have hfix : σ am = am := by
      obtain ⟨x, hx, hxa⟩ := mem_invariantField.1 haE'
      have : x = am := Subtype.ext hxa
      rw [← this]; exact hx σ hσH
    apply hne
    rw [← hσ, hfix]
  have hle : l ⊔ k⟮a⟯ ≤ E' := sup_le (hlE.trans hEE') (adjoin_simple_le_iff.2 haE')
  refine ⟨j, cf, a, (minpoly l a).map (algebraMap l Ω), ?_, ?_, hcfl, hj0f, hc0f, hconvf, ?_, ?_⟩
  · intro i; rw [coeff_map]; exact ((minpoly l a).coeff i).2
  · apply exists_far_root_of_roots
    · rw [eval_map, ← aeval_def, minpoly.aeval]
    · rw [derivative_map, eval_map, ← aeval_def]
      exact hsepl.aeval_derivative_ne_zero (minpoly.aeval l a)
    · intro b hb hba
      have hb' : eval b ((minpoly l a).map (algebraMap l Ω)) = 0 := (mem_roots'.1 hb).2
      rw [hminp] at hb'
      exact hfar b (by rw [aeval_def, ← eval_map]; exact hb') hba
  · refine ⟨(le_sup_right : k⟮a⟯ ≤ l ⊔ k⟮a⟯) (mem_adjoin_simple_self k a), (le_sup_left : l ≤ l ⊔ k⟮a⟯) hcfl,
      fun h => ⟨(le_sup_left : l ≤ l ⊔ k⟮a⟯) hcfl, hadmf h⟩, hUa, ?_⟩
    intro i hi c' hA b hb
    exact hmin i hi c' (hle hA.1) b (hle hb) hA.2
  · intro τ' hτ' hU'
    rw [hfE]
    have hτ'E := isIntegral_mono hlE hτ'
    have hGL : HasIsomorphicValueGroup w (E0 ⊔ k⟮τ'⟯) := (hU E0 hG).2 _ le_sup_left (isIntegral_sup hτ'E)
    refine hK E0 (E0 ⊔ k⟮τ'⟯) a ((τ' - cf) ^ q) le_sup_left hGL
      (isSeparable_coe (⟨a, mem_of_mem_invariantField haE'⟩ : M))
      (pow_mem (sub_mem ((le_sup_right : k⟮τ'⟯ ≤ E0 ⊔ k⟮τ'⟯) (mem_adjoin_simple_self k τ'))
        ((le_sup_left : E0 ≤ E0 ⊔ k⟮τ'⟯) (hlE hcfl))) q) ?_
    intro a' ha' hne
    have h1' : w (a - (τ' - cf) ^ q) < ρ ^ q := sub_lt w (g := (U - cf) ^ q) (by rw [w.map_sub_swap]; exact hUa)
      (by rw [w.map_sub_swap]; exact pow_sub_pow_close_of_valuation_lt w hp hRle hρR hU' hadm')
    calc w (a - (τ' - cf) ^ q) < ρ ^ q := h1'
      _ ≤ w (a' - a) := hfar a' ha' hne
      _ = w (a - a') := w.map_sub_swap _ _

theorem constant_bound_forall : AllConstantReducible.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hg hp1 ϑ hpϑ hϑ
  have : IsAlgClosed k := hg.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
  have hw : ValuedFieldExtensions.trivialValuation k Ω w := Or.inr hg
  exact constant_bound_at_zero hpϑ hϑ (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw) (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations.HenselLemma.isIso_of_valuation p hw) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.ringEquiv_lift hw)
    (ValuedFieldExtensions.AlgebraicallyClosedValuedField.krasner_lemma hw) (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations.HenselLemma.krasner_approximation p hw) (valuation_bound_at_zero w p hp1)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
