import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.Roots
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem sum_le (s : ℝ≥0) (U : Ω) (t : Multiset Ω) (h : ∀ x ∈ t, w (U - x) ≤ s) :
    w ((Multiset.card t : Ω) * U - t.sum) ≤ s := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have e : ((Multiset.card t + 1 : ℕ) : Ω) * U - (a + t.sum) =
        (U - a) + ((Multiset.card t : Ω) * U - t.sum) := by
      push_cast; ring
    rw [e]
    exact (w.map_add _ _).trans (max_le (h a (Multiset.mem_cons_self a t))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)))

theorem average_le [IsAlgClosed Ω] {p : ℕ} (hp : p.Prime) (hp1 : w (p : Ω) < 1) (E : IntermediateField k Ω) (U τ : Ω) (s : ℝ≥0)
    (hτ : IsIntegral E τ) (hm : ¬ p ∣ (minpoly E τ).natDegree)
    (h : ∀ τ', aeval τ' (minpoly E τ) = 0 → w (U - τ') ≤ s) : ∃ μ ∈ E, w (U - μ) ≤ s := by
  set f := minpoly E τ with hf
  have hfm : f.Monic := minpoly.monic hτ
  have hP0 : f.map (algebraMap E Ω) ≠ 0 := (hfm.map _).ne_zero
  set t := (f.map (algebraMap E Ω)).roots with ht
  have hcard : Multiset.card t = f.natDegree := by
    rw [ht, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  have hsum : t.sum = -algebraMap E Ω f.nextCoeff := by
    have := (IsAlgClosed.splits (f.map (algebraMap E Ω))).nextCoeff_eq_neg_sum_roots_of_monic (hfm.map _)
    rw [nextCoeff_map (algebraMap E Ω).injective] at this
    rw [this, neg_neg]
  have hle : ∀ x ∈ t, w (U - x) ≤ s := fun x hx => h x (by
    rw [← eval_map_algebraMap]; exact (mem_roots hP0).mp hx)
  have hw1 : w ((f.natDegree : ℕ) : Ω) = 1 := Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.valuation_natCast_eq_one w hp hp1 hm
  have h0 : ((f.natDegree : ℕ) : Ω) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  refine ⟨t.sum / (f.natDegree : Ω),
    E.div_mem (by rw [hsum]; exact neg_mem (SetLike.coe_mem _)) (_root_.natCast_mem E _), ?_⟩
  have e : U - t.sum / (f.natDegree : Ω) = ((Multiset.card t : Ω) * U - t.sum) / (f.natDegree : Ω) := by
    rw [hcard]; field_simp
  rw [e, map_div₀, hw1, div_one]
  exact sum_le w s U t hle

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω]

theorem not_exists_root_of_henselian {p : ℕ} (hp : p.Prime) (hp1 : w (p : Ω) < 1) (E : IntermediateField k Ω) (hE : HasIsomorphicValueGroup w E) {b : Ω}
    (hbE : b ∉ E) (hpow : b ^ p ∈ E) {α : Ω} (hα : IsIntegral E α) (hdeg : (minpoly E α).natDegree < p) :
    ∃ μ ∈ E, w (b - μ) ≤ w (b - α) := by
  have hb0 : b ≠ 0 := fun h => hbE (h ▸ E.zero_mem)
  have hbint := isIntegral_root E hp.pos hpow
  have hm0 : 0 < (minpoly E α).natDegree := minpoly.natDegree_pos hα
  set M : IntermediateField k Ω := (E⟮α⟯).restrictScalars k with hM
  have hEM : E ≤ M := fun x hx => (E⟮α⟯).algebraMap_mem ⟨x, hx⟩
  have hαM : α ∈ M := mem_adjoin_simple_self E α
  have hMint : ∀ a ∈ M, IsIntegral E a := fun a ha => by
    have := isAlgebraic_adjoin_simple hα
    exact (IntermediateField.isIntegral_iff).1 (Algebra.IsIntegral.isIntegral (R := E) (⟨a, ha⟩ : E⟮α⟯))
  have hbM : b ∉ M := fun hb => by
    have h1 : E⟮b⟯ ≤ E⟮α⟯ := adjoin_simple_le_iff.2 hb
    have h2 := finrank_dvd_of_le_right h1
    rw [adjoin.finrank hbint, adjoin.finrank hα, minpoly_root_eq E hp hbE hpow, natDegree_X_pow_sub_C] at h2
    exact absurd (Nat.le_of_dvd hm0 h2) (not_le.2 hdeg)
  have hMG : HasIsomorphicValueGroup w M := HenselizationCompletionIsometry.isometry_lift hE hEM hMint
  have key : ∀ ξ : Ω, ξ ^ p = 1 → w (b - ξ * b) ≤ w (b - α) := fun ξ hξ => by
    have h1 := algEquiv_adjoin_root M hMG hp hbM (hEM hpow) hξ hαM
    have e : b - ξ * b = (b - α) - (ξ * b - α) := by ring
    rw [e]; exact (w.map_sub _ _).trans (max_le le_rfl h1.le)
  refine average_le w hp hp1 E b α _ hα (fun h => absurd (Nat.le_of_dvd hm0 h) (not_le.2 hdeg)) fun α' hα' => ?_
  obtain ⟨b', h1, h2⟩ := Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.exists_conj_pair E hα hbint hα'
  have h3 : b' ^ p = b ^ p := by
    have := h1 (X ^ p - C (⟨b ^ p, hpow⟩ : E)) (by
      simp only [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _)
    simp only [map_sub, map_pow, aeval_X, aeval_C] at this
    exact sub_eq_zero.1 this
  have h4 : w (α' - b') = w (α - b) := hE _ _ (hα.sub hbint) h2
  have h5 : (b' / b) ^ p = 1 := by rw [div_pow, h3, div_self (pow_ne_zero _ hb0)]
  have h6 := key _ h5
  rw [div_mul_cancel₀ _ hb0] at h6
  have e : b - α' = (b - b') - (α' - b') := by ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le h6 ?_)
  rw [h4, Valuation.map_sub_swap]

theorem not_exists_root {p : ℕ} (hp : p.Prime) (hp1 : w (p : Ω) < 1) (K : IntermediateField k Ω) {b : Ω} (hpow : b ^ p ∈ K)
    (hd : 0 < LocalUniformization.dist w b K) {F : K[X]} (hF : F ≠ 0) (hdeg : F.natDegree < p) {α : Ω} (hα : aeval α F = 0) :
    ∃ h ∈ K, w (b - h) ≤ w (b - α) := by
  obtain ⟨hKE, hE, hcl, hdist⟩ := henselian_root_lift w K
  set E := henselizationField w K
  let _ : Algebra K E := (IntermediateField.inclusion hKE).toAlgebra
  have : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hF' : F.map (algebraMap K E) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K E).injective).2 hF
  have hα' : aeval α (F.map (algebraMap K E)) = 0 := by rw [aeval_map_algebraMap]; exact hα
  have hint : IsIntegral E α := isAlgebraic_iff_isIntegral.1 ⟨_, hF', hα'⟩
  have hm : (minpoly E α).natDegree < p :=
    lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd E α hα') hF') (by rwa [natDegree_map])
  obtain ⟨μ, hμ, hle⟩ :=
    not_exists_root_of_henselian w hp hp1 E hE (not_mem_of_dist w (by rw [hdist]; exact hd)) (hKE hpow) hint hm
  obtain ⟨h, hh, hlt⟩ := hcl μ hμ _ hd
  refine ⟨h, hh, ?_⟩
  have h1 := dist_le w b K hh
  have e : b - h = (b - μ) + (μ - h) := by ring
  by_contra hcon
  rw [not_le] at hcon
  have h2 : w (b - h) ≤ max (w (b - μ)) (w (μ - h)) := by rw [e]; exact w.map_add _ _
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd (h3.trans hle) (not_le.2 hcon)
  · exact absurd (h1.trans h3) (not_le.2 hlt)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
