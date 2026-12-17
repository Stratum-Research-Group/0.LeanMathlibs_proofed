import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.IntegralValuationBounds.ValuationLeOne
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RootContinuity
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma valuation_add_mul_le {a b : Ω} {R X : ℝ≥0} (ha : w a * R ≤ X) (hb : w b * R ≤ X) :
    w (a + b) * R ≤ X := by
  rcases le_max_iff.mp (w.map_add a b) with h | h
  · exact (mul_le_mul_of_nonneg_right h zero_le).trans ha
  · exact (mul_le_mul_of_nonneg_right h zero_le).trans hb

lemma valuation_multiset_sum_mul_le (R X : ℝ≥0) : ∀ t : Multiset Ω, (∀ a ∈ t, w a * R ≤ X) → w t.sum * R ≤ X := by
  intro t
  induction t using Multiset.induction_on with
  | empty => intro _; simp
  | cons a t ih =>
    intro h
    rw [Multiset.sum_cons]
    exact valuation_add_mul_le w (h a (Multiset.mem_cons_self _ _))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

lemma valuation_multiset_sum_le (X : ℝ≥0) (t : Multiset Ω) (h : ∀ a ∈ t, w a ≤ X) : w t.sum ≤ X := by
  have := valuation_multiset_sum_mul_le w 1 X t (fun a ha => by simpa using h a ha)
  simpa using this

lemma valuation_prod_sub_pow_le (R ρ : ℝ≥0) (y : Ω) (hy : w y ≤ R) :
    ∀ s : Multiset Ω, (∀ x ∈ s, w x ≤ R) → (∀ x ∈ s, w (x - y) ≤ ρ) →
    w (s.prod - y ^ Multiset.card s) * R ≤ ρ * R ^ Multiset.card s := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _ _; simp
  | cons x s ih =>
    intro h1 h2
    have hx := h1 x (Multiset.mem_cons_self _ _)
    have hxy := h2 x (Multiset.mem_cons_self _ _)
    have ih' := ih (fun z hz => h1 z (Multiset.mem_cons_of_mem hz))
      (fun z hz => h2 z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have e : x * s.prod - y ^ Multiset.card s * y =
        x * (s.prod - y ^ Multiset.card s) + (x - y) * y ^ Multiset.card s := by ring
    rw [e]
    apply valuation_add_mul_le
    · rw [map_mul, mul_assoc]
      calc w x * (w (s.prod - y ^ Multiset.card s) * R) ≤ R * (ρ * R ^ Multiset.card s) :=
            mul_le_mul' hx ih'
        _ = ρ * (R ^ Multiset.card s * R) := by ring
    · rw [map_mul, map_pow]
      calc w (x - y) * w y ^ Multiset.card s * R ≤ ρ * R ^ Multiset.card s * R := by gcongr
        _ = ρ * (R ^ Multiset.card s * R) := by ring

lemma valuation_esymm_sub_le (R ρ : ℝ≥0) (y : Ω) (hy : w y ≤ R) (s : Multiset Ω)
    (h1 : ∀ x ∈ s, w x ≤ R) (h2 : ∀ x ∈ s, w (x - y) ≤ ρ) (q : ℕ) :
    w (s.esymm q - ((Multiset.card s).choose q : Ω) * y ^ q) * R ≤ ρ * R ^ q := by
  have e : s.esymm q - ((Multiset.card s).choose q : Ω) * y ^ q =
      ((s.powersetCard q).map fun t => t.prod - y ^ q).sum := by
    rw [Multiset.sum_map_sub, Multiset.esymm, Multiset.map_const', Multiset.sum_replicate,
      Multiset.card_powersetCard, nsmul_eq_mul]
  rw [e]
  apply valuation_multiset_sum_mul_le
  intro a ha
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨hts, htq⟩ := Multiset.mem_powersetCard.mp ht
  have := valuation_prod_sub_pow_le w R ρ y hy t (fun x hx => h1 x (Multiset.mem_of_le hts hx))
    (fun x hx => h2 x (Multiset.mem_of_le hts hx))
  rwa [htq] at this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

lemma chosen_root_eq (p : ℕ) [Fact p.Prime] [CharP k p] (j m' : ℕ) :
    (((p ^ j * m').choose (p ^ j) : ℕ) : k) = m' := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  have h1 : ((X + 1 : k[X]) ^ (p ^ j * m')).coeff (p ^ j) = (((p ^ j * m').choose (p ^ j) : ℕ) : k) :=
    coeff_X_add_one_pow k _ _
  have h2 : (X + 1 : k[X]) ^ (p ^ j * m') = expand k (p ^ j) ((X + 1) ^ m') := by
    rw [pow_mul, add_pow_char_pow, one_pow, map_pow]
    simp
  rw [← h1, h2, coeff_expand hq, if_pos dvd_rfl, Nat.div_self hq, coeff_X_add_one_pow,
    Nat.choose_one_right]

lemma dist_root_le (E : IntermediateField k Ω) (T c : Ω) (hc : c ∈ E) : LocalUniformization.dist w T E ≤ w (T - c) := by
  unfold LocalUniformization.dist
  exact ciInf_le (f := fun c : E => w (T - c)) (OrderBot.bddBelow _) ⟨c, hc⟩

lemma valuation_minpoly_le_of_isRoot (F : IntermediateField k Ω) (G : Polynomial Ω) (hG : G ≠ 0)
    (hc : ∀ i, G.coeff i ∈ F) (τ : Ω) (hr : G.eval τ = 0) :
    IsIntegral F τ ∧ (minpoly F τ).natDegree ≤ G.natDegree := by
  have hl : G ∈ lifts (algebraMap F Ω) :=
    (lifts_iff_coeff_lifts G).mpr fun n => ⟨⟨G.coeff n, hc n⟩, rfl⟩
  obtain ⟨G₀, hmap⟩ := (mem_lifts G).mp hl
  have hdeg : G₀.natDegree = G.natDegree := by rw [← hmap, natDegree_map]
  have h0 : G₀ ≠ 0 := by
    rintro rfl; exact hG (by simp [← hmap])
  have hroot : aeval τ G₀ = 0 := by rw [← eval_map_algebraMap, hmap, hr]
  have hint : IsIntegral F τ := (isAlgebraic_iff_isIntegral.mp ⟨G₀, h0, hroot⟩)
  refine ⟨hint, ?_⟩
  rw [← hdeg]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F τ h0 hroot)

lemma prod_X_sub_C_comp_add (E : IntermediateField k Ω) (f : E[X]) (hf : f.Monic) (c : E) :
    (((f.map (algebraMap E Ω)).roots.map fun x => x - (c : Ω)).map fun x => X - C x).prod =
      (f.comp (X + C c)).map (algebraMap E Ω) := by
  have hs : (f.map (algebraMap E Ω)).Splits := IsAlgClosed.splits _
  rw [Polynomial.map_comp, Polynomial.map_add, map_X, map_C]
  conv_rhs => rw [hs.eq_prod_roots_of_monic (hf.map _)]
  rw [multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp only [Function.comp_apply, sub_comp, X_comp, C_comp, C_sub]
  simp only [IntermediateField.algebraMap_apply]
  ring

theorem exists_root_near_of_monic_coeff_near (p : ℕ) [Fact p.Prime] [CharP k p] (hw : trivialValuation k Ω w) (E : IntermediateField k Ω)
    (T τ : Ω) (hτ : IsIntegral E τ)
    (h : ∀ τ', aeval τ' (minpoly E τ) = 0 → w (T - τ') < LocalUniformization.dist w T E) :
    ∃ j : ℕ, 0 < j ∧ p ^ j ≤ (minpoly E τ).natDegree ∧
      ∃ a ∈ E, w (T ^ p ^ j - a) < LocalUniformization.dist w T E ^ p ^ j := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hp : p.Prime := Fact.out
  set ρ₁ := LocalUniformization.dist w T E with hρ₁def
  set f := minpoly E τ with hfdef
  have hfm : f.Monic := minpoly.monic hτ
  have hP0 : f.map (algebraMap E Ω) ≠ 0 := (hfm.map _).ne_zero
  have hroots : ∀ x ∈ (f.map (algebraMap E Ω)).roots, w (T - x) < ρ₁ := by
    intro x hx
    apply h
    rw [← eval_map_algebraMap]
    exact (mem_roots hP0).mp hx
  have hτs : τ ∈ (f.map (algebraMap E Ω)).roots := by
    rw [mem_roots hP0, IsRoot, eval_map_algebraMap]; exact minpoly.aeval E τ
  have hcard : Multiset.card (f.map (algebraMap E Ω)).roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  obtain ⟨τm, hτm, hmax⟩ := Finset.exists_max_image (f.map (algebraMap E Ω)).roots.toFinset
    (fun x => w (T - x)) ⟨τ, Multiset.mem_toFinset.mpr hτs⟩
  set ρ := w (T - τm)
  have hρ : ρ < ρ₁ := hroots τm (Multiset.mem_toFinset.mp hτm)
  have hle : ∀ x ∈ (f.map (algebraMap E Ω)).roots, w (T - x) ≤ ρ :=
    fun x hx => hmax x (Multiset.mem_toFinset.mpr hx)
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt zero_le hρ
  set m := f.natDegree
  have hm0 : m ≠ 0 := (minpoly.natDegree_pos hτ).ne'
  set j := m.factorization p
  set q := p ^ j
  set m' := m / q
  have hqm : q * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hm' : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp hm0
  have hq0 : q ≠ 0 := (pow_pos hp.pos j).ne'
  have hqle : q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) ⟨m', hqm.symm⟩
  have hC : w ((m.choose q : ℕ) : Ω) = 1 := by
    have e1 : (((m.choose q : ℕ)) : k) = m' := by rw [← hqm]; exact chosen_root_eq p j m'
    have e2 : (((m.choose q : ℕ)) : Ω) = algebraMap k Ω (m' : k) := by rw [← e1, map_natCast]
    rw [e2, map_natCast]
    refine Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_natCast_eq_one p m' ?_
    rwa [Ne, CharP.cast_eq_zero_iff Ω p]
  have hC0 : ((m.choose q : ℕ) : Ω) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hC; exact zero_ne_one hC
  have hev : ∀ᶠ R in nhds ρ₁, ρ * R ^ q < ρ₁ ^ q * R := by
    have t1 : Filter.Tendsto (fun R : ℝ≥0 => ρ * R ^ q) (nhds ρ₁) (nhds (ρ * ρ₁ ^ q)) :=
      (continuous_const.mul (continuous_pow q)).tendsto ρ₁
    have t2 : Filter.Tendsto (fun R : ℝ≥0 => ρ₁ ^ q * R) (nhds ρ₁) (nhds (ρ₁ ^ q * ρ₁)) :=
      (continuous_const.mul continuous_id).tendsto ρ₁
    refine t1.eventually_lt t2 ?_
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hρ (pow_pos hρ₁ q)
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨ρ₁ + 1, lt_add_one ρ₁⟩
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt (f := fun c : E => w (T - c))
    (show LocalUniformization.dist w T E < u from hu)
  have hcR : ρ₁ ≤ w (T - c) := dist_root_le w E T c c.2
  have hkey : ρ * w (T - c) ^ q < ρ₁ ^ q * w (T - c) := hsub ⟨hcR, hc⟩
  set R := w (T - c)
  set t := (f.map (algebraMap E Ω)).roots.map fun x => x - (c : Ω)
  have htcard : Multiset.card t = m := by simp [t, hcard]
  have hesymm : t.esymm q ∈ E := by
    have h1 := Multiset.prod_X_sub_C_coeff t (k := m - q) (by rw [htcard]; omega)
    rw [htcard, Nat.sub_sub_self hqle, prod_X_sub_C_comp_add E f hfm c, coeff_map] at h1
    have : t.esymm q = (-1) ^ q * algebraMap E Ω ((f.comp (X + C c)).coeff (m - q)) := by
      rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [this]
    exact E.mul_mem (_root_.pow_mem (neg_mem (one_mem E)) q) (SetLike.coe_mem _)
  set y := τ - (c : Ω)
  have hwτ : w (T - τ) ≤ ρ := hle τ hτs
  have hy : w y ≤ R := by
    have : y = (T - c) - (T - τ) := by simp only [y]; ring
    rw [this]; exact (w.map_sub _ _).trans (max_le le_rfl (hwτ.trans (hρ.le.trans hcR)))
  have h1 : ∀ x ∈ t, w x ≤ R := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := Multiset.mem_map.mp hx
    have : x₀ - (c : Ω) = (T - c) - (T - x₀) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le le_rfl ((hle x₀ hx₀).trans (hρ.le.trans hcR)))
  have h2 : ∀ x ∈ t, w (x - y) ≤ ρ := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := Multiset.mem_map.mp hx
    have : x₀ - (c : Ω) - y = (T - τ) - (T - x₀) := by simp only [y]; ring
    rw [this]; exact (w.map_sub _ _).trans (max_le hwτ (hle x₀ hx₀))
  have hbound := valuation_esymm_sub_le w R ρ y hy t h1 h2 q
  rw [htcard] at hbound
  set b := t.esymm q / ((m.choose q : ℕ) : Ω)
  have hyb : w (y ^ q - b) < ρ₁ ^ q := by
    have e : y ^ q - b = (((m.choose q : ℕ) : Ω) * y ^ q - t.esymm q) / ((m.choose q : ℕ) : Ω) := by
      simp only [b]; field_simp
    have : w (y ^ q - b) = w (t.esymm q - ((m.choose q : ℕ) : Ω) * y ^ q) := by
      rw [e, map_div₀, hC, div_one, Valuation.map_sub_swap]
    rw [this]
    exact lt_of_mul_lt_mul_right (hbound.trans_lt hkey) zero_le
  have hTc : (T - c) ^ q = (T - τ) ^ q + y ^ q := by
    rw [← add_pow_char_pow]; congr 1; simp only [y]; ring
  have hValSubPowLt : w (T ^ q - (b + (c : Ω) ^ q)) < ρ₁ ^ q := by
    have e : T ^ q - (b + (c : Ω) ^ q) = (T - τ) ^ q + (y ^ q - b) := by
      rw [← add_sub_assoc, ← hTc, sub_pow_char_pow]; ring
    rw [e]
    refine (w.map_add _ _).trans_lt (max_lt ?_ hyb)
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_lt hwτ hρ) zero_le hq0
  have hbE : b + (c : Ω) ^ q ∈ E := E.add_mem (E.div_mem hesymm (_root_.natCast_mem E _)) (_root_.pow_mem c.2 q)
  refine ⟨j, Nat.pos_of_ne_zero fun hj0 => ?_, hqle, _, hbE, hValSubPowLt⟩
  have hq1 : q = 1 := by simp only [q, hj0, pow_zero]
  simp only [hq1, pow_one] at hValSubPowLt hbE
  exact absurd (dist_root_le w E T _ hbE) (not_le.mpr hValSubPowLt)

end

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RootContinuity
