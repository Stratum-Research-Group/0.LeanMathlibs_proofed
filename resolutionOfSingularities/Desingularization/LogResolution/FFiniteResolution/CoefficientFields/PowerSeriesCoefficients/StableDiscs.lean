import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
open scoped NNReal
open Polynomial
open scoped Nat

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace RootProximity

private lemma valuation_multiset_sum_le {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (s : Multiset Ω) (g : ℝ≥0)
    (h : ∀ x ∈ s, w x ≤ g) : w s.sum ≤ g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (w.map_add _ _).trans (max_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)))

private lemma valuation_prod_sub_pow_card_le {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (t : Ω) (ρ R : ℝ≥0) (ht : w t ≤ R)
    (s : Multiset Ω) (h1 : ∀ x ∈ s, w (x - t) ≤ ρ) (h2 : ∀ x ∈ s, w x ≤ R) :
    w (s.prod - t ^ Multiset.card s) * R ≤ ρ * R ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun x hx => h1 x (Multiset.mem_cons_of_mem hx)) (fun x hx => h2 x (Multiset.mem_cons_of_mem hx))
    have ha1 := h1 a (Multiset.mem_cons_self _ _)
    have ha2 := h2 a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons]
    set n := Multiset.card s
    have heq : a * s.prod - t ^ (n + 1) = a * (s.prod - t ^ n) + (a - t) * t ^ n := by ring
    rw [heq]
    refine (mul_le_mul_of_nonneg_right (w.map_add _ _) (by positivity)).trans ?_
    rw [max_mul_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · rw [map_mul]
      calc w a * w (s.prod - t ^ n) * R = w a * (w (s.prod - t ^ n) * R) := by ring
        _ ≤ R * (ρ * R ^ n) := mul_le_mul' ha2 ih'
        _ = ρ * R ^ (n + 1) := by ring
    · rw [map_mul, map_pow]
      calc w (a - t) * w t ^ n * R ≤ ρ * R ^ n * R := by gcongr
        _ = ρ * R ^ (n + 1) := by ring

private lemma valuation_esymm_sub_choose_mul_pow_le {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (t : Ω) (ρ R : ℝ≥0) (hR : 0 < R)
    (ht : w t ≤ R) (s : Multiset Ω) (h1 : ∀ x ∈ s, w (x - t) ≤ ρ) (h2 : ∀ x ∈ s, w x ≤ R) (q : ℕ) :
    w (s.esymm q - (Nat.choose (Multiset.card s) q : Ω) * t ^ q) * R ≤ ρ * R ^ q := by
  have hs : s.esymm q - (Nat.choose (Multiset.card s) q : Ω) * t ^ q =
      ((Multiset.powersetCard q s).map (fun u => u.prod - t ^ q)).sum := by
    rw [Multiset.sum_map_sub, Multiset.esymm, Multiset.map_const', Multiset.sum_replicate,
      Multiset.card_powersetCard, nsmul_eq_mul]
  rw [hs, ← le_div_iff₀ hR]
  refine valuation_multiset_sum_le w _ _ fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hus, huc⟩ := Multiset.mem_powersetCard.1 hu
  have := valuation_prod_sub_pow_card_le w t ρ R ht u (fun x hx => h1 x (Multiset.mem_of_le hus hx))
    (fun x hx => h2 x (Multiset.mem_of_le hus hx))
  rw [huc] at this
  rwa [le_div_iff₀ hR]

private lemma choose_primePow_mul_modEq (p : ℕ) [Fact p.Prime] (m' v : ℕ) :
    Nat.choose (p ^ v * m') (p ^ v) ≡ m' [MOD p] := by
  induction v with
  | zero => simp only [pow_zero, one_mul, Nat.choose_one_right]; exact Nat.ModEq.refl _
  | succ v ih =>
    have hp := (Fact.out : p.Prime)
    have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (p * (p ^ v * m')) (p * p ^ v) p _
    rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos,
      Nat.mul_div_cancel_left _ hp.pos, Nat.choose_zero_right, one_mul] at h
    rw [pow_succ', mul_assoc]
    exact h.trans ih

private lemma valuation_natCast_le_one {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by simp))

private lemma valuation_natCast_eq_one_of_ne_zero (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]
    (w : Valuation Ω ℝ≥0) (n : ℕ) (hn : (n : Ω) ≠ 0) : w (n : Ω) = 1 := by
  have hp := (Fact.out : p.Prime)
  have hz : (n : ZMod p) ≠ 0 := by
    intro h
    apply hn
    have := congrArg (ZMod.castHom (dvd_refl p) Ω) h
    simpa using this
  have h1 := congrArg (ZMod.castHom (dvd_refl p) Ω) (ZMod.pow_card_sub_one_eq_one hz)
  simp only [map_pow, map_natCast, map_one] at h1
  have h2 : w (n : Ω) ^ (p - 1) = 1 := by rw [← map_pow, h1, map_one]
  refine le_antisymm (valuation_natCast_le_one w n) ?_
  by_contra hlt
  push_neg at hlt
  have : w (n : Ω) ^ (p - 1) < 1 := pow_lt_one₀ (by positivity) hlt (by have := hp.two_le; omega)
  rw [h2] at this
  exact lt_irrefl _ this

theorem infDist_le_valuation_sub {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (T : Ω) (E : Subfield Ω) (c : Ω) (hc : c ∈ E) :
    infDist w T E ≤ w (T - c) :=
  ciInf_le' (fun c : (E : Set Ω) => w (T - c)) ⟨c, hc⟩

theorem exists_pow_sub_lt_infDist_pow_of_roots_near (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)
    (E : Subfield Ω) (T : Ω) (ρ : ℝ≥0) (h0 : 0 < infDist w T E) (hρ : ρ < infDist w T E) (τ : Ω)
    (hτ : IsIntegral E τ) (hroots : ∀ τ' : Ω, aeval τ' (minpoly E τ) = 0 → w (τ' - T) ≤ ρ) :
    ∃ a ∈ E, w (T ^ p ^ ((minpoly E τ).natDegree.factorization p) - a) <
      infDist w T E ^ p ^ ((minpoly E τ).natDegree.factorization p) := by
  have hp := (Fact.out : p.Prime)
  set m := (minpoly E τ).natDegree with hm
  set v := m.factorization p with hv
  set q := p ^ v with hq
  set ρ₁ := infDist w T E with hρ₁
  have hm0 : m ≠ 0 := (minpoly.natDegree_pos hτ).ne'
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ hp.pos
  have hqm : q ≤ m := Nat.ordProj_le p hm0
  have hev : ∀ᶠ R in nhds ρ₁, ρ * R ^ (q - 1) < ρ₁ ^ q := by
    have hc : Continuous fun R : ℝ≥0 => ρ * R ^ (q - 1) := continuous_const.mul (continuous_pow _)
    have : ρ * ρ₁ ^ (q - 1) < ρ₁ ^ q := by
      calc ρ * ρ₁ ^ (q - 1) < ρ₁ * ρ₁ ^ (q - 1) := mul_lt_mul_of_pos_right hρ (pow_pos h0 _)
        _ = ρ₁ ^ q := by rw [← pow_succ']; congr 1; omega
    exact hc.continuousAt.eventually_lt continuousAt_const this
  obtain ⟨δ, hδ, hδs⟩ := exists_Ico_subset_of_mem_nhds hev ⟨ρ₁ + 1, by simp⟩
  obtain ⟨⟨c, hc⟩, hcδ⟩ := exists_lt_of_ciInf_lt (f := fun c : (E : Set Ω) => w (T - c)) hδ
  simp only at hcδ
  set R := w (T - c) with hR
  have hρ₁R : ρ₁ ≤ R := infDist_le_valuation_sub w T E c hc
  have hRpos : 0 < R := lt_of_lt_of_le h0 hρ₁R
  have hRq : ρ * R ^ (q - 1) < ρ₁ ^ q := hδs ⟨hρ₁R, hcδ⟩
  let c' : E := ⟨c, hc⟩
  set P : Polynomial E := (minpoly E τ).comp (X + C c') with hP
  set Q : Polynomial Ω := P.map (algebraMap E Ω) with hQ
  have hmon : (minpoly E τ).Monic := minpoly.monic hτ
  have hPmon : P.Monic := hmon.comp (monic_X_add_C c') (by rw [natDegree_X_add_C]; exact one_ne_zero)
  have hPdeg : P.natDegree = m := by rw [hP, natDegree_comp, natDegree_X_add_C, mul_one]
  have hQmon : Q.Monic := hPmon.map _
  have hQdeg : Q.natDegree = m := by rw [hQ, natDegree_map, hPdeg]
  have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hQeval : Q = ((minpoly E τ).map (algebraMap E Ω)).comp (X + C c) := by
    rw [hQ, hP, Polynomial.map_comp]; simp only [Polynomial.map_add, map_X, map_C]; rfl
  have hrootsQ : ∀ r ∈ Q.roots, w (r - (T - c)) ≤ ρ := by
    intro r hr
    have h := (mem_roots hQmon.ne_zero).1 hr
    rw [IsRoot, hQeval, eval_comp] at h
    simp only [eval_add, eval_X, eval_C, eval_map_algebraMap] at h
    have := hroots (r + c) h
    have e : r - (T - c) = r + c - T := by ring
    rw [e]; exact this
  have hcoeffE : ∀ k, Q.coeff k ∈ E := by
    intro k
    rw [hQ, coeff_map]
    exact (P.coeff k).2
  set e := Q.roots.esymm q with he
  have hcoeff : Q.coeff (m - q) = (-1) ^ q * e := by
    rw [coeff_eq_esymm_roots_of_card hcard (by omega), hQmon.leadingCoeff, hQdeg, Nat.sub_sub_self hqm, one_mul]
  have heE : e ∈ E := by
    have : e = (-1) ^ q * Q.coeff (m - q) := by
      rw [hcoeff, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [this]
    exact E.mul_mem (E.pow_mem (E.neg_mem E.one_mem) _) (hcoeffE _)
  set t := T - c with ht
  have hbound := valuation_esymm_sub_choose_mul_pow_le w t ρ R hRpos le_rfl Q.roots hrootsQ
    (fun r hr => by
      have h1 := hrootsQ r hr
      have e1 : r = (r - t) + t := by ring
      rw [e1]
      exact (w.map_add _ _).trans (max_le (h1.trans (hρ.le.trans hρ₁R)) le_rfl)) q
  rw [hcard, hQdeg] at hbound
  set Cm : Ω := (Nat.choose m q : Ω) with hCm
  have hC0 : Cm ≠ 0 := by
    rw [hCm]
    intro h
    rw [CharP.cast_eq_zero_iff Ω p] at h
    have hmod := choose_primePow_mul_modEq p (ordCompl[p] m) v
    rw [← hq, Nat.ordProj_mul_ordCompl_eq_self m p] at hmod
    have : p ∣ ordCompl[p] m := (Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans ((Nat.modEq_zero_iff_dvd).2 h)))
    exact Nat.not_dvd_ordCompl hp hm0 this
  have hCw : w Cm = 1 := valuation_natCast_eq_one_of_ne_zero p w _ hC0
  refine ⟨c ^ q + e / Cm, E.add_mem (E.pow_mem hc _) (E.div_mem heE (by rw [hCm]; exact natCast_mem E _)), ?_⟩
  have hid : T ^ q - (c ^ q + e / Cm) = -((e - Cm * t ^ q) / Cm) := by
    rw [ht, hq, sub_pow_char_pow]
    field_simp
    ring
  rw [hid, Valuation.map_neg, map_div₀, hCw, div_one]
  have : w (e - Cm * t ^ q) ≤ ρ * R ^ (q - 1) := by
    have e2 : ρ * R ^ q = ρ * R ^ (q - 1) * R := by rw [mul_assoc, ← pow_succ]; congr 2; omega
    rw [e2] at hbound
    exact le_of_mul_le_mul_right hbound hRpos
  exact lt_of_le_of_lt this hRq

end RootProximity

variable (p : ℕ) [Fact p.Prime]

theorem existsFrobeniusApproxOfStableDisc : ExistsFrobeniusApproxOfStableDisc.{u} p := by
  intro Ω _ _ _ w E T ρ h0 hρ hstab τ hτ hτρ
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, ha, hlt⟩ := RootProximity.exists_pow_sub_lt_infDist_pow_of_roots_near p Ω w E T ρ h0 hρ τ hτ (hstab τ hτ hτρ)
  have hm0 : (minpoly E τ).natDegree ≠ 0 := (minpoly.natDegree_pos hτ).ne'
  refine ⟨(minpoly E τ).natDegree.factorization p, ?_, Nat.ordProj_le p hm0, a, ha, hlt⟩
  by_contra h0'
  push_neg at h0'
  have hv : (minpoly E τ).natDegree.factorization p = 0 := by omega
  rw [hv, pow_zero, pow_one, pow_one] at hlt
  exact absurd (RootProximity.infDist_le_valuation_sub w T E a ha) (not_le.mpr hlt)

theorem distToPthPowersOfMinimalFrobenius : DistToPthPowersOfMinimalFrobenius.{u} p := by
  intro Ω _ _ w E T a j hj ha hTa hmin b hb
  by_contra hlt
  push_neg at hlt
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 : w (T ^ p ^ (i + 1) - b ^ p) < infDist w T E ^ p ^ (i + 1) := by
    have e : T ^ p ^ (i + 1) - b ^ p = (T ^ p ^ (i + 1) - a) + (a - b ^ p) := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt hTa hlt)
  have h2 : T ^ p ^ (i + 1) - b ^ p = (T ^ p ^ i - b) ^ p := by
    rw [sub_pow_char, ← pow_mul, ← pow_succ]
  have h3 : infDist w T E ^ p ^ (i + 1) = (infDist w T E ^ p ^ i) ^ p := by rw [pow_succ, pow_mul]
  rw [h2, map_pow, h3] at h1
  have h4 : w (T ^ p ^ i - b) < infDist w T E ^ p ^ i := lt_of_pow_lt_pow_left₀ p (by positivity) h1
  exact absurd (hmin i (by omega) b hb) (not_le.mpr h4)

theorem noRootInOpenDiscOfMinimalFrobenius_of_frobeniusApprox (hA1 : ExistsFrobeniusApproxOfStableDisc.{u} p) : NoRootInOpenDiscOfMinimalFrobenius.{u} p := by
  intro Ω _ _ _ w _ E T ρs j h0 hs hstab hex hmin P hP hdeg hcoef τ hτ
  have hp := (Fact.out : p.Prime)
  by_contra hlt
  push_neg at hlt
  have hlift : P ∈ Polynomial.lifts (algebraMap E Ω) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun n => ⟨⟨P.coeff n, hcoef n⟩, rfl⟩
  obtain ⟨P', hP'⟩ := (Polynomial.mem_lifts P).1 hlift
  have hP'0 : P' ≠ 0 := by rintro rfl; exact hP (by rw [← hP', Polynomial.map_zero])
  have hdeg' : P'.natDegree = P.natDegree := by rw [← hP', natDegree_map]
  have haev : aeval τ P' = 0 := by rw [← eval_map_algebraMap, hP']; exact hτ
  have hint : IsIntegral E τ := (IsAlgebraic.isIntegral ⟨P', hP'0, haev⟩)
  have hmdeg : (minpoly E τ).natDegree ≤ P.natDegree :=
    hdeg' ▸ natDegree_le_of_dvd (minpoly.dvd E τ haev) hP'0
  set ρ := max ρs (w (τ - T)) with hρdef
  have hτT : w (τ - T) < infDist w T E := by rw [Valuation.map_sub_swap]; exact hlt
  have hρ : ρ < infDist w T E := max_lt hs hτT
  obtain ⟨-, hst⟩ := hstab ρ (le_max_left _ _) hρ
  obtain ⟨j', hj'1, hj'deg, a', ha', hlt'⟩ := hA1 Ω w E T ρ h0 hρ hst τ hint (le_max_right _ _)
  have hjj : j' < j := by
    by_contra hge
    push_neg at hge
    have := Nat.pow_le_pow_right hp.pos hge
    omega
  exact absurd (hmin j' hjj a' ha') (not_le.mpr hlt')

theorem noRootInOpenDiscOfMinimalFrobenius : NoRootInOpenDiscOfMinimalFrobenius.{u} p := noRootInOpenDiscOfMinimalFrobenius_of_frobeniusApprox p (existsFrobeniusApproxOfStableDisc p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
