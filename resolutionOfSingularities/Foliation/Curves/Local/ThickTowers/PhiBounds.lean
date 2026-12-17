import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions

namespace Foliation.Curves.Local.ThickTowers

open Derivations

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nu_eq_neg_log_norm {a : Ω} (ha : a ≠ 0) : addVal a = ((-Real.log ‖a‖ : ℝ) : EReal) := by
  simp [addVal, ha]

theorem nu_zero_eq_top : addVal (0 : Ω) = ⊤ := by simp [addVal]

theorem coe_le_nu_iff_norm_le {a : Ω} {c : ℝ} : (c : EReal) ≤ addVal a ↔ ‖a‖ ≤ Real.exp (-c) := by
  by_cases ha : a = 0
  · subst ha; simp [nu_zero_eq_top, (Real.exp_pos _).le]
  · rw [nu_eq_neg_log_norm ha, EReal.coe_le_coe_iff]
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [← Real.log_le_iff_le_exp hpos]; constructor <;> intro h <;> linarith

theorem coe_lt_nu_iff_norm_lt {a : Ω} {c : ℝ} : (c : EReal) < addVal a ↔ ‖a‖ < Real.exp (-c) := by
  by_cases ha : a = 0
  · subst ha; simp [nu_zero_eq_top, Real.exp_pos]
  · rw [nu_eq_neg_log_norm ha, EReal.coe_lt_coe_iff]
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [← Real.log_lt_iff_lt_exp hpos]; constructor <;> intro h <;> linarith

theorem nu_eq_coe_iff_norm_eq {a : Ω} {c : ℝ} : addVal a = (c : EReal) ↔ ‖a‖ = Real.exp (-c) := by
  by_cases ha : a = 0
  · subst ha; simp only [nu_zero_eq_top, norm_zero]; exact ⟨fun h => absurd h (EReal.coe_ne_top _).symm, fun h => absurd h.symm (Real.exp_pos _).ne'⟩
  · rw [nu_eq_neg_log_norm ha, EReal.coe_eq_coe_iff]
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    constructor
    · intro h; rw [← h, neg_neg, Real.exp_log hpos]
    · intro h; rw [h, Real.log_exp, neg_neg]

theorem coe_le_nu_sub_nu_iff_norm_le {x y : Ω} (hy : y ≠ 0) {c : ℝ} :
    (c : EReal) ≤ addVal x - addVal y ↔ ‖x‖ ≤ Real.exp (-c) * ‖y‖ := by
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [nu_eq_neg_log_norm hy]
  by_cases hx : x = 0
  · subst hx; simp [nu_zero_eq_top, mul_nonneg (Real.exp_pos _).le hyp.le]
  · rw [nu_eq_neg_log_norm hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [← Real.log_le_log_iff hxp (mul_pos (Real.exp_pos _) hyp), Real.log_mul (Real.exp_pos _).ne'
      hyp.ne', Real.log_exp]
    constructor <;> intro h <;> linarith

theorem EReal.eq_coe_iff_le_and_forall_lt {x : EReal} {c : ℝ} :
    x = (c : EReal) ↔ (c : EReal) ≤ x ∧ ∀ c' : ℝ, c < c' → ¬ (c' : EReal) ≤ x := by
  constructor
  · rintro rfl; refine ⟨le_rfl, fun c' hc h => ?_⟩
    exact absurd (EReal.coe_le_coe_iff.mp h) (not_le.mpr hc)
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ h1
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    exact h2 r (EReal.coe_lt_coe_iff.mp hr1) hr2.le

def DerivationOrderGeOn (θ : Ω → Ω) (S : Set Ω) (c : ℝ) : Prop := ∀ h ∈ S, ‖θ h‖ ≤ Real.exp (-c) * ‖h‖

def DerivationOrderEqOn (θ : Ω → Ω) (S : Set Ω) (c : ℝ) : Prop := DerivationOrderGeOn θ S c ∧ ∀ c' : ℝ, c < c' → ¬ DerivationOrderGeOn θ S c'

theorem coe_le_phi_iff_derivationOrderGeOn {θ : Derivation k Ω Ω} {c : ℝ} : (c : EReal) ≤ derivationOrder θ ↔ DerivationOrderGeOn θ Set.univ c := by
  unfold derivationOrder DerivationOrderGeOn
  simp only [le_iInf_iff, Set.mem_univ, true_implies]
  refine forall_congr' fun h => ?_
  by_cases hh : h = 0
  · subst hh; simp
  · simp only [hh, ne_eq, not_false_eq_true, forall_const]; exact coe_le_nu_sub_nu_iff_norm_le hh

theorem coe_le_derivationOrderOn_iff_derivationOrderGeOn {L : IntermediateField k Ω} {θ : Ω → Ω} {c : ℝ} (h0 : θ 0 = 0) :
    (c : EReal) ≤ derivationOrderOn L (fun h => θ h) ↔ DerivationOrderGeOn θ (L : Set Ω) c := by
  unfold derivationOrderOn DerivationOrderGeOn
  simp only [le_iInf_iff]
  constructor
  · intro H h hL
    by_cases hh : h = 0
    · subst hh; simp [h0]
    · refine (coe_le_nu_sub_nu_iff_norm_le hh).mp (H ⟨h, hL⟩ ?_)
      intro e; apply hh; have := congrArg Subtype.val e; simpa using this
  · intro H h hne
    have : (h : Ω) ≠ 0 := fun e => hne (Subtype.ext (by simp [e]))
    exact (coe_le_nu_sub_nu_iff_norm_le this).mpr (H h h.2)

theorem phi_eq_coe_iff_derivationOrderEqOn {θ : Derivation k Ω Ω} {c : ℝ} : derivationOrder θ = (c : EReal) ↔ DerivationOrderEqOn θ Set.univ c := by
  rw [EReal.eq_coe_iff_le_and_forall_lt, coe_le_phi_iff_derivationOrderGeOn, DerivationOrderEqOn]
  simp only [coe_le_phi_iff_derivationOrderGeOn]

theorem derivationOrderOn_eq_coe_iff_derivationOrderEqOn {L : IntermediateField k Ω} {θ : Ω → Ω} {c : ℝ} (h0 : θ 0 = 0) :
    derivationOrderOn L (fun h => θ h) = (c : EReal) ↔ DerivationOrderEqOn θ (L : Set Ω) c := by
  rw [EReal.eq_coe_iff_le_and_forall_lt, coe_le_derivationOrderOn_iff_derivationOrderGeOn h0, DerivationOrderEqOn]
  simp only [coe_le_derivationOrderOn_iff_derivationOrderGeOn h0]

theorem mem_boundedDerivations_of_derivationOrderGeOn {θ : Derivation k Ω Ω} {c : ℝ} (h : DerivationOrderGeOn θ Set.univ c) : θ ∈ Derivations.boundedDerivations k Ω := by
  apply Submodule.subset_span
  show ⊥ < derivationOrder θ
  exact lt_of_lt_of_le (EReal.bot_lt_coe c) (coe_le_phi_iff_derivationOrderGeOn.mpr h)

theorem mem_boundedDerivationsKilling_of_derivationOrderGeOn_of_forall_eq_zero {θ : Derivation k Ω Ω} {L : IntermediateField k Ω} {c : ℝ}
    (h : DerivationOrderGeOn θ Set.univ c) (hk : ∀ a ∈ L, θ a = 0) : θ ∈ boundedDerivationsKilling L :=
  ⟨mem_boundedDerivations_of_derivationOrderGeOn h, hk⟩

section Calculus

theorem DerivationOrderGeOn.mono {θ : Ω → Ω} {S : Set Ω} {c c' : ℝ} (h : DerivationOrderGeOn θ S c) (hc : c' ≤ c) :
    DerivationOrderGeOn θ S c' := fun x hx =>
  le_trans (h x hx) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))

theorem DerivationOrderGeOn.subset {θ : Ω → Ω} {S S' : Set Ω} {c : ℝ} (h : DerivationOrderGeOn θ S c) (hS : S' ⊆ S) :
    DerivationOrderGeOn θ S' c := fun x hx => h x (hS hx)

theorem DerivationOrderGeOn.congr {θ θ' : Ω → Ω} {S : Set Ω} {c : ℝ} (h : DerivationOrderGeOn θ S c)
    (he : ∀ x ∈ S, θ x = θ' x) : DerivationOrderGeOn θ' S c := fun x hx => by rw [← he x hx]; exact h x hx

theorem DerivationOrderGeOn.zero (S : Set Ω) (c : ℝ) : DerivationOrderGeOn (fun _ => (0 : Ω)) S c := fun x _ => by
  simp only [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem DerivationOrderGeOn.add {θ θ' : Ω → Ω} {S : Set Ω} {c c' : ℝ} (h1 : DerivationOrderGeOn θ S c) (h2 : DerivationOrderGeOn θ' S c') :
    DerivationOrderGeOn (θ + θ') S (min c c') := fun x hx => by
  have e1 := (h1 x hx).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (min_le_left c c'))) (norm_nonneg x))
  have e2 := (h2 x hx).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (min_le_right c c'))) (norm_nonneg x))
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 e2)

theorem DerivationOrderGeOn.add_of_same_bound {θ θ' : Ω → Ω} {S : Set Ω} {c : ℝ} (h1 : DerivationOrderGeOn θ S c) (h2 : DerivationOrderGeOn θ' S c) :
    DerivationOrderGeOn (θ + θ') S c := by simpa using h1.add h2

theorem DerivationOrderGeOn.neg {θ : Ω → Ω} {S : Set Ω} {c : ℝ} (h : DerivationOrderGeOn θ S c) : DerivationOrderGeOn (-θ) S c :=
  fun x hx => by simpa only [Pi.neg_apply, norm_neg] using h x hx

theorem DerivationOrderGeOn.sub {θ θ' : Ω → Ω} {S : Set Ω} {c c' : ℝ} (h1 : DerivationOrderGeOn θ S c) (h2 : DerivationOrderGeOn θ' S c') :
    DerivationOrderGeOn (θ - θ') S (min c c') := by
  rw [sub_eq_add_neg]; exact h1.add h2.neg

theorem DerivationOrderGeOn.sub_of_same_bound {θ θ' : Ω → Ω} {S : Set Ω} {c : ℝ} (h1 : DerivationOrderGeOn θ S c) (h2 : DerivationOrderGeOn θ' S c) :
    DerivationOrderGeOn (θ - θ') S c := by simpa using h1.sub h2

theorem DerivationOrderGeOn.mul_left {θ : Ω → Ω} {S : Set Ω} {c r : ℝ} (a : Ω) (ha : ‖a‖ ≤ Real.exp (-r))
    (h : DerivationOrderGeOn θ S c) : DerivationOrderGeOn (fun x => a * θ x) S (r + c) := fun x hx => by
  rw [norm_mul, show -(r + c) = -r + -c by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul ha (h x hx) (norm_nonneg _) (Real.exp_pos _).le

theorem DerivationOrderGeOn.inv_mul_left {θ : Ω → Ω} {S : Set Ω} {c r : ℝ} {g : Ω} (hg : ‖g‖ = Real.exp (-r))
    (h : DerivationOrderGeOn θ S c) : DerivationOrderGeOn (fun x => g⁻¹ * θ x) S (c - r) := by
  have := h.mul_left g⁻¹ (r := -r) (by rw [norm_inv, hg, ← Real.exp_neg])
  simpa [sub_eq_neg_add] using this

theorem DerivationOrderGeOn.sum {ι : Type*} (s : Finset ι) {θ : ι → Ω → Ω} {S : Set Ω} {c : ℝ}
    (h : ∀ p ∈ s, DerivationOrderGeOn (θ p) S c) : DerivationOrderGeOn (∑ p ∈ s, θ p) S c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero S c).congr fun x _ => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add_of_same_bound (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

theorem DerivationOrderGeOn.sum_mul_left {ι : Type*} (s : Finset ι) {θ : ι → Ω → Ω} {co : ι → Ω} {S : Set Ω} {a b : ℝ}
    (hc : ∀ p ∈ s, ‖co p‖ ≤ Real.exp (-a)) (hθ : ∀ p ∈ s, DerivationOrderGeOn (θ p) S b) :
    DerivationOrderGeOn (∑ p ∈ s, fun x => co p * θ p x) S (a + b) :=
  sum s fun p hp => (hθ p hp).mul_left (co p) (hc p hp)

theorem DerivationOrderGeOn.commutator {θ θ' : Ω → Ω} {c c' : ℝ} (h1 : DerivationOrderGeOn θ Set.univ c) (h2 : DerivationOrderGeOn θ' Set.univ c') :
    DerivationOrderGeOn (fun x => θ (θ' x) - θ' (θ x)) Set.univ (c + c') := fun x _ => by
  have hE : Real.exp (-(c + c')) * ‖x‖ = Real.exp (-c) * (Real.exp (-c') * ‖x‖) := by
    rw [show -(c + c') = -c + -c' by ring, Real.exp_add, mul_assoc]
  have hE' : Real.exp (-(c + c')) * ‖x‖ = Real.exp (-c') * (Real.exp (-c) * ‖x‖) := by
    rw [show -(c + c') = -c' + -c by ring, Real.exp_add, mul_assoc]
  have e1 : ‖θ (θ' x)‖ ≤ Real.exp (-(c + c')) * ‖x‖ := by
    rw [hE]; exact (h1 _ trivial).trans (mul_le_mul_of_nonneg_left (h2 x trivial) (Real.exp_pos _).le)
  have e2 : ‖θ' (θ x)‖ ≤ Real.exp (-(c + c')) * ‖x‖ := by
    rw [hE']; exact (h2 _ trivial).trans (mul_le_mul_of_nonneg_left (h1 x trivial) (Real.exp_pos _).le)
  show ‖θ (θ' x) - θ' (θ x)‖ ≤ _
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 (by rw [norm_neg]; exact e2))

theorem DerivationOrderGeOn.bracket {θ θ' : Derivation k Ω Ω} {c c' : ℝ} (h1 : DerivationOrderGeOn θ Set.univ c)
    (h2 : DerivationOrderGeOn θ' Set.univ c') : DerivationOrderGeOn (⁅θ, θ'⁆ : Derivation k Ω Ω) Set.univ (c + c') :=
  (commutator h1 h2).congr fun x _ => by simp [Derivation.commutator_apply]

end Calculus

section Exact

theorem DerivationOrderEqOn.unique {θ : Ω → Ω} {S : Set Ω} {c c' : ℝ} (h : DerivationOrderEqOn θ S c) (h' : DerivationOrderEqOn θ S c') :
    c = c' := by
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd h'.1 (h.2 c' hlt)
  · exact heq
  · exact absurd h.1 (h'.2 c hgt)

theorem DerivationOrderEqOn.exists_mem_ne_zero {θ : Ω → Ω} {S : Set Ω} {c : ℝ} (h : DerivationOrderEqOn θ S c) : ∃ x ∈ S, θ x ≠ 0 := by
  by_contra hne
  push Not at hne
  exact h.2 (c + 1) (by linarith) fun x hx => by
    rw [hne x hx, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem DerivationOrderEqOn.congr {θ θ' : Ω → Ω} {S : Set Ω} {c : ℝ} (h : DerivationOrderEqOn θ S c)
    (he : ∀ x ∈ S, θ x = θ' x) : DerivationOrderEqOn θ' S c :=
  ⟨h.1.congr he, fun c' hc h' => h.2 c' hc (h'.congr fun x hx => (he x hx).symm)⟩

theorem DerivationOrderEqOn.derivationOrderGeOn {θ : Ω → Ω} {S : Set Ω} {c : ℝ} (h : DerivationOrderEqOn θ S c) : DerivationOrderGeOn θ S c := h.1

theorem DerivationOrderEqOn.add_of_lt {θ ε : Ω → Ω} {S : Set Ω} {c d : ℝ} (h : DerivationOrderEqOn θ S c)
    (hε : DerivationOrderGeOn ε S d) (hd : c < d) : DerivationOrderEqOn (θ + ε) S c := by
  refine ⟨by simpa [min_eq_left hd.le] using h.1.add hε, fun c' hc' h' => ?_⟩
  have : DerivationOrderGeOn (θ + ε - ε) S (min c' d) := h'.sub hε
  exact h.2 (min c' d) (lt_min hc' hd) (by simpa using this)

theorem DerivationOrderEqOn.sub_of_lt {θ ε : Ω → Ω} {S : Set Ω} {c d : ℝ} (h : DerivationOrderEqOn θ S c)
    (hε : DerivationOrderGeOn ε S d) (hd : c < d) : DerivationOrderEqOn (θ - ε) S c := by
  rw [sub_eq_add_neg]; exact h.add_of_lt hε.neg hd

theorem DerivationOrderEqOn.mul_left {θ : Ω → Ω} {S : Set Ω} {c r : ℝ} {a : Ω} (ha : ‖a‖ = Real.exp (-r))
    (h : DerivationOrderEqOn θ S c) : DerivationOrderEqOn (fun x => a * θ x) S (r + c) := by
  have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha; exact (Real.exp_pos _).ne' ha.symm
  refine ⟨h.1.mul_left a ha.le, fun c' hc' h' => ?_⟩
  have h2 := h'.inv_mul_left ha
  refine h.2 (c' - r) (by linarith) (h2.congr fun x _ => ?_)
  simp [← mul_assoc, inv_mul_cancel₀ ha0]

theorem DerivationOrderEqOn.norm_eq_of_eq_mul {θ θ0 : Ω → Ω} {S : Set Ω} {c c0 : ℝ} {a : Ω} (h : DerivationOrderEqOn θ S c)
    (h0 : DerivationOrderEqOn θ0 S c0) (he : ∀ x ∈ S, θ x = a * θ0 x) :
    a ≠ 0 ∧ ‖a‖ = Real.exp (-(c - c0)) := by
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx, hne⟩ := h.exists_mem_ne_zero
    exact hne (by simpa using he x hx)
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set r := -Real.log ‖a‖ with hr
  have hra : ‖a‖ = Real.exp (-r) := by rw [hr, neg_neg, Real.exp_log hpos]
  have := (h0.mul_left hra).unique (h.congr he)
  refine ⟨ha, ?_⟩
  rw [hra]; congr 1; linarith

end Exact

theorem exists_mem_norm_sub_lt_of_le_br {L : IntermediateField k Ω} {w : Ω} {b b' : ℝ}
    (hbr : (b : EReal) ≤ breadth L w) (hb : b' < b) : ∃ a ∈ L, ‖w - a‖ < Real.exp (-b') := by
  have : (b' : EReal) < breadth L w := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hb) hbr
  unfold breadth at this
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp this
  exact ⟨a, a.2, coe_lt_nu_iff_norm_lt.mp ha⟩

theorem DerivationOrderGeOn.norm_apply_le_of_le_br {θ : Derivation k Ω Ω} {L : IntermediateField k Ω} {w : Ω} {c b : ℝ}
    (hθ : DerivationOrderGeOn θ Set.univ c) (hkill : ∀ a ∈ L, θ a = 0) (hbr : (b : EReal) ≤ breadth L w) :
    ‖θ w‖ ≤ Real.exp (-(c + b)) := by
  refine le_of_forall_gt fun y hy => ?_
  have hy0 : 0 < y := lt_of_le_of_lt (Real.exp_pos _).le hy
  have hb' : -c - Real.log y < b := by
    have := Real.log_lt_log (Real.exp_pos _) hy
    rw [Real.log_exp] at this; linarith
  obtain ⟨a, ha, hlt⟩ := exists_mem_norm_sub_lt_of_le_br hbr hb'
  have h1 := hθ (w - a) trivial
  rw [map_sub θ w a, hkill a ha, sub_zero] at h1
  calc ‖θ w‖ ≤ Real.exp (-c) * ‖w - a‖ := h1
    _ < Real.exp (-c) * Real.exp (-(-c - Real.log y)) := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
    _ = y := by rw [← Real.exp_add, show -c + -(-c - Real.log y) = Real.log y by ring, Real.exp_log hy0]

end Foliation.Curves.Local.ThickTowers
