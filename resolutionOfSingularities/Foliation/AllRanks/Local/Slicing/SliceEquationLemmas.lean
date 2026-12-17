import Foliation.AllRanks.Local.Slicing.FirstGrading
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Units

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {S T : Subalgebra k E}

theorem isUnitIn_one : IsUnitIn S 1 := ⟨S.one_mem, one_ne_zero, by simp⟩

theorem isUnitIn_mul {a b : E} (ha : IsUnitIn S a) (hb : IsUnitIn S b) : IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {a : E} (ha : IsUnitIn S a) : IsUnitIn S a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_pow {a : E} (ha : IsUnitIn S a) (n : ℕ) : IsUnitIn S (a ^ n) := by
  induction n with
  | zero => simpa using (isUnitIn_one (S := S))
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_zpow {a : E} (ha : IsUnitIn S a) (z : ℤ) : IsUnitIn S (a ^ z) := by
  cases z with
  | ofNat n => simpa using isUnitIn_pow ha n
  | negSucc n => rw [zpow_negSucc]; exact isUnitIn_inv (isUnitIn_pow ha _)

theorem isUnitIn_prod {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, IsUnitIn S (f i)) :
    IsUnitIn S (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitIn S) (fun _ _ => isUnitIn_mul) isUnitIn_one h

theorem isUnitIn_mono (h : S ≤ T) {a : E} (ha : IsUnitIn S a) : IsUnitIn T a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_iff_isUnit {a : E} (h : a ∈ S) : IsUnitIn S a ↔ IsUnit (⟨a, h⟩ : S) := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact ⟨⟨⟨a, h⟩, ⟨a⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
  · rintro ⟨v, hv⟩
    have h1 : (⟨a, h⟩ : S) * ((v⁻¹ : Sˣ) : S) = 1 := by rw [← hv]; exact v.mul_inv
    have h2 : a * (((v⁻¹ : Sˣ) : S) : E) = 1 := congrArg Subtype.val h1
    have h0 : a ≠ 0 := left_ne_zero_of_mul_eq_one h2
    refine ⟨h, h0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h2]; exact ((v⁻¹ : Sˣ) : S).2

theorem isUnitIn_of_pow {a : E} (ha : a ∈ S) {n : ℕ} (hn : 0 < n) (h : IsUnitIn S (a ^ n)) : IsUnitIn S a := by
  have h0 : a ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_pow hn.ne'])
  refine ⟨ha, h0, ?_⟩
  have : a⁻¹ = a ^ (n - 1) * (a ^ n)⁻¹ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
  rw [this]; exact S.mul_mem (S.pow_mem ha _) h.2.2

theorem isUnitIn_one_add [IsLocalRing S] {z : E} (hz : z ∈ S) (hnu : ¬ IsUnit (⟨z, hz⟩ : S)) :
    IsUnitIn S (1 + z) := by
  have hmem : (1 + z : E) ∈ S := S.add_mem S.one_mem hz
  refine (isUnitIn_iff_isUnit hmem).2 ?_
  have : (⟨1 + z, hmem⟩ : S) = 1 + ⟨z, hz⟩ := Subtype.ext (by simp)
  rw [this]
  by_contra hnu'
  have h1 : (1 + ⟨z, hz⟩ : S) ∈ maximalIdeal S := hnu'
  have h2 : (⟨z, hz⟩ : S) ∈ maximalIdeal S := hnu
  have := sub_mem h1 h2
  rw [add_sub_cancel_right] at this
  exact (maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).2 this)

end Units

section ChartFacts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

theorem xp_ne_zero (hA : C.MonomialCondition) (i : Fin C.r) : ((C.monomialParam i : C.R) : E) ≠ 0 := by
  intro h
  apply hA.2.2.2.1 i
  have : C.monomialParam i = 0 := Subtype.ext h
  rw [this, map_zero]

theorem sg_ne_zero (hA : C.MonomialCondition) (hn : ∀ i, D.n i ≠ 0) (i : Fin D.numBoundary) : ((C.boundaryParam i : C.R) : E) ≠ 0 := by
  intro h; apply hn i; rw [hA.2.2.2.2.2.2.2.2.2 i, h, zero_mul]

theorem chartBoundary_ne_zero' (hA : C.MonomialCondition) (hn : ∀ i, D.n i ≠ 0) (b : Fin C.r ⊕ Fin D.numBoundary) : chartBoundary C b ≠ 0 := by
  cases b with
  | inl i => exact xp_ne_zero C hA i
  | inr i => exact sg_ne_zero C hA hn i

theorem isUnitIn_ep (hA : C.MonomialCondition) {ep : Fin C.r ⊕ Fin D.numBoundary → E} {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)}
    {N1 : ℕ} (h1 : SecondGradingData C ep M1 N1) (hR : ∀ b, ep b ∈ C.R) (b : Fin C.r ⊕ Fin D.numBoundary) : IsUnitIn C.R (ep b) :=
  isUnitIn_of_pow (hR b) hA.2.1 (isUnitIn_mono inf_le_left (h1.2.2.2.1 b))

theorem zs_ne_zero (hA : C.MonomialCondition) (hn : ∀ i, D.n i ≠ 0) {ep : Fin C.r ⊕ Fin D.numBoundary → E}
    (hep : ∀ b, ep b ≠ 0) (b : Fin C.r ⊕ Fin D.numBoundary) : scaledBoundary C ep b ≠ 0 :=
  mul_ne_zero (hep b) (chartBoundary_ne_zero' C hA hn b)

theorem laurentMonomial_eq_inv_prod_mul_laurentMonomial (ep : Fin C.r ⊕ Fin D.numBoundary → E) (hep : ∀ b, ep b ≠ 0) (b : Fin C.r → ℤ) :
    C.laurentMonomial b = (∏ j, ep (.inl j) ^ b j)⁻¹ * laurentMonomial (scaledBoundary C ep) (Sum.elim b 0) := by
  have hne : (∏ j, ep (.inl j) ^ b j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hep _)
  rw [eq_inv_mul_iff_mul_eq₀ hne]
  simp only [laurentMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zpow_zero,
    Finset.prod_const_one, mul_one, scaledBoundary, chartBoundary, RationalChart.laurentMonomial, mul_zpow, Finset.prod_mul_distrib]
  rfl

theorem norm_eps_of_isUnit (hc : C.IsChart) (w : C.R) (hw : IsUnit w) : ‖C.toAmbient w‖ = 1 :=
  le_antisymm (hc.norm_toAmbient_le_one w) (not_lt.1 fun h => ((hc.not_isUnit_iff_norm_toAmbient_lt_one w).2 h) hw)

theorem isUnitIn_of_eq_mul_laurentMonomial_of_monomialValue_nonpos (hc : C.IsChart) (hA : C.MonomialCondition) {z : E} (hz : z ∈ C.R) {w : E} (hw : IsUnitIn C.R w)
    {d : Fin C.r → ℤ} (hzd : z = w * C.laurentMonomial d) (hd : monomialValue C d ≤ 0) : IsUnitIn C.R z := by
  classical
  set p : Fin C.r → ℕ := fun j => (d j).toNat
  set q : Fin C.r → ℕ := fun j => (-d j).toNat
  have hx := xp_ne_zero C hA
  have hpq : ∀ j, d j + (q j : ℤ) = (p j : ℤ) := fun j => by
    simp only [p, q]; omega
  have hxd : C.laurentMonomial d * C.monomial q = C.monomial p := by
    simp only [RationalChart.laurentMonomial, RationalChart.monomial, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_add₀ (hx j), hpq j, zpow_natCast]
  have hmemq : C.monomial q ∈ C.R := by
    simp only [RationalChart.monomial]
    exact Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (C.monomialParam j).2 _
  have hmemp : C.monomial p ∈ C.R := by
    simp only [RationalChart.monomial]
    exact Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (C.monomialParam j).2 _
  have hR : (⟨z, hz⟩ : C.R) * ⟨C.monomial q, hmemq⟩ = ⟨w, hw.1⟩ * ⟨C.monomial p, hmemp⟩ := by
    apply Subtype.ext
    show z * C.monomial q = w * C.monomial p
    rw [hzd, mul_assoc, hxd]
  have hq' : (⟨C.monomial q, hmemq⟩ : C.R) = ∏ j, C.monomialParam j ^ q j := Subtype.ext (by simp [RationalChart.monomial])
  have hp' : (⟨C.monomial p, hmemp⟩ : C.R) = ∏ j, C.monomialParam j ^ p j := Subtype.ext (by simp [RationalChart.monomial])
  rw [hq', hp'] at hR
  have hn := congrArg (fun t => ‖C.toAmbient t‖) hR
  simp only [map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow] at hn
  rw [norm_eps_of_isUnit C hc _ ((isUnitIn_iff_isUnit hw.1).1 hw), one_mul] at hn
  have ha : ∀ j, 0 < ‖C.toAmbient (C.monomialParam j)‖ := fun j => norm_pos_iff.2 (hA.2.2.2.1 j)
  have hPq : 0 < ∏ j, ‖C.toAmbient (C.monomialParam j)‖ ^ q j := Finset.prod_pos fun j _ => pow_pos (ha j) _
  have hPp : 0 < ∏ j, ‖C.toAmbient (C.monomialParam j)‖ ^ p j := Finset.prod_pos fun j _ => pow_pos (ha j) _
  have hz0 : 0 < ‖C.toAmbient ⟨z, hz⟩‖ := by
    rcases (norm_nonneg (C.toAmbient ⟨z, hz⟩)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hn; exact absurd hn.symm hPp.ne'
  have hlog := congrArg Real.log hn
  rw [Real.log_mul hz0.ne' hPq.ne', Real.log_prod (fun j _ => (pow_pos (ha j) _).ne'),
    Real.log_prod (fun j _ => (pow_pos (ha j) _).ne')] at hlog
  simp only [Real.log_pow] at hlog
  have hlat : ∀ j, Real.log ‖C.toAmbient (C.monomialParam j)‖ = - C.valuationXPrime j := fun j => by
    simp [RationalChart.valuationXPrime, Curves.Local.Derivations.addValReal]
  simp only [hlat] at hlog
  have hsum : monomialValue C d = ∑ j, ((p j : ℝ) - (q j : ℝ)) * C.valuationXPrime j := by
    simp only [monomialValue]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have := hpq j
    have : (d j : ℝ) = (p j : ℝ) - (q j : ℝ) := by
      have h' : ((d j + (q j : ℤ) : ℤ) : ℝ) = ((p j : ℤ) : ℝ) := by rw [this]
      push_cast at h'; linarith
    exact this
  have hge : 0 ≤ Real.log ‖C.toAmbient ⟨z, hz⟩‖ := by
    have : Real.log ‖C.toAmbient ⟨z, hz⟩‖ = - monomialValue C d := by
      rw [hsum]
      have e1 : Real.log ‖C.toAmbient ⟨z, hz⟩‖ = ∑ j, (p j : ℝ) * -C.valuationXPrime j - ∑ j, (q j : ℝ) * -C.valuationXPrime j := by linarith
      rw [e1, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  have h1 : 1 ≤ ‖C.toAmbient ⟨z, hz⟩‖ := by
    by_contra h
    exact absurd (Real.log_neg hz0 (not_le.1 h)) (not_lt.2 hge)
  refine (isUnitIn_iff_isUnit hz).2 ?_
  by_contra hnu
  exact absurd ((hc.not_isUnit_iff_norm_toAmbient_lt_one _).1 hnu) (not_lt.2 h1)

theorem u_not_mem_span_bdy_sup_maximalIdeal_sq (hH : IsHenselizationAtOrigin C.κ C.R C.vars) [IsLocalRing C.R] (p : Fin C.c) :
    C.u p ∉ Ideal.span (Set.range C.boundary) ⊔ maximalIdeal C.R ^ 2 := by
  classical
  obtain ⟨-, hHL, hy, hspan, hUP⟩ := hH
  letI : HenselianLocalRing (PowerSeries C.κ) := Curves.Local.Derivations.mvPowerSeries_henselian Unit C.κ
  let b : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → PowerSeries C.κ :=
    fun v => if v = .inr (.inr p) then PowerSeries.X else 0
  have hX : PowerSeries.X ∈ maximalIdeal (PowerSeries C.κ) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, hv⟩
    have := congrArg (PowerSeries.coeff 0) v.mul_inv
    rw [hv, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_one] at this
    exact zero_ne_one this
  have hb : ∀ v, b v ∈ maximalIdeal (PowerSeries C.κ) := fun v => by
    simp only [b]; split_ifs
    · exact hX
    · exact Ideal.zero_mem _
  obtain ⟨ψ, ⟨-, hψv⟩, -⟩ := hUP (PowerSeries C.κ) b hb
  have hbX : ∀ v, b v ∈ Ideal.span {(PowerSeries.X : PowerSeries C.κ)} := fun v => by
    simp only [b]; split_ifs
    · exact Ideal.subset_span rfl
    · exact Ideal.zero_mem _
  have hmap : Ideal.map ψ (Ideal.span (Set.range C.boundary) ⊔ maximalIdeal C.R ^ 2) ≤
      Ideal.span {(PowerSeries.X : PowerSeries C.κ) ^ 2} := by
    rw [Ideal.map_sup, sup_le_iff]
    constructor
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨bb, rfl⟩, rfl⟩
      have : ψ (C.boundary bb) = 0 := by
        cases bb with
        | inl i =>
          show ψ (C.vars (.inl i)) = 0
          rw [hψv]; simp [b]
        | inr i =>
          show ψ (C.vars (.inr (.inl i))) = 0
          rw [hψv]; simp [b]
      rw [SetLike.mem_coe, this]; exact Ideal.zero_mem _
    · rw [Ideal.map_pow, ← hspan, Ideal.map_span, ← Ideal.span_singleton_pow]
      apply Ideal.pow_right_mono ?_ 2
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, hψv]; exact hbX v
  intro hmem
  have h := hmap (Ideal.mem_map_of_mem ψ hmem)
  have hu : ψ (C.u p) = PowerSeries.X := by
    show ψ (C.vars (.inr (.inr p))) = _
    rw [hψv]; simp [b]
  rw [hu, Ideal.mem_span_singleton'] at h
  obtain ⟨g, hg⟩ := h
  have := congrArg (PowerSeries.coeff 1) hg
  rw [mul_comm, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X] at this
  simp at this

theorem u_ne_zero (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (p : Fin C.c) : ((C.u p : C.R) : E) ≠ 0 := by
  have hL : IsLocalRing C.R := by obtain ⟨-, hHL, -⟩ := hH; exact hHL.toIsLocalRing
  intro h
  apply u_not_mem_span_bdy_sup_maximalIdeal_sq C hH p
  have : C.u p = 0 := Subtype.ext h
  rw [this]; exact Ideal.zero_mem _

end ChartFacts

section RSP

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isPartOfRegularParams_extend_of_not_mem_span {S : Subalgebra k E} {ι : Type*} [Fintype ι] {f : ι → E} {hom : E → Prop}
    (hP : IsPartOfRegularParams S f hom) {t : E} (ht : t ∈ S) (htnu : ¬ IsUnitIn S t)
    (hnot : ∀ a : ι → E, (∀ i, a i ∈ S) → ∀ (s : ℕ) (c g : Fin s → E), (∀ j, IsInMaximalIdeal S (c j)) →
      (∀ j, IsInMaximalIdeal S (g j)) → t ≠ ∑ i, a i * f i + ∑ j, c j * g j) :
    IsPartOfRegularParams S (fun o : Option ι => o.elim t f) hom := by
  classical
  obtain ⟨hreg, fb, hfb, e, nl, hnl, hspan, hdim⟩ := hP
  have hm : ∀ x : S, x ∈ maximalIdeal S ↔ ¬ IsUnitIn S (x : E) := by
    intro x
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnitIn_iff_isUnit x.2]
  have htm : (⟨t, ht⟩ : S) ∈ maximalIdeal S := (hm _).2 htnu
  have hall : ∀ z ∈ Set.range fb ∪ Set.range nl, z ∈ maximalIdeal S := fun z hz => hspan ▸ Ideal.subset_span hz
  have htm' := htm
  rw [← hspan, ← Set.Sum.elim_range, Ideal.mem_span_range_iff_exists_fun] at htm'
  obtain ⟨cc, hcc⟩ := htm'
  rw [Fintype.sum_sum_type] at hcc
  simp only [Sum.elim_inl, Sum.elim_inr] at hcc
  by_cases hex : ∃ l, IsUnit (cc (.inr l))
  · obtain ⟨l, hl⟩ := hex
    cases e with
    | zero => exact l.elim0
    | succ e' =>
      refine ⟨hreg, fun o => o.elim ⟨t, ht⟩ fb, ?_, e', fun j => nl (l.succAbove j), fun j => hnl _, ?_, ?_⟩
      · intro o; cases o with
        | none => rfl
        | some b => exact hfb b
      · apply le_antisymm
        · rw [Ideal.span_le]
          rintro z (⟨o, rfl⟩ | ⟨j, rfl⟩)
          · cases o with
            | none => exact htm
            | some b => exact hall _ (Or.inl ⟨b, rfl⟩)
          · exact hall _ (Or.inr ⟨_, rfl⟩)
        · rw [← hspan, Ideal.span_le]
          rintro z (⟨b, rfl⟩ | ⟨j, rfl⟩)
          · exact Ideal.subset_span (Or.inl ⟨some b, rfl⟩)
          · rcases Fin.eq_self_or_eq_succAbove l j with rfl | ⟨i, rfl⟩
            · obtain ⟨v, hv⟩ := hl
              rw [Fin.sum_univ_succAbove _ j] at hcc
              have hx : nl j = ((v⁻¹ : Sˣ) : S) * ((⟨t, ht⟩ : S) - ∑ b, cc (.inl b) * fb b -
                  ∑ i, cc (.inr (j.succAbove i)) * nl (j.succAbove i)) := by
                rw [← hcc, ← hv]
                have : ((v⁻¹ : Sˣ) : S) * (v : S) = 1 := v.inv_mul
                linear_combination (-(nl j)) * this
              rw [hx]
              refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.sub_mem _ ?_ ?_) ?_)
              · exact Ideal.subset_span (Or.inl ⟨none, rfl⟩)
              · exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨some b, rfl⟩))
              · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
            · exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      · rw [← hdim, Fintype.card_option]
        congr 2
        omega
  · simp only [not_exists] at hex
    exfalso
    refine hnot (fun i => (cc (.inl i) : E)) (fun i => (cc _).2) e (fun j => (cc (.inr j) : E)) (fun j => (nl j : E))
      (fun j => ⟨(cc _).2, (hm _).1 (hex j)⟩) (fun j => ⟨(nl j).2, (hm _).1 (hall _ (Or.inr ⟨j, rfl⟩))⟩) ?_
    have := congrArg Subtype.val hcc
    push_cast at this
    rw [← this]
    simp [hfb]

end RSP

end Foliation.AllRanks.Local.Slicing
