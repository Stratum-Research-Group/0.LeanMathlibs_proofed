import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace FormallyEtaleTargets

open MvPowerSeries

section

variable {R : Type*} [CommRing R]

theorem sum_range_sub_sum_range_mem_pow (I : Ideal R) (u : ℕ → R) (hu : ∀ k, u k ∈ I ^ k) {m n : ℕ} (h : m ≤ n) :
    (∑ k ∈ Finset.range n, u k) - ∑ k ∈ Finset.range m, u k ∈ I ^ m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm]
    exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right hmn (hu n))

theorem isPrecomplete_sup (I J : Ideal R) (hI : IsPrecomplete I R) (hJ : IsPrecomplete J R) :
    IsPrecomplete (I ⊔ J) R := by
  refine ⟨fun f hf => ?_⟩
  have hf' : ∀ m n, m ≤ n → f m - f n ∈ (I ⊔ J) ^ m :=
    fun m n h => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem _ m _ _).1 (hf h)
  have hsplit : ∀ k, ∃ a b : R, a ∈ I ^ k ∧ b ∈ J ^ k ∧ f (2 * (k + 1)) - f (2 * k) = a + b := by
    intro k
    have h1 : f (2 * (k + 1)) - f (2 * k) ∈ (I ⊔ J) ^ (k + k) := by
      rw [← two_mul, ← neg_sub, Ideal.neg_mem_iff]
      exact hf' _ _ (by omega)
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow h1)
    exact ⟨u, w, hu, hw, huw.symm⟩
  choose a b ha hb hab using hsplit
  obtain ⟨La, hLa⟩ := hI.prec (f := fun n => ∑ k ∈ Finset.range n, a k)
    (fun {m n} h => by
      rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem, ← Ideal.neg_mem_iff, neg_sub]; exact sum_range_sub_sum_range_mem_pow I a ha h)
  obtain ⟨Lb, hLb⟩ := hJ.prec (f := fun n => ∑ k ∈ Finset.range n, b k)
    (fun {m n} h => by
      rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem, ← Ideal.neg_mem_iff, neg_sub]; exact sum_range_sub_sum_range_mem_pow J b hb h)
  have htel : ∀ n, f (2 * n) = f 0 + (∑ k ∈ Finset.range n, a k) + ∑ k ∈ Finset.range n, b k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination (hab n) + ih
  refine ⟨f 0 + La + Lb, fun n => ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem]
  have e : f n - (f 0 + La + Lb) = (f n - f (2 * n)) +
      ((∑ k ∈ Finset.range n, a k) - La) + ((∑ k ∈ Finset.range n, b k) - Lb) := by
    rw [htel n]; ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.add_mem _ (hf' _ _ (by omega)) ?_) ?_
  · exact Ideal.pow_right_mono le_sup_left n ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem _ n _ _).1 (hLa n))
  · exact Ideal.pow_right_mono le_sup_right n ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem _ n _ _).1 (hLb n))

end

section

variable {A : Type*} [CommRing A] {n : ℕ}

noncomputable def orderIdeal (m : ℕ) : Ideal (MvPowerSeries (Fin n) A) where
  carrier := {f | (m : ℕ∞) ≤ f.order}
  add_mem' {f g} hf hg := (le_min hf hg).trans MvPowerSeries.min_order_le_add
  zero_mem' := by simp [MvPowerSeries.order_zero]
  smul_mem' c f hf := by
    show (m : ℕ∞) ≤ (c * f).order
    exact (show (m : ℕ∞) ≤ f.order from hf).trans (le_add_self.trans (MvPowerSeries.le_order_mul (f := c) (g := f)))

theorem span_X_pow_le_orderIdeal (m : ℕ) :
    Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A)) ^ m ≤ orderIdeal m := by
  induction m with
  | zero => intro f _; show ((0 : ℕ) : ℕ∞) ≤ _; simp
  | succ m ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have h1 : Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A)) ≤ orderIdeal 1 := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show ((1 : ℕ) : ℕ∞) ≤ _
      rw [Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
      simp
    have hy1 : ((1 : ℕ) : ℕ∞) ≤ y.order := h1 hy
    have hxm : (m : ℕ∞) ≤ x.order := ih hx
    show ((m + 1 : ℕ) : ℕ∞) ≤ (x * y).order
    push_cast
    exact (add_le_add hxm (by simpa using hy1)).trans MvPowerSeries.le_order_mul

theorem coeff_eq_zero_of_mem_span_X_pow {m : ℕ} {f : MvPowerSeries (Fin n) A}
    (hf : f ∈ Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A)) ^ m) (d : Fin n →₀ ℕ)
    (hd : d.degree < m) : coeff d f = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) (span_X_pow_le_orderIdeal m hf))

theorem pow_dvd_coeff_of_mem_span_p_pow (p : ℕ) {m : ℕ} {f : MvPowerSeries (Fin n) A}
    (hf : f ∈ Ideal.span {(p : MvPowerSeries (Fin n) A)} ^ m) (d : Fin n →₀ ℕ) : (p : A) ^ m ∣ coeff d f := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
  obtain ⟨g, rfl⟩ := hf
  rw [← map_natCast (MvPowerSeries.C (σ := Fin n) (R := A)) p, ← map_pow, MvPowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

end

end FormallyEtaleTargets

namespace FormallyEtaleTargets

open MvPowerSeries

section

variable {A : Type*} [CommRing A] {n : ℕ}

theorem mem_span_X_of_constantCoeff_eq_zero {f : MvPowerSeries (Fin n) A} (hf : constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A)) := by
  classical
  let g : Fin n → MvPowerSeries (Fin n) A := fun i =>
    (fun m => if m i ≠ 0 ∧ ∀ k < i, m k = 0 then coeff m f else 0 : MvPowerSeries (Fin n) A)
  have hg : ∀ i, X i ∣ g i := fun i => X_dvd_iff.2 fun m hm => by
    show (if m i ≠ 0 ∧ ∀ k < i, m k = 0 then coeff m f else 0) = 0
    rw [if_neg (fun h => h.1 hm)]
  have hsum : f = ∑ i, g i := by
    ext m
    rw [map_sum]
    show coeff m f = ∑ i, (if m i ≠ 0 ∧ ∀ k < i, m k = 0 then coeff m f else 0)
    by_cases hm : m = 0
    · subst hm
      rw [Finset.sum_eq_zero fun i _ => if_neg fun h => h.1 (Finsupp.zero_apply)]
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    · have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm
      have hi0 : m (m.support.min' hne) ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem _ _)
      have hlt : ∀ k < m.support.min' hne, m k = 0 := fun k hk => by
        by_contra h
        exact absurd (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 h)) (not_le.2 hk)
      rw [Finset.sum_eq_single (m.support.min' hne)]
      · rw [if_pos ⟨hi0, hlt⟩]
      · intro i _ hi
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rcases (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 h1)).lt_or_eq with h | h
        · exact hi0 (h2 _ h)
        · exact hi h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨h, hh⟩ := hg i
  rw [hh]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem constantCoeff_eq_zero_of_mem_span_X {f : MvPowerSeries (Fin n) A}
    (hf : f ∈ Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A))) : constantCoeff f = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_eq_zero_of_mem_span_X_pow (m := 1) (by rw [pow_one]; exact hf) 0 (by simp)

theorem pow_dvd_coeff_of_mem_sup_pow (p : ℕ) {k : ℕ} {z : MvPowerSeries (Fin n) A}
    (hz : z ∈ (Ideal.span {(p : MvPowerSeries (Fin n) A)} ⊔
      Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A))) ^ (k + k))
    (d : Fin n →₀ ℕ) (hd : d.degree < k) : (p : A) ^ k ∣ coeff d z := by
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow hz)
  rw [map_add, coeff_eq_zero_of_mem_span_X_pow hw d hd, add_zero]
  exact pow_dvd_coeff_of_mem_span_p_pow p hu d

theorem eq_zero_of_pow_dvd (p : ℕ) (hA : IsHausdorff (Ideal.span {(p : A)}) A) (a : A) (K : ℕ)
    (h : ∀ k, K ≤ k → (p : A) ^ k ∣ a) : a = 0 := by
  refine hA.haus a fun j => ?_
  rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem, sub_zero, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.mem_span_singleton_pow_iff_pow_dvd]
  exact (pow_dvd_pow _ (Nat.le_add_left j K)).trans (h (K + j) (Nat.le_add_right _ _))

theorem formalEtaleTarget_mvPowerSeries (p : ℕ) [Fact p.Prime] (hA : IsAdicComplete (Ideal.span {(p : A)}) A) :
    FormalEtaleTarget p (Ideal.span {(p : MvPowerSeries (Fin n) A)} ⊔
        Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A)))
      (Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A))) := by
  have hP : IsAdicComplete (Ideal.span {(p : MvPowerSeries (Fin n) A)}) (MvPowerSeries (Fin n) A) :=
    PBasisPair.isAdicComplete_mvPowerSeries hA
  have hX : IsAdicComplete (Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A)))
      (MvPowerSeries (Fin n) A) := inferInstance
  refine ⟨?_, ?_, ⟨1, ?_⟩, le_sup_right, ?_⟩
  · exact Submodule.FG.sup (Submodule.fg_span_singleton _) (Submodule.fg_span (Set.finite_range _))
  · have hH : IsHausdorff (Ideal.span {(p : MvPowerSeries (Fin n) A)} ⊔
        Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) A))) (MvPowerSeries (Fin n) A) := by
      refine ⟨fun x hx => ?_⟩
      ext d
      rw [map_zero]
      refine eq_zero_of_pow_dvd p hA.toIsHausdorff _ (d.degree + 1) fun k hk => ?_
      have hxk := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem _ _ _ _).1 (hx (k + k))
      rw [sub_zero] at hxk
      exact pow_dvd_coeff_of_mem_sup_pow p hxk d (by omega)
    exact { toIsHausdorff := hH, toIsPrecomplete := isPrecomplete_sup _ _ hP.toIsPrecomplete hX.toIsPrecomplete }
  · rw [pow_one]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · refine le_antisymm (fun x hx => ?_) (le_iInf fun m => le_sup_left)
    rw [Submodule.mem_iInf] at hx
    apply mem_span_X_of_constantCoeff_eq_zero
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    refine eq_zero_of_pow_dvd p hA.toIsHausdorff _ 1 fun k hk => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hx (k + k))
    rw [map_add, coeff_eq_zero_of_mem_span_X_pow (m := 1) (by rw [pow_one]; exact hy) 0 (by simp), zero_add]
    exact pow_dvd_coeff_of_mem_sup_pow p hz 0 (by simp; omega)

end

end FormallyEtaleTargets

section

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets

theorem existsUniqueFormalExpansionMap (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsUniqueFormalExpansionMap p O n S := by
  intro C j
  have hT := formalEtaleTarget_mvPowerSeries (n := n) p (WittVector.isAdicCompleteIdealSpanP (p := p) (k := O))
  have hb := PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p hp.out S n (fun i => C.τ (MvPolynomial.X i)) C.fpair _ _ hT.1 hT.2.1
    hT.2.2.1 _ hT.2.2.2.1 hT.2.2.2.2
  let Xi : Ideal (MvPowerSeries (Fin n) (WittVector p O)) :=
    Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) (WittVector p O)))
  let Cw := algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
  let a : Fin n → MvPowerSeries (Fin n) (WittVector p O) := fun i =>
    Cw (j (C.coord i)) + Cw (j (C.logFactor i)) * MvPowerSeries.X i
  have ha : ∀ i, Ideal.Quotient.mk Xi (a i) = ((Ideal.Quotient.mk Xi).comp (Cw.comp j)) (C.τ (MvPolynomial.X i)) := by
    intro i
    simp only [RingHom.comp_apply, a]
    rw [Ideal.Quotient.eq]
    show Cw (j (C.coord i)) + Cw (j (C.logFactor i)) * MvPowerSeries.X i - Cw (j (C.coord i)) ∈ Xi
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hconst : ∀ x : WittVector p O, MvPowerSeries.constantCoeff (Cw x) = x := fun x => by
    simp [Cw, MvPowerSeries.algebraMap_apply]
  refine ⟨?_, fun J J' hJ hJ' => hb.1 ?_⟩
  · obtain ⟨J, hJ⟩ := hb.2 ⟨((Ideal.Quotient.mk Xi).comp (Cw.comp j), a), ha⟩
    have hJ1 : (Ideal.Quotient.mk Xi).comp J = (Ideal.Quotient.mk Xi).comp (Cw.comp j) :=
      congrArg (fun q => q.1.1) hJ
    have hJ2 : ∀ i, J (C.τ (MvPolynomial.X i)) = a i := fun i => congrArg (fun q => q.1.2 i) hJ
    refine ⟨J, fun s => ?_, fun i => hJ2 i⟩
    have h := RingHom.congr_fun hJ1 s
    simp only [RingHom.comp_apply] at h
    have h2 := constantCoeff_eq_zero_of_mem_span_X (Ideal.Quotient.eq.1 h)
    rw [map_sub, sub_eq_zero, hconst] at h2
    exact h2
  · refine Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.2 ?_) (funext fun i => ?_))
    · apply mem_span_X_of_constantCoeff_eq_zero
      rw [map_sub, hJ.1 s, hJ'.1 s, sub_self]
    · exact (hJ.2 i).trans (hJ'.2 i).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
