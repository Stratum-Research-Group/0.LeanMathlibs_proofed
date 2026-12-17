import LargeCharacteristic.Mixed.LogGerm.Compare

noncomputable section

universe u

open scoped Classical

namespace LargeCharacteristic.Mixed

open MvPowerSeries in

theorem logDropTermSpan_mem_span_monomial {σ R : Type*} [Finite σ] [CommSemiring R]
    (U : Set (σ →₀ ℕ)) (f : MvPowerSeries σ R) (hf : ∀ n, coeff n f ≠ 0 → n ∈ U) :
    f ∈ Ideal.span ((fun n => monomial n (1 : R)) '' U) := by
  have hfin : {n | Minimal (· ∈ U) n}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hex : ∀ n ∈ U, ∃ m, Minimal (· ∈ U) m ∧ m ≤ n := fun n hn => by
    obtain ⟨b, hb, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hn
    exact ⟨b, hmin, hb⟩
  let ch : (σ →₀ ℕ) → (σ →₀ ℕ) := fun n => if h : n ∈ U then Classical.choose (hex n h) else 0
  let g : (σ →₀ ℕ) → MvPowerSeries σ R := fun m n => if ch (n + m) = m then coeff (n + m) f else 0
  have hg : ∀ m n, coeff n (g m) = if ch (n + m) = m then coeff (n + m) f else 0 := fun _ _ => rfl
  have hsum : f = ∑ m ∈ hfin.toFinset, monomial m (1 : R) * g m := by
    ext n
    rw [map_sum]
    simp_rw [coeff_monomial_mul, hg, one_mul]
    have h1 : ∀ m ∈ hfin.toFinset, (if m ≤ n then (if ch (n - m + m) = m then coeff (n - m + m) f
        else 0) else 0) = if ch n = m then (if m ≤ n then coeff n f else 0) else 0 := by
      intro m _
      by_cases hmn : m ≤ n
      · rw [if_pos hmn, if_pos hmn, tsub_add_cancel_of_le hmn]
      · rw [if_neg hmn]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl h1]
    by_cases h0 : coeff n f = 0
    · rw [h0]; simp
    · have hn := hf n h0
      have hc : Minimal (· ∈ U) (ch n) ∧ ch n ≤ n := by
        simp only [ch, dif_pos hn]; exact Classical.choose_spec (hex n hn)
      rw [Finset.sum_ite_eq, if_pos (hfin.mem_toFinset.2 hc.1), if_pos hc.2]
  rw [hsum]
  refine Ideal.sum_mem _ (fun m hm => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨m, ?_, rfl⟩))
  exact (hfin.mem_toFinset.1 hm).prop

theorem logDropTermSpan_sum_split {s : ℕ} (nE : Fin s → ℕ) (g : Fin s → ℝ) :
    ∑ j, g j = ∑ j : {j : Fin s // 0 < nE j}, g j.1 + ∑ j : {j : Fin s // nE j = 0}, g j.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < nE j) g]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun j => by omega)) _ _ (fun _ => rfl)

open MvPowerSeries in

theorem logDropTermSpan_map_monomial {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S]
    (φ : MvPowerSeries σ R →+* S) (n : σ →₀ ℕ) :
    φ (monomial n (1 : R)) = ∏ k, φ (X k) ^ n k := by
  have h : (monomial n (1 : R)) = ∏ k, (X k : MvPowerSeries σ R) ^ n k := by
    rw [← MvPolynomial.coe_monomial, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    show MvPolynomial.coeToMvPowerSeries.ringHom (∏ k, MvPolynomial.X k ^ n k) = _
    rw [map_prod]
    simp [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  rw [h, map_prod]
  simp [map_pow]

section TermSpan

variable {D : Type u} [CommRing D] {s m a f : ℕ} {e : Fin s → D} {x : Fin m → D} {Y : Fin a → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem logDropTermSpan_mem {κ : Type*} [Field κ]
    (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ ≃+* logConeBase x Y e N nY nE)
    (hΦ : ∀ j, Φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j.1))
    (ε' : Fin s → ℝ) (l : ℕ)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hhom : ∀ d, P.coeff d ≠ 0 → ∑ j, (d (Sum.inl j) : ℝ) * (w j : ℝ) +
      ∑ j : {j : Fin s // 0 < nE j}, (d (Sum.inr j) : ℝ) * ((nE j.1 : ℝ) / N) = l)
    (hbound : ∀ d n, P.coeff d ≠ 0 → MvPowerSeries.coeff n (Φ.symm (P.coeff d)) ≠ 0 →
      (l : ℝ) ≤ ∑ j, (d (Sum.inl j) : ℝ) * (w j : ℝ) +
        ∑ j : {j : Fin s // 0 < nE j}, (d (Sum.inr j) : ℝ) * ε' j.1 +
        ∑ j : {j : Fin s // nE j = 0}, (n (Sum.inr j) : ℝ) * ε' j.1) :
    P ∈ logTermSpan x Y e w N nY nE ε' l := by
  rw [P.as_sum]
  refine Submodule.sum_mem _ (fun d hd => ?_)
  have hd0 : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  let T : Submodule (logConeBase x Y e N nY nE) (logConeBase x Y e N nY nE) :=
    (logTermSpan x Y e w N nY nE ε' l).comap (MvPolynomial.monomial d)
  suffices hT : P.coeff d ∈ T from hT
  let U : Set (Fin f ⊕ {j : Fin s // nE j = 0} →₀ ℕ) := {n | (l : ℝ) ≤
    ∑ j, (d (Sum.inl j) : ℝ) * (w j : ℝ) +
      ∑ j : {j : Fin s // 0 < nE j}, (d (Sum.inr j) : ℝ) * ε' j.1 +
      ∑ j : {j : Fin s // nE j = 0}, (n (Sum.inr j) : ℝ) * ε' j.1}
  have h1 := logDropTermSpan_mem_span_monomial U (Φ.symm (P.coeff d))
    (fun n hn => hbound d n hd0 hn)
  have h2 : P.coeff d ∈ Ideal.map (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ →+*
      logConeBase x Y e N nY nE) (Ideal.span ((fun n => MvPowerSeries.monomial n (1 : κ)) '' U)) := by
    have := Ideal.mem_map_of_mem (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ →+*
      logConeBase x Y e N nY nE) h1
    simpa using this
  rw [Ideal.map_span] at h2
  refine (Submodule.span_le.2 ?_ : Ideal.span _ ≤ T) h2
  rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩

  have hgen := logDropTermSpan_map_monomial
    (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ →+* logConeBase x Y e N nY nE) n
  simp only [RingHom.coe_coe] at hgen
  show MvPolynomial.monomial d (Φ (MvPowerSeries.monomial n (1 : κ))) ∈ logTermSpan x Y e w N nY nE ε' l
  rw [hgen, Fintype.prod_sum_type]
  simp only [hΦ]
  set β := ∏ k, Φ (MvPowerSeries.X (Sum.inl k)) ^ n (Sum.inl k)
  let γ : Fin s → ℕ := fun j => if h : 0 < nE j then d (Sum.inr ⟨j, h⟩) else
    n (Sum.inr ⟨j, by omega⟩)
  have hE : ∏ j : {j : Fin s // nE j = 0}, (Ideal.Quotient.mk _ (e j.1) :
      logConeBase x Y e N nY nE) ^ n (Sum.inr j) =
      ∏ j ∈ Finset.univ.filter (fun j => nE j = 0), Ideal.Quotient.mk _ (e j) ^ γ j := by
    rw [Finset.prod_subtype (p := fun j => nE j = 0) (Finset.univ.filter (fun j => nE j = 0))
      (fun j => by simp)]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hj : ¬ 0 < nE j.1 := by have := j.2; omega
    simp only [γ, dif_neg hj]
  have hmono : MvPolynomial.monomial d (1 : logConeBase x Y e N nY nE) =
      (∏ j, MvPolynomial.X (Sum.inl j) ^ (d (Sum.inl j))) *
        ∏ j : {j : Fin s // 0 < nE j}, MvPolynomial.X (Sum.inr j) ^ γ j.1 := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [γ, dif_pos j.2]
  have hsplit : MvPolynomial.monomial d (β * ∏ j : {j : Fin s // nE j = 0},
      (Ideal.Quotient.mk _ (e j.1) : logConeBase x Y e N nY nE) ^ n (Sum.inr j)) =
      β • (MvPolynomial.C (∏ j ∈ Finset.univ.filter (fun j => nE j = 0),
        Ideal.Quotient.mk _ (e j) ^ γ j) * (∏ j, MvPolynomial.X (Sum.inl j) ^ (d (Sum.inl j))) *
        ∏ j : {j : Fin s // 0 < nE j}, MvPolynomial.X (Sum.inr j) ^ γ j.1) := by
    rw [hE, mul_assoc, ← hmono, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.smul_monomial,
      smul_eq_mul]
  rw [hsplit]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => d (Sum.inl j), γ, ?_, ?_, rfl⟩)
  · rw [logDropTermSpan_sum_split nE, ← hhom d hd0]
    congr 1
    rw [← add_zero (∑ j : {j : Fin s // 0 < nE j}, (d (Sum.inr j) : ℝ) * ((nE j.1 : ℝ) / N))]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [γ, dif_pos j.2]
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      simp [j.2]
  · rw [logDropTermSpan_sum_split nE, ← add_assoc]
    refine le_of_le_of_eq hn ?_
    congr 1
    · congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [γ, dif_pos j.2]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj : ¬ 0 < nE j.1 := by have := j.2; omega
      simp only [γ, dif_neg hj]

end TermSpan

end LargeCharacteristic.Mixed
