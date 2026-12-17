import LargeCharacteristic.Mixed.LogGerm.Defs
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.LocalInvariant.Admissible
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Invariant.SepParamFinite

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logStratumInv_monomialIdeal_le {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (nz : Fin n → ℕ) {k : ℕ} (hk : 1 ≤ k) (I : Ideal R) (hI : ∀ i, 0 < nz i → z i ∈ I) :
    valuativeMonomialIdeal z nz k ≤ I := by
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  have hpos : 0 < ∑ i, nz i * β i := lt_of_lt_of_le (by omega) hβ
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hni : 0 < nz i := Nat.pos_of_ne_zero (mul_ne_zero_iff.1 hi).1
  have hbi : β i ≠ 0 := (mul_ne_zero_iff.1 hi).2
  obtain ⟨c, hc⟩ := (dvd_pow_self (z i) hbi).trans (Finset.dvd_prod_of_mem (fun j => z j ^ β j)
    (Finset.mem_univ i))
  rw [SetLike.mem_coe, hc]
  exact Ideal.mul_mem_right _ _ (hI i hni)

private theorem logStratumInv_pad {R : Type*} [CommRing R] {y : R} {m M : ℕ} (hmM : m ≤ M)
    {c : ℕ → R} (heq : y ^ m + ∑ l ∈ Finset.Icc 1 m, c l * y ^ (m - l) = 0) :
    y ^ M + ∑ l ∈ Finset.Icc 1 M, (if l ≤ m then c l else 0) * y ^ (M - l) = 0 := by
  have h1 : ∑ l ∈ Finset.Icc 1 M, (if l ≤ m then c l else 0) * y ^ (M - l) =
      y ^ (M - m) * ∑ l ∈ Finset.Icc 1 m, c l * y ^ (m - l) := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.Icc_subset_Icc_right hmM)
      (f := fun l => (if l ≤ m then c l else 0) * y ^ (M - l)) ?_]
    · refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨-, h2⟩ := Finset.mem_Icc.1 hl
      rw [if_pos h2, ← mul_assoc, mul_comm (y ^ (M - m)), mul_assoc, ← pow_add]
      congr 2
      omega
    · intro l hl hl'
      have hlm : ¬ l ≤ m := fun h => hl' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hl).1, h⟩)
      simp only [if_neg hlm, zero_mul]
  have h2 : y ^ M = y ^ (M - m) * y ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, h2, ← mul_add, heq, mul_zero]

private theorem logStratumInv_common_denom {k : ℕ} (q : Fin k → ℚ) (hq : ∀ j, 0 ≤ q j) (M : ℕ)
    (hM : 0 < M) (hdvd : ∀ j, (q j).den ∣ M) : ∃ n : Fin k → ℕ, ∀ j, q j = (n j : ℚ) / M := by
  refine ⟨fun j => (q j).num.toNat * (M / (q j).den), fun j => ?_⟩
  have hnum : 0 ≤ (q j).num := Rat.num_nonneg.2 (hq j)
  obtain ⟨c, hc⟩ := hdvd j
  have hden : 0 < (q j).den := (q j).den_pos
  have hc' : M / (q j).den = c := by rw [hc, Nat.mul_div_cancel_left _ hden]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    omega
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hnumq : (((q j).num.toNat : ℕ) : ℚ) = ((q j).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hMq : (M : ℚ) = (q j).den * c := by rw [hc]; push_cast; ring
  simp only [hc']
  rw [Nat.cast_mul, hnumq, hMq, mul_div_mul_right _ _ hcq, Rat.num_div_den]

private theorem logStratumInv_level_eq {R : Type*} [CommRing R] {a : ℕ} (z : Fin a → R)
    (w : Fin a → ℚ) {N : ℕ} (hN : 0 < N) {nY : Fin a → ℕ} (hwN : ∀ j, w j = (nY j : ℚ) / N) :
    valuativeLevel z (fun j => (w j : ℝ)) 1 = valuativeLevel z (fun j => (nY j : ℝ)) ((N : ℕ) : ℝ) := by
  have hN' : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hfun : (fun j => ((w j : ℚ) : ℝ)) = (1 / (N : ℝ)) • (fun j => (nY j : ℝ)) := by
    funext j
    rw [hwN j, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hfun, valuativeLevel_smul_weights _ _ _ hN']
  congr 1
  field_simp

section Stratum

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logStratumInv_isReduced : IsReduced (logStratum D e) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

theorem logStratumInv_isAdicComplete (hD : IsLogGerm D e p₀ N₀) [Nontrivial (logStratum D e)] :
    IsAdicComplete (maximalIdeal (logStratum D e)) (logStratum D e) := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  have hJ : (Ideal.span (Set.range e)).radical ≠ ⊤ := fun h => one_ne_zero (α := logStratum D e)
    (by
      rw [← map_one (logStratumMk D e)]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h ▸ Submodule.mem_top))
  exact sepFinite_quotient_isAdicComplete _ hJ

theorem logStratumInv_charP (hD : IsLogGerm D e p₀ N₀) [Nontrivial (logStratum D e)] :
    CharP (logStratum D e) (ringChar (ResidueField D)) := by
  refine (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2 ?_
  rcases hD.vertical with h | ⟨hs, h⟩
  · rw [← map_natCast (logStratumMk D e), h, map_zero]
  · rw [← map_natCast (logStratumMk D e)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical
      (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self _)) (h ⟨0, hs⟩)))

theorem logStratumInv_residue_charP (hD : IsLogGerm D e p₀ N₀) [Nontrivial (logStratum D e)] :
    CharP (ResidueField (logStratum D e)) (ringChar (ResidueField D)) := by
  have := logStratumInv_charP hD
  refine (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2 ?_
  rw [← map_natCast (residue (logStratum D e)), CharP.cast_eq_zero, map_zero]

theorem logStratumInv_exists_coefficientField (hD : IsLogGerm D e p₀ N₀)
    [Nontrivial (logStratum D e)] :
    ∃ ι : ResidueField (logStratum D e) →+* logStratum D e,
      ∀ c, residue (logStratum D e) (ι c) = c := by
  have := logStratumInv_isAdicComplete hD
  have := logStratumInv_charP hD
  have := logStratumInv_residue_charP hD
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hD.prime_residueChar⟩
  exact exists_coefficientField (p := ringChar (ResidueField D))

theorem logStratumInv_ringKrullDim (hD : IsLogGerm D e p₀ N₀) {a f : ℕ}
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (logStratum D e) = ((a + f : ℕ) : WithBot ℕ∞) := by
  have h1 := hD.dim_quotient
  rw [hdim] at h1
  have h2 : ringKrullDim (logStratum D e) = ringKrullDim (D ⧸ Ideal.span (Set.range e)) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  rw [h2]
  generalize ringKrullDim (D ⧸ Ideal.span (Set.range e)) = X at h1 ⊢
  induction X using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h1
    exact absurd h1 WithBot.bot_ne_coe
  | coe X =>
    induction X using ENat.recTopCoe with
    | top =>
      have h3 : (((⊤ : ℕ∞)) : WithBot ℕ∞) + (s : WithBot ℕ∞) = (((⊤ + s : ℕ∞)) : WithBot ℕ∞) := rfl
      rw [h3] at h1
      have h4 : ((⊤ + s : ℕ∞)) = ((a + f + s : ℕ) : ℕ∞) := WithBot.coe_injective h1
      rw [top_add] at h4
      exact absurd h4 (ENat.top_ne_natCast _)
    | coe k =>
      have h4 : k + s = a + f + s := by exact_mod_cast h1
      have h5 : k = a + f := by omega
      subst h5
      rfl

end Stratum

theorem logStratumInv_weights_nonneg {a f : ℕ} {w : Fin a → ℚ} (hw : ∀ j, 0 < w j ∧ w j ≤ 1) :
    ∀ k, 0 ≤ Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)) k := by
  intro k
  induction k using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact_mod_cast (hw j).1.le
  | right i =>
    rw [Fin.append_right]

theorem logStratumInv_psi_append {N : ℕ} (g : Gauge N) {a f : ℕ} (v : Fin a → ℝ)
    (hv : ∀ j, 0 ≤ v j) (h : a + f ≤ N) :
    g.psi (Fin.append v (fun _ : Fin f => (0 : ℝ))) = g.psi v := by
  have e1 : Fin.append v (fun _ : Fin f => (0 : ℝ)) ∘ finSumFinEquiv = Sum.elim v (0 : Fin f → ℝ) := by
    funext k
    cases k <;> simp
  rw [← g.psi_comp_equiv finSumFinEquiv (Fin.append v _), e1,
    g.psi_sum_elim_zero hv (by simpa using h)]

section Projection

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}

theorem logStratumInv_exists_projection (hD : IsLogGerm D e p₀ N₀) [Nontrivial (logStratum D e)]
    (hgen : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞)) (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hx : ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1)
    (ι : ResidueField (logStratum D e) →+* logStratum D e)
    (hι : ∀ c, residue (logStratum D e) (ι c) = c) :
    ∃ Φ : MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e)) →+* logStratum D e,
      Φ.comp MvPowerSeries.C = ι ∧
      (∀ k, Φ (MvPowerSeries.X k) = Fin.append (fun j => logStratumMk D e (Y j))
        (fun i => logStratumMk D e (u i)) k) ∧
      IsProjection (logStratum D e) Φ ∧
      Function.Surjective (MvPolynomial.eval₂Hom Φ fun i => logStratumMk D e (x i)) := by
  classical
  have := hD.isNoetherianRing
  have := logStratumInv_isAdicComplete hD
  have := logStratumInv_isReduced (D := D) (e := e)
  set π := logStratumMk D e with hπ
  set t : Fin (a + f) → logStratum D e := Fin.append (fun j => π (Y j)) (fun i => π (u i))
    with ht
  have hYt : ∀ j, π (Y j) = t (Fin.castAdd f j) := fun j => by rw [ht, Fin.append_left]
  have hut : ∀ i, π (u i) = t (Fin.natAdd a i) := fun i => by rw [ht, Fin.append_right]
  have hmaxS : (maximalIdeal D).map π = maximalIdeal (logStratum D e) :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hspan : Ideal.span (Set.range (fun i => π (x i)) ∪ Set.range t) =
      maximalIdeal (logStratum D e) := by
    rw [← hmaxS, ← hgen, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩)
      · exact Ideal.subset_span ⟨x i, Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), rfl⟩
      · induction k using Fin.addCases with
        | left j =>
          rw [← hYt]
          exact Ideal.subset_span ⟨Y j, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), rfl⟩
        | right i =>
          rw [← hut]
          exact Ideal.subset_span ⟨u i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rcases hg with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      · rw [hYt]
        exact Ideal.subset_span (Or.inr ⟨_, rfl⟩)
      · rw [hut]
        exact Ideal.subset_span (Or.inr ⟨_, rfl⟩)
      · rw [show π (e j) = 0 from Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩))]
        exact zero_mem _
  have hN : 0 < ∏ j, (w j).den := Finset.prod_pos fun j _ => (w j).den_pos
  obtain ⟨nY, hwN⟩ := logStratumInv_common_denom w (fun j => (hw j).1.le) _ hN
    (fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hlev := logStratumInv_level_eq (fun j => π (Y j)) w hN hwN
  have hnil : ∀ i, ∃ r : ℕ, π (x i) ^ r ∈ Ideal.span (Set.range t) := by
    intro i
    have hi := hx i
    rw [hlev, valuativeLevel_iff_equation] at hi
    obtain ⟨M, c, -, hc, heq⟩ := hi
    refine ⟨M, ?_⟩
    rw [eq_neg_of_add_eq_zero_left heq]
    refine neg_mem (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
    refine logStratumInv_monomialIdeal_le _ nY ?_ _ (fun j _ => ?_) (hc l)
    · exact Nat.mul_pos (Finset.mem_Icc.1 hl).1 hN
    · rw [hYt]
      exact Ideal.subset_span ⟨_, rfl⟩
  obtain ⟨Φ, hΦC, hΦX, hΦ, hsurj⟩ := Descent.liftProjection_exists_projection ι hι
    (logStratumInv_ringKrullDim hD hdim) t (fun i => π (x i)) hspan hnil
  exact ⟨Φ, hΦC, hΦX, hΦ, hsurj⟩

theorem logStratumInv_admissible [Nontrivial (logStratum D e)] (hD : IsLogGerm D e p₀ N₀)
    (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hx : ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1)
    {Φ : MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e)) →+* logStratum D e}
    (hΦ : IsProjection (logStratum D e) Φ)
    (hΦX : ∀ k, Φ (MvPowerSeries.X k) = Fin.append (fun j => logStratumMk D e (Y j))
      (fun i => logStratumMk D e (u i)) k)
    {F : MonicSystem (MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e))) (Fin m)}
    (hF : IsCharacteristicSystem (logStratum D e) Φ (fun i => logStratumMk D e (x i)) F) :
    F.Admissible 0 (Centre.standard (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))
      (logStratumInv_weights_nonneg hw)) := by
  classical
  have := hD.isNoetherianRing
  have := logStratumInv_isReduced (D := D) (e := e)
  set π := logStratumMk D e with hπ
  set W : Fin (a + f) → ℝ := Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)) with hWdef
  have hW := logStratumInv_weights_nonneg (f := f) hw
  set C : Centre (Fin (a + f)) (ResidueField (logStratum D e)) := Centre.standard W hW with hC
  have hN : 0 < ∏ j, (w j).den := Finset.prod_pos fun j _ => (w j).den_pos
  obtain ⟨nY, hwN⟩ := logStratumInv_common_denom w (fun j => (hw j).1.le) _ hN
    (fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  set N := ∏ j, (w j).den with hNdef
  have hlev := logStratumInv_level_eq (fun j => π (Y j)) w hN hwN
  have hII : ∀ l : ℕ, valuativeMonomialIdeal (fun j => π (Y j)) nY (l * N) ≤
      (C.ideal l).map Φ := by
    intro l
    rw [valuativeMonomialIdeal, Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    let b : Fin (a + f) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.append β (fun _ => 0))
    have hb : ∀ k, b k = Fin.append β (fun _ : Fin f => 0) k := fun k => rfl
    have hmem : familyMonomial C.Y b ∈ C.ideal l := by
      refine C.familyMonomial_mem_ideal ?_
      show (l : ℝ) ≤ exponentWeight W b
      rw [exponentWeight, Fin.sum_univ_add]
      simp only [hb, hWdef, Fin.append_left, Fin.append_right, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hβ' : ((l * N : ℕ) : ℝ) ≤ ∑ j, ((nY j * β j : ℕ) : ℝ) := by exact_mod_cast hβ
      have hwj : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by
        rw [hwN j]
        push_cast
        rfl
      simp only [hwj]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [show ∑ j, (β j : ℝ) * ((nY j : ℝ) / N) = (∑ j, ((nY j * β j : ℕ) : ℝ)) / N by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring]
      rw [le_div_iff₀ hNpos]
      push_cast at hβ' ⊢
      linarith
    have hmap : Φ (familyMonomial C.Y b) = ∏ j, π (Y j) ^ β j := by
      simp only [familyMonomial, hC, Centre.standard, map_prod, map_pow, hΦX]
      rw [Fin.prod_univ_add]
      simp [hb]
    rw [SetLike.mem_coe, ← hmap]
    exact Ideal.mem_map_of_mem Φ hmem
  have hxeq : ∀ i, ∃ (M : ℕ) (c : ℕ → logStratum D e), 1 ≤ M ∧
      (∀ l, c l ∈ valuativeMonomialIdeal (fun j => π (Y j)) nY (l * N)) ∧
      π (x i) ^ M + ∑ l ∈ Finset.Icc 1 M, c l * π (x i) ^ (M - l) = 0 := fun i => by
    have hi := hx i
    rw [hlev, valuativeLevel_iff_equation] at hi
    exact hi
  choose M c hM hc heq using hxeq
  refine Descent.liftProjection_admissible_of_monic hΦ _ hF C (fun k => ?_) (∑ i, M i)
    (fun i => ⟨fun l => if l ≤ M i then c i l else 0, fun l _ _ => ?_,
      logStratumInv_pad (Finset.single_le_sum (fun j _ => Nat.zero_le (M j))
        (Finset.mem_univ i)) (heq i)⟩)
  · show W k ≤ 1
    induction k using Fin.addCases with
    | left j =>
      rw [hWdef, Fin.append_left]
      exact_mod_cast (hw j).2
    | right i =>
      rw [hWdef, Fin.append_right]
      exact zero_le_one
  · show (if l ≤ M i then c i l else 0) ∈ _
    split_ifs
    · exact hII l (hc i l)
    · exact zero_mem _

theorem logStratumInv_isReductionProjection [Nontrivial (logStratum D e)]
    (hD : IsLogGerm D e p₀ N₀) (hDD : IsClassDD (logStratum D e))
    (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hx : ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1)
    {Φ : MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e)) →+* logStratum D e}
    (hΦ : IsProjection (logStratum D e) Φ)
    (hΦX : ∀ k, Φ (MvPowerSeries.X k) = Fin.append (fun j => logStratumMk D e (Y j))
      (fun i => logStratumMk D e (u i)) k)
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom Φ fun i => logStratumMk D e (x i))) :
    IsReductionProjection (logStratum D e) Φ := by
  obtain ⟨F, hF⟩ := LocalInvariant.exists_isCharacteristicSystem hΦ
    (fun i => logStratumMk D e (x i))
  exact LocalInvariant.isReductionProjection_of_admissible hDD hΦ hsurj hF
    (logStratumInv_admissible hD hw hx hΦ hΦX hF)

theorem logStratumInv_exists_data (hD : IsLogGerm D e p₀ N₀) [Nontrivial (logStratum D e)]
    (hgen : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞)) (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hx : ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1) :
    ∃ (ι : ResidueField (logStratum D e) →+* logStratum D e)
      (Φ : MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e)) →+* logStratum D e)
      (F : MonicSystem (MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e))) (Fin m)),
      (∀ c, residue (logStratum D e) (ι c) = c) ∧ Φ.comp MvPowerSeries.C = ι ∧
      (∀ k, Φ (MvPowerSeries.X k) = Fin.append (fun j => logStratumMk D e (Y j))
        (fun i => logStratumMk D e (u i)) k) ∧
      IsProjection (logStratum D e) Φ ∧
      Function.Surjective (MvPolynomial.eval₂Hom Φ fun i => logStratumMk D e (x i)) ∧
      IsCharacteristicSystem (logStratum D e) Φ (fun i => logStratumMk D e (x i)) F ∧
      F.Admissible 0 (Centre.standard (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))
        (logStratumInv_weights_nonneg hw)) := by
  obtain ⟨ι, hι⟩ := logStratumInv_exists_coefficientField hD
  obtain ⟨Φ, hΦC, hΦX, hΦ, hsurj⟩ := logStratumInv_exists_projection hD hgen hdim hw hx ι hι
  obtain ⟨F, hF⟩ := LocalInvariant.exists_isCharacteristicSystem hΦ
    (fun i => logStratumMk D e (x i))
  exact ⟨ι, Φ, F, hι, hΦC, hΦX, hΦ, hsurj, hF, logStratumInv_admissible hD hw hx hΦ hΦX hF⟩

end Projection

theorem logStratum_inv_le_psi {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} [NeZero N₀] (g : Gauge N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hD : IsLogGerm D e p₀ N₀) [Nontrivial (logStratum D e)] {m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hgen : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞)) (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hx : ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1) :
    logInv1 D e g ≤ ENNReal.ofReal (g.psi fun j => (w j : ℝ)) := by
  obtain ⟨ι, hι⟩ := logStratumInv_exists_coefficientField hD
  obtain ⟨Φ, -, hΦX, hΦ, hsurj⟩ := logStratumInv_exists_projection hD hgen hdim hw hx ι hι
  obtain ⟨F, hF⟩ := LocalInvariant.exists_isCharacteristicSystem hΦ
    (fun i => logStratumMk D e (x i))
  have hadm := logStratumInv_admissible hD hw hx hΦ hΦX hF
  have hle : a + f ≤ N₀ := by
    obtain ⟨n, hn, hdn, -⟩ := hD.equidimensional
    rw [hdim] at hdn
    have : a + f + s = n := by exact_mod_cast hdn
    omega
  have h1 : logInv1 D e g = ClassDD.inv (logStratum D e) g := dif_pos ‹_›
  have h2 : ClassDD.inv (logStratum D e) g ≤
      ENNReal.ofReal (g.psi (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))) :=
    iInf_le (fun F : WeightedProjection (logStratum D e) => ENNReal.ofReal (g.psi F.w))
      { n := a + f, φ := Φ, isProjection := hΦ,
        w := Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)),
        w_nonneg := logStratumInv_weights_nonneg hw, m := m,
        x := fun i => logStratumMk D e (x i), surjective_eval := hsurj, system := F,
        isCharacteristicSystem := hF, admissible := hadm }
  rw [h1]
  refine h2.trans (le_of_eq ?_)
  rw [logStratumInv_psi_append g _ (fun j => by exact_mod_cast (hw j).1.le) hle]

end LargeCharacteristic.Mixed

end
