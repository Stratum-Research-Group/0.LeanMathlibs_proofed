import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GradedCompletionProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing

variable {A : Type u} [CommRing A] {N : ℕ}

def weightedPowIdeal (m : Ideal A) (k : ℕ) : Ideal (MvPowerSeries (Fin N) A) where
  carrier := {f | ∀ d, MvPowerSeries.coeff d f ∈ m ^ (k - d.degree)}
  add_mem' {f g} hf hg d := by
    rw [map_add]; exact Ideal.add_mem _ (hf d) (hg d)
  zero_mem' d := by rw [map_zero]; exact Ideal.zero_mem _
  smul_mem' c f hf d := by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    have hd : x.1.degree + x.2.degree = d.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    exact Ideal.pow_le_pow_right (by omega) (hf x.2)

theorem weightedPowIdeal_mul_le (m : Ideal A) (k l : ℕ) :
    (weightedPowIdeal m k : Ideal (MvPowerSeries (Fin N) A)) * weightedPowIdeal m l ≤ weightedPowIdeal m (k + l) := by
  classical
  refine Ideal.mul_le.2 fun f hf g hg d => ?_
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hd : x.1.degree + x.2.degree = d.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have := Ideal.mul_mem_mul (hf x.1) (hg x.2)
  rw [← pow_add] at this
  exact Ideal.pow_le_pow_right (by omega) this

theorem weightedPowIdeal_zero (m : Ideal A) : (weightedPowIdeal m 0 : Ideal (MvPowerSeries (Fin N) A)) = ⊤ := by
  rw [eq_top_iff]
  intro f _ d
  simp

theorem maximalIdeal_le_weightedPowIdeal_one [IsLocalRing A] :
    maximalIdeal (MvPowerSeries (Fin N) A) ≤ weightedPowIdeal (maximalIdeal A) 1 := by
  intro f hf d
  by_cases hd : d = 0
  · subst hd
    simp only [map_zero, Nat.sub_zero, pow_one]
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hf ⊢
    rwa [MvPowerSeries.isUnit_iff_constantCoeff] at hf
  · have : d.degree ≠ 0 := by
      rwa [Ne, Finsupp.degree_eq_zero_iff]
    rw [show 1 - d.degree = 0 by omega, pow_zero, Ideal.one_eq_top]
    trivial

theorem maximalIdeal_pow_le_weightedPowIdeal [IsLocalRing A] (k : ℕ) :
    maximalIdeal (MvPowerSeries (Fin N) A) ^ k ≤ weightedPowIdeal (maximalIdeal A) k := by
  induction k with
  | zero => rw [pow_zero, weightedPowIdeal_zero, Ideal.one_eq_top]
  | succ k ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih maximalIdeal_le_weightedPowIdeal_one).trans (weightedPowIdeal_mul_le _ k 1)

theorem mem_finsuppAntidiag_univ_iff {d : Fin N →₀ ℕ} {n : ℕ} :
    d ∈ Finset.finsuppAntidiag Finset.univ n ↔ d.degree = n := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

theorem exists_le_degree_eq_of_le_degree : ∀ (k : ℕ) (d : Fin N →₀ ℕ), k ≤ d.degree → ∃ e ≤ d, e.degree = k
  | 0, _, _ => ⟨0, by simp, map_zero _⟩
  | k + 1, d, hk => by
    obtain ⟨e, hed, he⟩ := exists_le_degree_eq_of_le_degree k d (by omega)
    have hne : d - e ≠ 0 := by
      intro h0
      have : d = e := le_antisymm (tsub_eq_zero_iff_le.1 h0) hed
      rw [this] at hk; omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    refine ⟨e + Finsupp.single i 1, fun j => ?_, by rw [map_add, he, Finsupp.degree_single]⟩
    have hi' : e i < d i := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at hi; omega
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]; exact hed j

variable [IsLocalRing A]

theorem coe_mem_maximalIdeal_pow_of_mem_idealOfVars_pow {j : ℕ} {q : MvPolynomial (Fin N) A} (hq : q ∈ MvPolynomial.idealOfVars (Fin N) A ^ j) :
    (q : MvPowerSeries (Fin N) A) ∈ maximalIdeal (MvPowerSeries (Fin N) A) ^ j := by
  have h1 := Ideal.mem_map_of_mem (MvPolynomial.coeToMvPowerSeries.ringHom :
    MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) A) hq
  rw [Ideal.map_pow] at h1
  refine Ideal.pow_right_mono ?_ j h1
  rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  show MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X i : MvPolynomial (Fin N) A) ∈
    maximalIdeal (MvPowerSeries (Fin N) A)
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
  exact not_isUnit_zero

theorem C_mem_maximalIdeal_pow {j : ℕ} {a : A} (ha : a ∈ maximalIdeal A ^ j) :
    MvPowerSeries.C a ∈ maximalIdeal (MvPowerSeries (Fin N) A) ^ j := by
  have h1 := Ideal.mem_map_of_mem (MvPowerSeries.C : A →+* MvPowerSeries (Fin N) A) ha
  rw [Ideal.map_pow] at h1
  refine Ideal.pow_right_mono ?_ j h1
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  show (MvPowerSeries.C : A →+* MvPowerSeries (Fin N) A) b ∈ maximalIdeal (MvPowerSeries (Fin N) A)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    MvPowerSeries.constantCoeff_C]
  exact hb

theorem monomial_one_mem_maximalIdeal_pow_degree (d : Fin N →₀ ℕ) :
    MvPowerSeries.monomial d (1 : A) ∈ maximalIdeal (MvPowerSeries (Fin N) A) ^ d.degree := by
  rw [← MvPolynomial.coe_monomial]
  exact coe_mem_maximalIdeal_pow_of_mem_idealOfVars_pow ((MvPolynomial.monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).2 le_rfl)

theorem mem_maximalIdeal_pow_of_coeff_eq_zero {k : ℕ} {g : MvPowerSeries (Fin N) A}
    (hg : ∀ d : Fin N →₀ ℕ, d.degree < k → MvPowerSeries.coeff d g = 0) :
    g ∈ maximalIdeal (MvPowerSeries (Fin N) A) ^ k := by
  classical
  have hE : ∀ d : Fin N →₀ ℕ, ∃ e : Fin N →₀ ℕ, k ≤ d.degree → e ≤ d ∧ e.degree = k := by
    intro d
    by_cases hk : k ≤ d.degree
    · obtain ⟨e, h1, h2⟩ := exists_le_degree_eq_of_le_degree k d hk
      exact ⟨e, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose E hE using hE
  let ge : (Fin N →₀ ℕ) → MvPowerSeries (Fin N) A :=
    fun e d' => if E (d' + e) = e then MvPowerSeries.coeff (d' + e) g else 0
  have hsum : g = ∑ e ∈ Finset.finsuppAntidiag Finset.univ k, MvPowerSeries.monomial e 1 * ge e := by
    ext d
    rw [map_sum]
    simp only [MvPowerSeries.coeff_monomial_mul, one_mul]
    by_cases hk : k ≤ d.degree
    · have hterm : ∀ e ∈ Finset.finsuppAntidiag Finset.univ k,
          (if e ≤ d then MvPowerSeries.coeff (d - e) (ge e) else 0) =
            if E d = e then MvPowerSeries.coeff d g else 0 := by
        intro e _
        by_cases h1 : e ≤ d
        · rw [if_pos h1]
          change (if E (d - e + e) = e then MvPowerSeries.coeff (d - e + e) g else 0) = _
          rw [tsub_add_cancel_of_le h1]
        · rw [if_neg h1, if_neg]
          rintro rfl; exact h1 (hE d hk).1
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos]
      rw [mem_finsuppAntidiag_univ_iff]; exact (hE d hk).2
    · rw [hg d (by omega)]
      refine (Finset.sum_eq_zero fun e he => ?_).symm
      rw [mem_finsuppAntidiag_univ_iff] at he
      rw [if_neg]
      intro h1
      have := Finsupp.degree_mono h1
      omega
  rw [hsum]
  refine Ideal.sum_mem _ fun e he => Ideal.mul_mem_right _ _ ?_
  have := monomial_one_mem_maximalIdeal_pow_degree (A := A) e
  rwa [mem_finsuppAntidiag_univ_iff.1 he] at this

theorem weightedPowIdeal_le_maximalIdeal_pow (k : ℕ) :
    (weightedPowIdeal (maximalIdeal A) k : Ideal (MvPowerSeries (Fin N) A)) ≤ maximalIdeal (MvPowerSeries (Fin N) A) ^ k := by
  classical
  intro f hf
  let S : Finset (Fin N →₀ ℕ) := (Finset.range k).biUnion fun j => Finset.finsuppAntidiag Finset.univ j
  have hS : ∀ d, d ∈ S ↔ d.degree < k := by
    intro d
    simp only [S, Finset.mem_biUnion, Finset.mem_range, mem_finsuppAntidiag_univ_iff]
    exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun h => ⟨_, h, rfl⟩⟩
  let h : MvPowerSeries (Fin N) A := ∑ d ∈ S, MvPowerSeries.monomial d (MvPowerSeries.coeff d f)
  have hh : h ∈ maximalIdeal (MvPowerSeries (Fin N) A) ^ k := by
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdk := (hS d).1 hd
    have e1 : MvPowerSeries.monomial d (MvPowerSeries.coeff d f) =
        MvPowerSeries.C (MvPowerSeries.coeff d f) * MvPowerSeries.monomial d 1 := by
      ext x
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
      split_ifs <;> simp
    rw [e1, show k = (k - d.degree) + d.degree by omega, pow_add]
    exact Ideal.mul_mem_mul (C_mem_maximalIdeal_pow (hf d)) (monomial_one_mem_maximalIdeal_pow_degree d)
  have ht : f - h ∈ maximalIdeal (MvPowerSeries (Fin N) A) ^ k := by
    refine mem_maximalIdeal_pow_of_coeff_eq_zero fun d hd => ?_
    rw [map_sub, sub_eq_zero, map_sum]
    simp only [MvPowerSeries.coeff_monomial]
    rw [Finset.sum_ite_eq, if_pos ((hS d).2 hd)]
  have := Ideal.add_mem _ hh ht
  rwa [add_sub_cancel] at this

omit [IsLocalRing A] in
theorem smodEq_pow_smul_top_iff_sub_mem {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion IsLocalRing

theorem mvPowerSeriesIsAdicComplete : MvPowerSeriesIsAdicComplete.{u} := by
  intro A _ _ _ hA N
  have hT : ∀ {n : ℕ} {x : MvPowerSeries (Fin N) A}, x ∈ maximalIdeal (MvPowerSeries (Fin N) A) ^ n →
      ∀ d, MvPowerSeries.coeff d x ∈ maximalIdeal A ^ (n - d.degree) :=
    fun hx d => maximalIdeal_pow_le_weightedPowIdeal _ hx d
  refine { haus' := fun x hx => ?_, prec' := fun {f} hf => ?_ }
  · ext d
    rw [map_zero]
    refine hA.haus' _ fun k => (smodEq_pow_smul_top_iff_sub_mem _ _ _ _).2 ?_
    have h := (smodEq_pow_smul_top_iff_sub_mem _ _ _ _).1 (hx (k + d.degree))
    rw [sub_zero] at h
    rw [sub_zero]
    simpa using hT h d
  · have hs : ∀ d : Fin N →₀ ℕ, ∃ L : A, ∀ n,
        MvPowerSeries.coeff d (f (n + d.degree)) ≡ L [SMOD (maximalIdeal A ^ n • ⊤ : Submodule A A)] := by
      intro d
      refine hA.prec' (fun n => MvPowerSeries.coeff d (f (n + d.degree))) fun {a b} hab => ?_
      rw [smodEq_pow_smul_top_iff_sub_mem]
      have h := (smodEq_pow_smul_top_iff_sub_mem _ _ _ _).1 (hf (show a + d.degree ≤ b + d.degree by omega))
      have := hT h d
      rwa [map_sub, Nat.add_sub_cancel] at this
    choose L hL using hs
    let Lf : MvPowerSeries (Fin N) A := fun d => L d
    refine ⟨Lf, fun n => (smodEq_pow_smul_top_iff_sub_mem _ _ _ _).2 (weightedPowIdeal_le_maximalIdeal_pow n fun d => ?_)⟩
    rw [map_sub]
    change MvPowerSeries.coeff d (f n) - L d ∈ _
    by_cases hdn : d.degree ≤ n
    · have h := (smodEq_pow_smul_top_iff_sub_mem _ _ _ _).1 (hL d (n - d.degree))
      rwa [Nat.sub_add_cancel hdn] at h
    · rw [show n - d.degree = 0 by omega, pow_zero, Ideal.one_eq_top]
      trivial

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
