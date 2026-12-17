import Desingularization.CompleteValuedFields.SeriesPBasisSum
import Desingularization.CompleteValuedFields.MonomialEvalDigits
import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_sum_le_of_forall_le {κ : Type} (s : Finset κ) (f : κ → Q) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma norm_sub_le_max (a b : Q) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have := IsUltrametricDist.norm_add_le_max a (-b); rwa [norm_neg, ← sub_eq_add_neg] at this

theorem elim (R : Subring Q) {κ : Type} [Fintype κ] : ∀ (d : ℕ) (A : Fin d → κ → Q),
    (∀ i K, A i K ∈ R) → (∀ i K, ‖A i K‖ ≤ 1) →
    (∀ c : Fin d → Q, (∀ i, c i ∈ R) → ∀ i, ∃ K, ‖c i‖ ≤ ‖∑ i', c i' * A i' K‖) →
    ∀ c : Fin d → Q, ∀ i, ∃ K, ‖c i‖ ≤ ‖∑ i', c i' * A i' K‖
  | 0, _, _, _, _, _, i => i.elim0
  | d + 1, A, hR, h1, hyp, c, i => by
    classical
    obtain ⟨K0, hK0⟩ := hyp (Pi.single 0 1) (fun i => by
      by_cases h : i = 0
      · subst h; simp [R.one_mem]
      · simp [h, R.zero_mem]) 0
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at hK0
    set α := A 0 K0 with hα
    have hα1 : ‖α‖ = 1 := le_antisymm (h1 0 K0) (by simpa using hK0)
    let A' : Fin d → κ → Q := fun i K => α * A i.succ K - A i.succ K0 * A 0 K
    have hR' : ∀ i K, A' i K ∈ R := fun i K =>
      R.sub_mem (R.mul_mem (hR 0 K0) (hR _ K)) (R.mul_mem (hR _ K0) (hR 0 K))
    have h1' : ∀ i K, ‖A' i K‖ ≤ 1 := fun i K => by
      refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; nlinarith [h1 0 K0, h1 i.succ K, norm_nonneg α, norm_nonneg (A i.succ K)]
      · rw [norm_mul]; nlinarith [h1 i.succ K0, h1 0 K, norm_nonneg (A 0 K), norm_nonneg (A i.succ K0)]
    have hsum : ∀ (c' : Fin d → Q) K, ∑ i, c' i * A' i K =
        ∑ i, α * c' i * A i.succ K - (∑ i, c' i * A i.succ K0) * A 0 K := by
      intro c' K
      simp only [A', Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hyp' : ∀ c' : Fin d → Q, (∀ i, c' i ∈ R) → ∀ i, ∃ K, ‖c' i‖ ≤ ‖∑ i', c' i' * A' i' K‖ := by
      intro c' hc' i
      let c : Fin (d + 1) → Q := Fin.cons (-(∑ i, c' i * A i.succ K0)) fun i => α * c' i
      have hc : ∀ i, c i ∈ R := fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact R.neg_mem (R.sum_mem fun i _ => R.mul_mem (hc' i) (hR _ K0))
        · exact R.mul_mem (hR 0 K0) (hc' i)
      obtain ⟨K, hK⟩ := hyp c hc i.succ
      refine ⟨K, ?_⟩
      have e1 : ∑ i', c i' * A i' K = ∑ i', c' i' * A' i' K := by
        rw [Fin.sum_univ_succ, hsum]
        simp only [c, Fin.cons_zero, Fin.cons_succ]
        ring
      have e2 : ‖c i.succ‖ = ‖c' i‖ := by simp [c, norm_mul, hα1]
      rw [← e2, ← e1]; exact hK
    have IH := elim R d A' hR' h1' hyp'
    let x : κ → Q := fun K => ∑ i', c i' * A i' K
    obtain ⟨Km, -, hKm⟩ := Finset.exists_max_image Finset.univ (fun K => ‖x K‖) ⟨K0, Finset.mem_univ _⟩
    have hsucc : ∀ i : Fin d, ‖c i.succ‖ ≤ ‖x Km‖ := by
      intro i
      obtain ⟨K, hK⟩ := IH (fun i => c i.succ) i
      have e : ∑ i', c i'.succ * A' i' K = α * x K - x K0 * A 0 K := by
        have h2 : ∑ i : Fin d, α * c i.succ * A i.succ K = α * ∑ i : Fin d, c i.succ * A i.succ K := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, h2]; simp only [x, Fin.sum_univ_succ, ← hα]; ring
      rw [e] at hK
      refine hK.trans ((norm_sub_le_max _ _).trans (max_le ?_ ?_))
      · rw [norm_mul, hα1, one_mul]; exact hKm K (Finset.mem_univ _)
      · rw [norm_mul]
        nlinarith [hKm K0 (Finset.mem_univ _), h1 0 K, norm_nonneg (x K0), norm_nonneg (A 0 K)]
    refine ⟨Km, ?_⟩
    refine Fin.cases ?_ (fun i => hsucc i) i
    have e : c 0 * α = x K0 - ∑ i : Fin d, c i.succ * A i.succ K0 := by
      simp only [x, Fin.sum_univ_succ]; ring
    have : ‖c 0‖ = ‖c 0 * α‖ := by rw [norm_mul, hα1, mul_one]
    rw [this, e]
    refine (norm_sub_le_max _ _).trans (max_le (hKm K0 (Finset.mem_univ _)) ?_)
    refine norm_sum_le_of_forall_le _ _ (norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    nlinarith [hsucc i, h1 i.succ K0, norm_nonneg (c i.succ)]

end

section
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
variable {n : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma coeff_nsmul_pow_char_pow (e : ℕ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (L : Fin n →₀ ℕ) :
    coeff (p ^ e • L) (g ^ p ^ e) = coeff L g ^ p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have e1 : p ^ (e + 1) • L = p • (p ^ e • L) := by rw [pow_succ', mul_smul]
    have e2 : g ^ p ^ (e + 1) = (g ^ p ^ e) ^ p := by rw [pow_succ, pow_mul]
    rw [e1, e2, Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.coeff_pow_smul, ih, ← pow_mul, ← pow_succ]

lemma coeff_pow_char_pow_eq_zero_of_forall_ne (e : ℕ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (K : Fin n →₀ ℕ) (hK : ∀ L, K ≠ p ^ e • L) :
    coeff K (g ^ p ^ e) = 0 := by
  induction e generalizing K with
  | zero => exact absurd (one_smul ℕ K).symm (by simpa using hK K)
  | succ e ih =>
    have e2 : g ^ p ^ (e + 1) = (g ^ p ^ e) ^ p := by rw [pow_succ, pow_mul]
    rw [e2]
    by_cases h : ∃ L', K = p • L'
    · obtain ⟨L', rfl⟩ := h
      rw [Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.coeff_pow_smul, ih L' (fun L hL => hK L (by rw [hL, pow_succ', mul_smul])),
        zero_pow (Fact.out : p.Prime).ne_zero]
    · push_neg at h
      exact Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.coeff_pow_of_not_dvd _ _ h

noncomputable def exponentOfFin {q : ℕ} (I : Fin n → Fin q) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma exponentOfFin_apply {q : ℕ} (I : Fin n → Fin q) (m : Fin n) : exponentOfFin I m = I m := by simp [exponentOfFin]

noncomputable def monomialOfFin {q : ℕ} (I : Fin n → Fin q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := ∏ m, X m ^ (I m : ℕ)

lemma monomialOfFin_eq_monomial {q : ℕ} (I : Fin n → Fin q) : (monomialOfFin I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = monomial (exponentOfFin I) 1 := by
  rw [monomialOfFin]
  simp_rw [X_pow_eq]
  rw [prod_monomial, Finset.prod_const_one]
  have : (∑ i, Finsupp.single i (I i : ℕ)) = exponentOfFin I := by
    ext m
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m (fun b _ hb => by
      rw [Finsupp.single_apply, if_neg hb]) (by simp), Finsupp.single_eq_same, exponentOfFin_apply]
  rw [this]

noncomputable def sumMonomialMulPow (q : ℕ) (h : (Fin n → Fin q) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := ∑ I, monomialOfFin I * h I ^ q

lemma exponentOfFin_add_smul_sub_ne_smul_of_ne {q : ℕ} {I J : Fin n → Fin q} (h : I ≠ J) (L L' : Fin n →₀ ℕ)
    (hle : exponentOfFin I ≤ exponentOfFin J + q • L) : exponentOfFin J + q • L - exponentOfFin I ≠ q • L' := by
  intro heq
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h
  have h1 := congrArg (fun K : Fin n →₀ ℕ => K m) heq
  have h2 : exponentOfFin I m ≤ exponentOfFin J m + q * L m := by
    have := hle m; simpa using this
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul] at h1
  rw [exponentOfFin_apply, exponentOfFin_apply] at h1 h2
  have h3 : (J m : ℕ) + q * L m = I m + q * L' m := by omega
  have h4 := congrArg (· % q) h3
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J m).isLt,
    Nat.mod_eq_of_lt (I m).isLt] at h4
  exact hm (Fin.ext h4.symm)

lemma coeff_sumMonomialMulPow_exponentOfFin_add (e : ℕ) (h : (Fin n → Fin (p ^ e)) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (J : Fin n → Fin (p ^ e))
    (L : Fin n →₀ ℕ) : coeff (exponentOfFin J + p ^ e • L) (sumMonomialMulPow (p ^ e) h) = coeff L (h J) ^ p ^ e := by
  rw [sumMonomialMulPow, map_sum, Finset.sum_eq_single J]
  · rw [monomialOfFin_eq_monomial, coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left,
      coeff_nsmul_pow_char_pow]
  · intro I _ hNe
    rw [monomialOfFin_eq_monomial, coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]; exact coeff_pow_char_pow_eq_zero_of_forall_ne _ _ _ (exponentOfFin_add_smul_sub_ne_smul_of_ne hNe L · hle)
    · rfl
  · intro h; exact absurd (Finset.mem_univ J) h

lemma exists_eq_exponentOfFin_add_smul {q : ℕ} (hq : 0 < q) (K : Fin n →₀ ℕ) :
    ∃ (J : Fin n → Fin q) (L : Fin n →₀ ℕ), K = exponentOfFin J + q • L := by
  refine ⟨fun m => ⟨K m % q, Nat.mod_lt _ hq⟩, Finsupp.equivFunOnFinite.symm fun m => K m / q, ?_⟩
  ext m
  simp [exponentOfFin_apply, Nat.mod_add_div]

lemma hasBoundedCoeffs_monomialOfFin {q : ℕ} (I : Fin n → Fin q) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomialOfFin I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  rw [monomialOfFin_eq_monomial]; exact ⟨1, fun K => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma hasBoundedCoeffs_sumMonomialMulPow {q : ℕ} {h : (Fin n → Fin q) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hh : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (h I)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sumMonomialMulPow q h) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_monomialOfFin I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hh I) q)

theorem supNorm_pow_le_supNorm_sumMonomialMulPow (e : ℕ) {h : (Fin n → Fin (p ^ e)) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hh : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (h I))
    (J : Fin n → Fin (p ^ e)) : Desingularization.NonarchimedeanAnalysis.supNorm (h J) ^ p ^ e ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumMonomialMulPow (p ^ e) h) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (hh J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => ?_
  by_cases hK : ∃ L, K = p ^ e • L
  · obtain ⟨L, rfl⟩ := hK
    rw [coeff_nsmul_pow_char_pow, ← coeff_sumMonomialMulPow_exponentOfFin_add e h J L]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_sumMonomialMulPow hh) _
  · push_neg at hK
    rw [coeff_pow_char_pow_eq_zero_of_forall_ne _ _ _ hK, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _

theorem exists_eq_sumMonomialMulPow [IsAlgClosed P] (e : ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ∃ h : (Fin n → Fin (p ^ e)) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (h I)) ∧ f = sumMonomialMulPow (p ^ e) h := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  choose rt hrt using fun c : P => IsAlgClosed.exists_pow_nat_eq c hq
  let h : (Fin n → Fin (p ^ e)) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun I L => rt (coeff (exponentOfFin I + p ^ e • L) f)
  have hbd : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (h I) := fun I => ⟨max 1 (Desingularization.NonarchimedeanAnalysis.supNorm f), fun L => by
    show ‖rt _‖ ≤ _
    by_contra hlt
    push_neg at hlt
    have h1 : 1 < ‖rt (coeff (exponentOfFin I + p ^ e • L) f)‖ := (le_max_left _ _).trans_lt hlt
    have h2 : ‖rt (coeff (exponentOfFin I + p ^ e • L) f)‖ ≤ ‖rt (coeff (exponentOfFin I + p ^ e • L) f)‖ ^ p ^ e :=
      le_self_pow₀ h1.le hq.ne'
    rw [← norm_pow, hrt] at h2
    exact absurd ((h2.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _)).trans (le_max_right 1 _)) (not_le.2 hlt)⟩
  refine ⟨h, hbd, ?_⟩
  ext K
  obtain ⟨J, L, rfl⟩ := exists_eq_exponentOfFin_add_smul hq K
  rw [coeff_sumMonomialMulPow_exponentOfFin_add]
  exact (hrt _).symm

end

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
