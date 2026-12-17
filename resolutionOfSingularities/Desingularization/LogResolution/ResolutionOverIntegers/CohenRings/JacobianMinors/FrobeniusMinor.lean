import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.MemSqOfDerivatives
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.GaussPoints.FrobeniusLiftExpansion.FermatQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors.FermatQuotient Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [CharZero Λ] {p : ℕ} [hp : Fact p.Prime] {n N c : ℕ} {φ : Λ →+* Λ}
  {D : Fin n → Derivation ℤ Λ Λ}

theorem exists_pow_mul_sum_fermatQuotient_sub_mem (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) (Q : Ideal (MvPolynomial (Fin N) Λ)) [Q.IsPrime]
    (hpQ : (p : MvPolynomial (Fin N) Λ) ∈ Q) (G : Fin c → MvPolynomial (Fin N) Λ) (hGQ : ∀ k, G k ∈ Q)
    (hInd : IsIndependentAt Q G)
    (hMulMemSqOfDerivMem : ∀ f ∈ Q, (∀ i, derivativeRow D f i ∈ Q) → ∃ h ∉ Q, ∃ r, h * f - r * (p : MvPolynomial (Fin N) Λ) ∈ Q ^ 2)
    (l : Fin c → MvPolynomial (Fin N) Λ) (hl : ∀ i, ∑ k, l k * derivativeRow D (G k) i ∈ Q) :
    ∃ h ∉ Q, ∃ t, h ^ p * ∑ k, l k ^ p * fermatQuotient hF (G k) - t ^ p * (1 - (p : MvPolynomial (Fin N) Λ) ^ (p - 1)) ∈ Q ∧
      (t ∈ Q → ∀ k, l k ∈ Q) := by
  let f := ∑ k, l k * G k
  have hf : f ∈ Q := Q.sum_mem fun k _ => Q.mul_mem_left _ (hGQ k)
  have hd : ∀ i, derivativeRow D f i ∈ Q := by
    intro i
    rw [← derivativeRowDerivation_apply]
    simp only [f, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    refine Q.add_mem ?_ (Q.sum_mem fun k _ => by first | exact Q.mul_mem_left _ (hGQ k) | exact Q.mul_mem_right _ (hGQ k))
    simpa only [derivativeRowDerivation_apply] using hl i
  obtain ⟨h, hh, t, hq⟩ := hMulMemSqOfDerivMem f hf hd
  set q := h * f - t * (p : MvPolynomial (Fin N) Λ) with hqdef
  have hfe : h * f = t * p + q := by rw [hqdef]; ring
  refine ⟨h, hh, t, ?_, fun ht => hInd l h hh ?_⟩
  · have A1 := fermatQuotient_add_sub_sub_mem hF Q hpQ q (Q.mul_mem_left t hpQ)
    have A2 := fermatQuotient_mem_of_mem_sq hF Q hpQ hq
    have A3 := fermatQuotient_mul_natCast_sub_mem hF Q hpQ t
    have A4 := fermatQuotient_mul_sub_pow_mul_mem hF Q hpQ h hf
    have A5 := fermatQuotient_sum_mul_sub_sum_pow_mul_mem hF Q hpQ l G hGQ Finset.univ
    rw [hfe] at A4
    have := Q.add_mem (Q.add_mem (Q.add_mem (Q.add_mem (Q.mul_mem_left (-h ^ p) A5) (Q.neg_mem A4)) A1) A2) A3
    convert this using 1
    simp only [f]
    ring
  · show h * f ∈ Q ^ 2
    rw [hfe]
    refine Ideal.add_mem _ ?_ hq
    rw [pow_two]
    exact Ideal.mul_mem_mul ht hpQ

end

section

theorem exists_frobenius_minor_det_ne_zero {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {n c : ℕ}
    (a : Fin c → K) (B : Fin n → Fin c → K)
    (hT : ∀ x : Fin c → K, (∀ i, ∑ k, x k * B i k = 0) → ∃ τ : K, ∑ k, x k ^ p * a k = τ ^ p ∧ (τ = 0 → x = 0)) :
    ∃ sel : Fin c → Fin (n + 1),
      (Matrix.of fun a' k => Fin.cases (motive := fun _ => K) (a k) (fun i => B i k ^ p) (sel a')).det ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  let C := AlgebraicClosure K
  have : CharP C p := charP_of_injective_algebraMap (algebraMap K C).injective p
  let σ : K →+* C := algebraMap K C
  let r : C → C := fun z => (frobeniusEquiv C p).symm z
  have hr : ∀ z, r z ^ p = z := fun z => by
    rw [← frobenius_def]; exact frobenius_apply_frobeniusEquiv_symm C p z
  let D' : Matrix (Fin (n + 1)) (Fin c) C := fun j k =>
    Fin.cases (motive := fun _ => C) (r (σ (a k))) (fun i => σ (B i k)) j
  have hD' : ∀ s : Fin c → Fin (n + 1), (Matrix.of fun a' k => D' (s a') k).det = 0 := by
    intro s
    have h2 : (Matrix.of fun a' k => D' (s a') k).det ^ p =
        σ (Matrix.of fun a' k => Fin.cases (motive := fun _ => K) (a k) (fun i => B i k ^ p) (s a')).det := by
      rw [← frobenius_def, RingHom.map_det, RingHom.map_det]
      congr 1
      ext a' k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.comp_apply, frobenius_def]
      refine Fin.cases ?_ (fun i => ?_) (s a')
      · simp only [D', Fin.cases_zero]; exact hr _
      · simp only [D', Fin.cases_succ, map_pow]
    rw [hall s, map_zero] at h2
    exact pow_eq_zero_iff (hp.out.ne_zero) |>.1 h2
  obtain ⟨lam, hlam0, hlam⟩ := MinorsAndDehomogenization.exists_ne_zero_mulVec_eq_zero_of_minors_eq_zero D' hD'
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range lam)
  have hbfin : b.Finite := (Set.finite_range lam).subset hbsub
  have : Fintype b := hbfin.fintype
  have hrep : ∀ k, ∃ x : b → K, ∑ e, x e • (e : C) = lam k := by
    intro k
    have hk : lam k ∈ Submodule.span K (Set.range (Subtype.val : b → C)) := by
      rw [Subtype.range_coe, hbspan]; exact Submodule.subset_span ⟨k, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun K).1 hk
  choose x hx using hrep
  have hli := Fintype.linearIndependent_iff.1 hbli
  have hW : ∀ e : b, ∀ i, ∑ k, x k e * B i k = 0 := by
    intro e i
    have h0 := hlam i.succ
    have h3 : ∑ e', (∑ k, x k e' * B i k) • (e' : C) = 0 := by
      rw [← h0]
      simp only [D', Fin.cases_succ, ← hx, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    exact hli _ h3 e
  choose τ hτ hτ0 using fun e => hT (fun k => x k e) (hW e)
  have hsum : (∑ e, τ e • (e : C)) ^ p = (∑ k, D' 0 k * lam k) ^ p := by
    rw [sum_pow_char, sum_pow_char]
    simp only [D', Fin.cases_zero, mul_pow, hr, ← hx, sum_pow_char, Algebra.smul_def, ← map_pow]
    simp only [← hτ, map_sum, map_mul, map_pow, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hlam 0, zero_pow hp.out.ne_zero] at hsum
  have hτz : ∀ e, τ e = 0 := hli _ (pow_eq_zero_iff hp.out.ne_zero |>.1 hsum)
  apply hlam0
  funext k
  rw [Pi.zero_apply, ← hx k]
  refine Finset.sum_eq_zero fun e _ => ?_
  have := congrFun (hτ0 e (hτz e)) k
  simp only [Pi.zero_apply] at this
  rw [this, zero_smul]

end

section
variable (p : ℕ) [hp : Fact p.Prime]

theorem existsFrobeniusMinorNotMemOfPMem_of_memSqSupSpanPOfDerivativesMem (hMemSqSupSpanPOfDerivativesMem : MemSqSupSpanPOfDerivativesMem.{u} p) : ExistsFrobeniusMinorNotMemOfPMem.{u} p := by
  intro Λ κ0 _ _ _ _ red e m s0 t0 φ hBase D hD N c Q hQ hpQ G hGQ hInd dF hdF
  have : IsDomain Λ := hBase.isDomain
  have : CharZero Λ := hBase.charZero
  have hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x := fun x => by
    have := hBase.frob_lift x; rw [← dvd_neg, neg_sub]; exact this
  have hMemSqOfDerivMemQ := hMemSqSupSpanPOfDerivativesMem Λ κ0 red e m s0 t0 φ hBase D hD N Q hQ hpQ
  classical
  haveI := hQ
  let A := MvPolynomial (Fin N) Λ
  let P := Localization.AtPrime Q
  let kQ := IsLocalRing.ResidueField P
  let ι : A →+* kQ := (algebraMap P kQ).comp (algebraMap A P)
  have hι : ∀ f, ι f = 0 ↔ f ∈ Q := fun f => by
    show algebraMap P kQ (algebraMap A P f) = 0 ↔ _
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff P Q]
  have hdFe : ∀ k, dF k = fermatQuotient hF (G k) := fun k => eq_fermatQuotient_of_mul_eq hF (hdF k)
  have hιp : ι (p : A) = 0 := (hι _).2 hpQ
  have hp1 : p - 1 ≠ 0 := by have := hp.out.one_lt; omega
  have hden : ∀ x : Fin c → kQ, ∃ l : Fin c → A, ∃ B : A, B ∉ Q ∧ ∀ k, ι (l k) = x k * ι B := by
    intro x
    have hd1 : ∀ k, ∃ a b : A, b ∉ Q ∧ x k * ι b = ι a := by
      intro k
      obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (x k)
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
      refine ⟨a, b, b.2, ?_⟩
      rw [← hy]
      show IsLocalRing.residue P _ * IsLocalRing.residue P (algebraMap A P b) = IsLocalRing.residue P (algebraMap A P a)
      rw [← map_mul, IsLocalization.mk'_spec]
    choose a b hb hab using hd1
    refine ⟨fun k => a k * ∏ j ∈ Finset.univ.erase k, b j, ∏ k, b k, fun hBQ => ?_, fun k => ?_⟩
    · obtain ⟨k, -, hk⟩ := Ideal.IsPrime.prod_mem_iff.1 hBQ
      exact hb k hk
    · simp only [map_mul, map_prod]
      rw [← hab k, mul_assoc, Finset.mul_prod_erase Finset.univ (fun x => ι (b x)) (Finset.mem_univ k)]
  have hT : ∀ x : Fin c → kQ, (∀ i, ∑ k, x k * ι (derivativeRow D (G k) i) = 0) →
      ∃ τ : kQ, ∑ k, x k ^ p * ι (dF k) = τ ^ p ∧ (τ = 0 → x = 0) := by
    intro x hx
    obtain ⟨l, B, hB, hlB⟩ := hden x
    have hιB : ι B ≠ 0 := fun h0 => hB ((hι B).1 h0)
    have hl : ∀ i, ∑ k, l k * derivativeRow D (G k) i ∈ Q := by
      intro i
      rw [← hι, map_sum]
      simp only [map_mul, hlB]
      calc ∑ k, x k * ι B * ι (derivativeRow D (G k) i) = ι B * ∑ k, x k * ι (derivativeRow D (G k) i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hx i, mul_zero]
    obtain ⟨h, hh, t, hmem, ht⟩ := exists_pow_mul_sum_fermatQuotient_sub_mem hF Q hpQ G hGQ hInd hMemSqOfDerivMemQ l hl
    have hιh : ι h ≠ 0 := fun h0 => hh ((hι h).1 h0)
    refine ⟨ι t / (ι h * ι B), ?_, fun hτ => ?_⟩
    · have e := (hι _).2 hmem
      simp only [map_sub, map_mul, map_pow, map_sum, map_one, hιp, zero_pow hp1, sub_zero, mul_one, sub_eq_zero,
        hlB, ← hdFe] at e
      rw [div_pow, eq_div_iff (pow_ne_zero _ (mul_ne_zero hιh hιB)), ← e, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · have htQ : t ∈ Q := by
        rw [← hι]
        rcases div_eq_zero_iff.1 hτ with h0 | h0
        · exact h0
        · exact absurd h0 (mul_ne_zero hιh hιB)
      funext k
      have h1 : ι (l k) = 0 := (hι _).2 (ht htQ k)
      rw [hlB k] at h1
      exact (mul_eq_zero.1 h1).resolve_right hιB
  have : CharP kQ p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast ι]; exact hιp)
  obtain ⟨sel, hsel⟩ := exists_frobenius_minor_det_ne_zero (fun k => ι (dF k)) (fun i k => ι (derivativeRow D (G k) i)) hT
  refine ⟨sel, fun hmem => hsel ?_⟩
  have h1 : ι (frobeniusDerivativeMinor p D G dF sel) = 0 := (hι _).2 hmem
  have hM : ι.mapMatrix (Matrix.of fun a k => Fin.cases (motive := fun _ => MvPolynomial (Fin N) Λ) (dF k)
      (fun i => derivativeRow D (G k) i ^ p) (sel a)) =
      Matrix.of fun a' k => Fin.cases (motive := fun _ => kQ) (ι (dF k)) (fun i => ι (derivativeRow D (G k) i) ^ p) (sel a') := by
    ext a' k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun i => ?_) (sel a')
    · simp only [Fin.cases_zero]
    · simp only [Fin.cases_succ, map_pow]
  rw [frobeniusDerivativeMinor, RingHom.map_det, hM] at h1
  exact h1

theorem existsFrobeniusMinorNotMemOfPMem_of_fieldFormallySmoothOverZMod (hS : FieldFormallySmoothOverZMod.{u} p) (hPB : BaseModPHasPBasis.{u} p) : ExistsFrobeniusMinorNotMemOfPMem.{u} p :=
  existsFrobeniusMinorNotMemOfPMem_of_memSqSupSpanPOfDerivativesMem p (memSqSupSpanPOfDerivativesMem_of_kerCotangentToTensorInjective p (kerCotangentToTensorInjective_of_fieldFormallySmoothOverZMod p hS) hPB)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
