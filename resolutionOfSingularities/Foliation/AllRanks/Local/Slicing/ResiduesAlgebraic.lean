import Foliation.AllRanks.Local.Slicing.EnlargeHitResidues
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Curves.Local.Derivations Polynomial

section ResT

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

open Classical in

noncomputable def residueOrZero (z : Ω) : unitBallResidueField Ω :=
  if h : ‖z‖ ≤ 1 then residue (Algebra.normLeOneValuationSubring Ω) ⟨z, (Algebra.mem_normLeOneValuationSubring_iff z).2 h⟩ else 0

theorem residueOrZero_of_norm_le_one (z : Ω) (h : ‖z‖ ≤ 1) :
    residueOrZero z = residue (Algebra.normLeOneValuationSubring Ω) ⟨z, (Algebra.mem_normLeOneValuationSubring_iff z).2 h⟩ := by
  unfold residueOrZero; rw [dif_pos h]

theorem residueOrZero_coe (a : Algebra.normLeOneValuationSubring Ω) : residueOrZero (a : Ω) = residue (Algebra.normLeOneValuationSubring Ω) a := by
  rw [residueOrZero_of_norm_le_one _ (Algebra.norm_le_one_of_normLeOneValuationSubring a)]

theorem residueOrZero_eq_iff {z w : Ω} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : residueOrZero z = residueOrZero w ↔ ‖z - w‖ < 1 := by
  rw [residueOrZero_of_norm_le_one z hz, residueOrZero_of_norm_le_one w hw, residue_normLeOneValuationSubring_eq_iff]

end ResT

section KT

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

theorem isResidueAlgebraic_residueOrZero_of_mem_KT (C : RationalChart D) (hc : C.IsChart) (b : Ω) (hb : b ∈ D.residueField) (hb1 : ‖b‖ ≤ 1) :
    IsResidueAlgebraic C hc (residueOrZero b) := by
  classical
  obtain ⟨Q, hQ0, hQc, hQb⟩ := hc.residue_isAlgebraic b hb hb1
  have hl : Q ∈ lifts (algebraMap C.κ E) :=
    (lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hQc n⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := (mem_lifts Q).1 hl
  have hQ'0 : Q' ≠ 0 := by rintro rfl; exact hQ0 (by rw [← hQ', Polynomial.map_zero])
  refine ⟨Q', hQ'0, ?_⟩
  let e0O : C.κ →+* Algebra.normLeOneValuationSubring Ω := (epsToUnitBall C hc).comp (coeffFieldToSubringHom hc.isHenselizationAtOrigin.1)
  let bO : Algebra.normLeOneValuationSubring Ω := ⟨b, (Algebra.mem_normLeOneValuationSubring_iff b).2 hb1⟩
  have e1 : residueEval C hc = (residue (Algebra.normLeOneValuationSubring Ω)).comp e0O := rfl
  rw [residueOrZero_of_norm_le_one b hb1, e1, ← hom_eval₂, residue_eq_zero_iff, Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff]
  have e2 : ((Q'.eval₂ e0O bO : Algebra.normLeOneValuationSubring Ω) : Ω) = Q'.eval₂ ((Algebra.normLeOneValuationSubring Ω).subtype.comp e0O) b := by
    exact hom_eval₂ Q' e0O (Algebra.normLeOneValuationSubring Ω).subtype bO
  rw [e2, eval₂_eq_sum]
  have e3 : Q.sum (fun i q => C.epsExtended q * b ^ i) =
      Q'.sum (fun e a => ((Algebra.normLeOneValuationSubring Ω).subtype.comp e0O) a * b ^ e) := by
    rw [← hQ']
    unfold Polynomial.sum
    rw [support_map_of_injective _ (algebraMap C.κ E).injective]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_map]
    show C.epsExtended (algebraMap C.κ E (Q'.coeff n)) * b ^ n = ((Algebra.normLeOneValuationSubring Ω).subtype.comp e0O) (Q'.coeff n) * b ^ n
    congr 1
    unfold RationalChart.epsExtended
    exact dif_pos (hc.isHenselizationAtOrigin.1 _ (Q'.coeff n).2)
  rw [← e3]; exact hQb

theorem isResidueAlgebraic_iff_isAlgebraic (C : RationalChart D) (hc : C.IsChart) (β : unitBallResidueField Ω) :
    letI : Algebra C.κ (unitBallResidueField Ω) := (residueEval C hc).toAlgebra
    IsResidueAlgebraic C hc β ↔ IsAlgebraic C.κ β := by
  letI : Algebra C.κ (unitBallResidueField Ω) := (residueEval C hc).toAlgebra
  constructor
  · rintro ⟨Q, hQ0, hQ⟩; exact ⟨Q, hQ0, by rw [aeval_def]; exact hQ⟩
  · rintro ⟨Q, hQ0, hQ⟩; exact ⟨Q, hQ0, by rw [aeval_def] at hQ; exact hQ⟩

set_option maxHeartbeats 1000000 in
theorem isResidueAlgebraic_residueOrZero_of_mem_algCl (C : RationalChart D) (hc : C.IsChart) (a : Ω) (ha : a ∈ relAlgClosure D.residueField) (ha1 : ‖a‖ ≤ 1) :
    IsResidueAlgebraic C hc (residueOrZero a) := by
  classical
  letI : Algebra C.κ (unitBallResidueField Ω) := (residueEval C hc).toAlgebra
  have hint : IsIntegral D.residueField a := (mem_relAlgClosure_iff D.residueField a).mp ha
  set m := minpoly D.residueField a with hmdef
  set N := m.natDegree + 1
  let mc : ℕ → Ω := fun i => ((m.coeff i : D.residueField) : Ω)
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range N) (fun i => ‖mc i‖) ⟨0, by simp [N]⟩
  have hmon : mc m.natDegree = 1 := by
    simp only [mc]; rw [← Polynomial.leadingCoeff, (minpoly.monic hint).leadingCoeff]; rfl
  have hc1 : 1 ≤ ‖mc i0‖ := by
    have := hmax m.natDegree (by simp [N]); rwa [hmon, norm_one] at this
  have hc0 : mc i0 ≠ 0 := by intro h; rw [h, norm_zero] at hc1; linarith
  let q : ℕ → Ω := fun i => mc i / mc i0
  have hqT : ∀ i, q i ∈ D.residueField := fun i => div_mem (m.coeff i).2 (m.coeff i0).2
  have hq1 : ∀ i, ‖q i‖ ≤ 1 := by
    intro i
    simp only [q, norm_div]
    by_cases hi : i < N
    · rw [div_le_one (norm_pos_iff.mpr hc0)]; exact hmax i (Finset.mem_range.mpr hi)
    · have : m.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [mc, this]
  have hq0 : q i0 = 1 := div_self hc0
  have hsum : ∑ i ∈ Finset.range N, q i * a ^ i = 0 := by
    have e3 : ∑ i ∈ Finset.range N, q i * a ^ i = (∑ i ∈ Finset.range N, mc i * a ^ i) / mc i0 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [q]; ring
    have e4 : ∑ i ∈ Finset.range N, mc i * a ^ i = 0 := by
      have := minpoly.aeval D.residueField a
      rw [Polynomial.aeval_eq_sum_range] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
    rw [e3, e4, zero_div]

  let A := algebraicClosure C.κ (unitBallResidueField Ω)
  have hqA : ∀ i, residueOrZero (q i) ∈ A := fun i =>
    mem_algebraicClosure_iff.2 ((isResidueAlgebraic_iff_isAlgebraic C hc _).1 (isResidueAlgebraic_residueOrZero_of_mem_KT C hc (q i) (hqT i) (hq1 i)))
  let Pb : Polynomial A := ∑ i ∈ Finset.range N, Polynomial.C (⟨residueOrZero (q i), hqA i⟩ : A) * X ^ i
  have hPcoeff : Pb.coeff i0 = ⟨residueOrZero (q i0), hqA i0⟩ := by
    simp only [Pb, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i0 (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd hi0 h), if_pos rfl]
  have hP0 : Pb ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial A => ((p.coeff i0 : A) : unitBallResidueField Ω)) h
    simp only [hPcoeff, coeff_zero] at this
    rw [hq0, residueOrZero_of_norm_le_one 1 (by rw [norm_one])] at this
    have h1 : (⟨1, (Algebra.mem_normLeOneValuationSubring_iff (1 : Ω)).2 (by rw [norm_one])⟩ : Algebra.normLeOneValuationSubring Ω) = 1 := rfl
    rw [h1, _root_.map_one] at this
    exact one_ne_zero this
  have hroot : aeval (residueOrZero a) Pb = 0 := by
    simp only [Pb, _root_.map_sum, _root_.map_mul, aeval_C, _root_.map_pow, aeval_X]
    let aO : Algebra.normLeOneValuationSubring Ω := ⟨a, (Algebra.mem_normLeOneValuationSubring_iff a).2 ha1⟩
    let qO : ℕ → Algebra.normLeOneValuationSubring Ω := fun i => ⟨q i, (Algebra.mem_normLeOneValuationSubring_iff _).2 (hq1 i)⟩
    have hs : ∑ i ∈ Finset.range N, qO i * aO ^ i = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, ← hsum]
      push_cast
      rfl
    have e5 : ∀ i, (algebraMap A (unitBallResidueField Ω) ⟨residueOrZero (q i), hqA i⟩) = residue (Algebra.normLeOneValuationSubring Ω) (qO i) := fun i =>
      residueOrZero_of_norm_le_one (q i) (hq1 i)
    simp only [e5, residueOrZero_of_norm_le_one a ha1]
    rw [← _root_.map_zero (residue (Algebra.normLeOneValuationSubring Ω)), ← hs, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_mul, _root_.map_pow]
  have halg : IsAlgebraic A (residueOrZero a) := ⟨Pb, hP0, hroot⟩
  exact (isResidueAlgebraic_iff_isAlgebraic C hc _).2 (halg.restrictScalars C.κ)

end KT

end Foliation.AllRanks.Local.Slicing
