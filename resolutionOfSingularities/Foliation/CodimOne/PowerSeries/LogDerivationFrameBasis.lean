import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.CodimOne.PowerSeries.FracDerivationLogFrame
import Foliation.CodimOne.PowerSeries.CoeffDerivationLogFrameCommute
import Foliation.CodimOne.PowerSeries.CoeffLogFrameDualBasis

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

section CoeffDerLie

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A] {σ : Type w}

theorem coeffwiseDerivation_lie (D E : Derivation k A A) :
    coeffwiseDerivation (σ := σ) ⁅D, E⁆ = ⁅coeffwiseDerivation (σ := σ) D, coeffwiseDerivation (σ := σ) E⁆ := by
  refine Derivation.ext fun f => ?_
  ext n
  simp only [Derivation.commutator_apply, map_sub, coeff_coeffwiseDerivation]

end CoeffDerLie

section CoeffDerFrame

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K] {σ : Type w} [DecidableEq σ]

theorem coeffwiseDerivation_logFrameDerivation_lie_eq_zero (B : Finset σ) (D : Derivation k K K) (j : σ) :
    ⁅coeffwiseDerivation (σ := σ) D, (logFrameDerivation K B j).restrictScalars k⁆ = 0 := by
  refine Derivation.ext fun f => ?_
  rw [Derivation.commutator_apply, Derivation.zero_apply, Derivation.coe_restrictScalars, coeffwiseDerivation_logFrameDerivation,
    sub_self]

theorem meromorphicLogFrameDerivation_restrictScalars (B : Finset σ) (j : σ) :
    (meromorphicLogFrameDerivation K B j).restrictScalars k = fractionRingDerivation ((logFrameDerivation K B j).restrictScalars k) :=
  eq_fractionRingDerivation _ _ fun a => by
    change fractionRingDerivation (logFrameDerivation K B j) (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) a) =
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (logFrameDerivation K B j a)
    exact fractionRingDerivation_algebraMap _ a

end CoeffDerFrame

theorem coeffwiseDerivationProperties : CoeffwiseDerivationProperties.{u, v, w} := by
  refine ⟨fun k _ A _ _ σ D => ⟨fun f n => coeff_coeffwiseDerivation D f n, fun i => coeffwiseDerivation_X D i, fun a => coeffwiseDerivation_C D a,
    fun E => coeffwiseDerivation_lie D E⟩, ?_⟩
  intro k _ K _ _ σ _ B D j
  refine ⟨coeffwiseDerivation_logFrameDerivation_lie_eq_zero B D j, ?_⟩
  rw [meromorphicLogFrameDerivation_restrictScalars, ← fractionRingDerivation_lie, coeffwiseDerivation_logFrameDerivation_lie_eq_zero, fractionRingDerivation_zero]

theorem mem_logDerivations_iff {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] {ι : Type*} {x : ι → O}
    (V : Derivation k O O) : V ∈ logDerivations k O x ↔ ∀ i, V (x i) ∈ Ideal.span {x i} := Iff.rfl

theorem logDerivationsLieClosed : LogDerivationsLieClosed.{u, v, w} := by
  intro k _ O _ _ ι x V V' hV hV'
  rw [mem_logDerivations_iff] at hV hV' ⊢
  intro i
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hV i)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hV' i)
  rw [Derivation.commutator_apply, ← hb, V.leibniz, ← ha, V'.leibniz, ← hb]
  exact Ideal.mem_span_singleton'.mpr ⟨V b - V' a, by simp only [smul_eq_mul]; ring⟩

section Quot

variable {K : Type v} [Field K] {σ : Type w} [DecidableEq σ]

theorem mvPowerSeries_X_ne_zero (j : σ) : (X j : MvPowerSeries σ K) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single j 1)) h
  simp [coeff_X] at this

theorem boundaryFactor_ne_zero (B : Finset σ) (j : σ) :
    (if j ∈ B then X j else 1 : MvPowerSeries σ K) ≠ 0 := by
  split_ifs
  · exact mvPowerSeries_X_ne_zero j
  · exact one_ne_zero

theorem map_X_eq_mul_boundaryFactor_of_mem_logDerivations {k' : Type*} [Field k'] [Algebra k' (MvPowerSeries σ K)] (B : Finset σ)
    (D : Derivation k' (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : D ∈ logDerivations k' (MvPowerSeries σ K) fun i : B => (X (i : σ) : MvPowerSeries σ K)) (j : σ) :
    ∃ q : MvPowerSeries σ K, D (X j) = q * (if j ∈ B then X j else 1) := by
  by_cases hj : j ∈ B
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hD ⟨j, hj⟩)
    exact ⟨q, by rw [if_pos hj, hq]⟩
  · exact ⟨D (X j), by rw [if_neg hj, _root_.mul_one]⟩

theorem frameComponent_mem_of_mem_logDerivations {k' : Type*} [Field k'] [Algebra k' (MvPowerSeries σ K)] (B : Finset σ)
    (D : Derivation k' (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : D ∈ logDerivations k' (MvPowerSeries σ K) fun i : B => (X (i : σ) : MvPowerSeries σ K)) (j : σ) :
    (if j ∈ B then
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (D (X j)) / algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X j)
    else algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (D (X j))) ∈
      Set.range (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) := by
  obtain ⟨q, hq⟩ := map_X_eq_mul_boundaryFactor_of_mem_logDerivations B D hD j
  split_ifs with hj
  · refine ⟨q, ?_⟩
    rw [hq, if_pos hj, map_mul, mul_div_assoc, div_self (algebraMap_X_ne_zero j), _root_.mul_one]
  · exact ⟨D (X j), rfl⟩

end Quot

section KLin

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem sum_smul_logFrameDerivation_X (B : Finset σ) (c : σ → MvPowerSeries σ K) (i : σ) :
    (∑ j, c j • logFrameDerivation K B j) (X i) = c i * (if i ∈ B then X i else 1) := by
  classical
  rw [derivation_sum_apply]
  simp only [Derivation.smul_apply, logFrameDerivation_X, smul_eq_mul, mul_ite, MulZeroClass.mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem logFrameDerivation_mem_coeffFieldLogDerivations (B : Finset σ) (j : σ) : logFrameDerivation K B j ∈ coeffFieldLogDerivations K B := by
  rw [mem_logDerivations_iff]
  intro i
  rw [logFrameDerivation_X]
  split_ifs with h1 h2
  · subst h1; exact Ideal.mem_span_singleton_self _
  · exact absurd (h1 ▸ i.2) h2
  · exact Ideal.zero_mem _

end KLin

theorem logDerivationsFreeOnFrame : LogDerivationsFreeOnFrame.{u, v} := by
  intro K _ σ _ _ B
  refine ⟨logFrameDerivation_mem_coeffFieldLogDerivations B, fun D hD => ?_, fun D hD j => ?_⟩
  · choose q hq using map_X_eq_mul_boundaryFactor_of_mem_logDerivations B D hD
    refine ⟨q, ?_, fun c' hc' => funext fun j => ?_⟩
    · have := derivation_eq_zero_of_X (D - ∑ j, q j • logFrameDerivation K B j)
        (fun i => by rw [Derivation.sub_apply, sum_smul_logFrameDerivation_X, hq, sub_self])
      exact sub_eq_zero.mp this
    · have h1 := congrArg (fun E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) => E (X j)) hc'
      simp only [sum_smul_logFrameDerivation_X] at h1
      rw [hq j] at h1
      exact (mul_right_cancel₀ (boundaryFactor_ne_zero B j) h1).symm
  · exact frameComponent_mem_of_mem_logDerivations B D hD j

section KFrame

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K] {σ τ : Type w}

theorem derivation_eq_zero_of_map_X_of_map_basis [CharZero k] [Fintype σ] (cf : TranscendenceFrame k K τ)
    (E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hX : ∀ i, E (X i) = 0) (ht : ∀ s, E (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s)) = 0) : E = 0 := by
  have hC : ∀ a, E (C a) = 0 := by
    intro a
    ext n
    have := derivation_eq_zero_of_map_transcendenceBasis cf (coeffOfConstDerivation E n) (fun s => by
      show coeff n (E (C (cf.transcendenceBasis s))) = 0
      rw [show (C (cf.transcendenceBasis s) : MvPowerSeries σ K) = algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s) from rfl, ht s,
        map_zero])
    have h2 := congrArg (fun d : Derivation k K K => d a) this
    rw [coeff_zero]
    exact h2
  exact derivation_eq_zero_of_map_C_of_map_X E hC hX

variable [DecidableEq σ]

theorem sum_smul_baseFieldLogFrame_X [Fintype σ] [Fintype τ] (B : Finset σ) (cf : TranscendenceFrame k K τ)
    (c : σ ⊕ τ → MvPowerSeries σ K) (i : σ) :
    (∑ a, c a • baseFieldLogFrame k K B cf a) (X i) = c (Sum.inl i) * (if i ∈ B then X i else 1) := by
  classical
  rw [derivation_sum_apply, Fintype.sum_sum_type]
  simp only [Derivation.smul_apply, baseFieldLogFrame_X, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, MulZeroClass.mul_zero,
    Finset.sum_const_zero, add_zero, mul_ite]
  rw [Finset.sum_ite_eq']
  simp

theorem sum_smul_baseFieldLogFrame_basis [Fintype σ] [Fintype τ] (B : Finset σ) (cf : TranscendenceFrame k K τ)
    (c : σ ⊕ τ → MvPowerSeries σ K) (r : τ) :
    (∑ a, c a • baseFieldLogFrame k K B cf a) (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis r)) = c (Sum.inr r) := by
  classical
  rw [derivation_sum_apply, Fintype.sum_sum_type]
  simp only [Derivation.smul_apply, baseFieldLogFrame_algebraMap, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, MulZeroClass.mul_zero,
    Finset.sum_const_zero, zero_add, coeffFrame_dual]
  simp [apply_ite, Finset.sum_ite_eq']

theorem baseFieldLogFrame_mem_baseFieldLogDerivations (B : Finset σ) (cf : TranscendenceFrame k K τ) (a : σ ⊕ τ) :
    baseFieldLogFrame k K B cf a ∈ baseFieldLogDerivations k K B := by
  rw [mem_logDerivations_iff]
  intro i
  rw [baseFieldLogFrame_X]
  rcases a with j | s
  · simp only [Sum.elim_inl]
    split_ifs with h1 h2
    · subst h1; exact Ideal.mem_span_singleton_self _
    · exact absurd (h1 ▸ i.2) h2
    · exact Ideal.zero_mem _
  · exact Ideal.zero_mem _

end KFrame

theorem absoluteLogDerivationsFreeOnFrame : AbsoluteLogDerivationsFreeOnFrame.{u, v, w} := by
  intro k _ _ K _ _ σ τ _ _ _ B cf
  refine ⟨baseFieldLogFrame_mem_baseFieldLogDerivations B cf, fun D hD => ?_, fun D hD a => ?_⟩
  · choose q hq using map_X_eq_mul_boundaryFactor_of_mem_logDerivations B D hD
    let c : σ ⊕ τ → MvPowerSeries σ K :=
      Sum.elim q fun s => D (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s))
    refine ⟨c, ?_, fun c' hc' => funext fun a => ?_⟩
    · have := derivation_eq_zero_of_map_X_of_map_basis cf (D - ∑ a, c a • baseFieldLogFrame k K B cf a)
        (fun i => by rw [Derivation.sub_apply, sum_smul_baseFieldLogFrame_X, hq]; exact sub_self _)
        (fun s => by rw [Derivation.sub_apply, sum_smul_baseFieldLogFrame_basis]; exact sub_self _)
      exact sub_eq_zero.mp this
    · rcases a with j | s
      · have h1 := congrArg
          (fun E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K) => E (X j)) hc'
        simp only [sum_smul_baseFieldLogFrame_X] at h1
        rw [hq j] at h1
        exact (mul_right_cancel₀ (boundaryFactor_ne_zero B j) h1).symm
      · have h1 := congrArg (fun E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K) =>
          E (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s))) hc'
        simp only [sum_smul_baseFieldLogFrame_basis] at h1
        exact h1.symm
  · rcases a with j | s
    · exact frameComponent_mem_of_mem_logDerivations B D hD j
    · exact ⟨_, rfl⟩

end Foliation.CodimOne.PowerSeries
