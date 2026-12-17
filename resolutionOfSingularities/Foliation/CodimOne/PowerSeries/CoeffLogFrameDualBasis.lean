import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.CodimOne.PowerSeries.FracDerivationLogFrame
import Foliation.CodimOne.PowerSeries.CoeffDerivationLogFrameCommute

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

section Eval

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K] {σ τ : Type w} [DecidableEq σ]

theorem baseFieldLogFrame_X (B : Finset σ) (cf : TranscendenceFrame k K τ) (a : σ ⊕ τ) (i : σ) :
    baseFieldLogFrame k K B cf a (X i) =
      Sum.elim (fun j => if j = i then (if j ∈ B then X j else 1) else 0) (fun _ => 0) a := by
  rcases a with j | s
  · rw [baseFieldLogFrame_inl, Derivation.coe_restrictScalars, logFrameDerivation_X]; rfl
  · rw [baseFieldLogFrame_inr, coeffwiseDerivation_X]; rfl

theorem baseFieldLogFrame_algebraMap (B : Finset σ) (cf : TranscendenceFrame k K τ) (a : σ ⊕ τ) (c : K) :
    baseFieldLogFrame k K B cf a (algebraMap K (MvPowerSeries σ K) c) =
      Sum.elim (fun _ => 0) (fun s => algebraMap K (MvPowerSeries σ K) (cf.dualDerivation s c)) a := by
  rcases a with j | s
  · rw [baseFieldLogFrame_inl, Derivation.coe_restrictScalars, Derivation.map_algebraMap]; rfl
  · rw [baseFieldLogFrame_inr]; exact coeffwiseDerivation_C (cf.dualDerivation s) c

theorem coeffFrame_dual (cf : TranscendenceFrame k K τ) [DecidableEq τ] (s r : τ) :
    cf.dualDerivation s (cf.transcendenceBasis r) = if s = r then 1 else 0 := by
  split_ifs with h
  · subst h; exact cf.dualDerivation_self s
  · exact cf.dualDerivation_of_ne s r h

theorem baseFieldMeromorphicLogFrame_algebraMap (B : Finset σ) (cf : TranscendenceFrame k K τ) (a : σ ⊕ τ) (f : MvPowerSeries σ K) :
    baseFieldMeromorphicLogFrame k K B cf a (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) f) =
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (baseFieldLogFrame k K B cf a f) :=
  fractionRingDerivation_algebraMap _ f

theorem piSingle_inl_apply_inl {R : Type*} [Zero R] [One R] [DecidableEq τ] (j i : σ) :
    (Pi.single (Sum.inl j) (1 : R) : σ ⊕ τ → R) (Sum.inl i) = (Pi.single j (1 : R) : σ → R) i := by
  classical
  by_cases h : i = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne (by simpa using h), Pi.single_eq_of_ne h]

theorem piSingle_inr_apply_inr {R : Type*} [Zero R] [One R] [DecidableEq τ] (s r : τ) :
    (Pi.single (Sum.inr s) (1 : R) : σ ⊕ τ → R) (Sum.inr r) = (Pi.single s (1 : R) : τ → R) r := by
  by_cases h : r = s
  · subst h; simp
  · rw [Pi.single_eq_of_ne (by simpa using h), Pi.single_eq_of_ne h]

end Eval

theorem absoluteLogFrameDualBasis : AbsoluteLogFrameDualBasis.{u, v, w} := by
  intro k _ K _ _ σ τ _ _ _ _ B cf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    funext b
    rcases a with j | s <;> rcases b with i | r
    · have h := congrFun (logFrameDualBasis K σ B j).1 i
      rw [piSingle_inl_apply_inl]
      exact h
    · show algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (baseFieldLogFrame k K B cf (Sum.inl j)
          (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis r))) = _
      rw [baseFieldLogFrame_algebraMap, Pi.single_eq_of_ne (by simp)]; simp
    · show baseFieldLogFrameCoordComponents k K B (baseFieldLogFrame k K B cf (Sum.inr s)) i = _
      unfold baseFieldLogFrameCoordComponents
      rw [baseFieldLogFrame_X, Pi.single_eq_of_ne (by simp)]
      simp
    · show algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (baseFieldLogFrame k K B cf (Sum.inr s)
          (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis r))) = _
      rw [baseFieldLogFrame_algebraMap, piSingle_inr_apply_inr]
      simp only [Sum.elim_inr, coeffFrame_dual]
      by_cases h : s = r
      · subst h; simp
      · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]; simp
  · intro j hj
    funext J
    unfold logDifferential ofCoeffs
    rw [baseFieldMeromorphicLogFrame_algebraMap]
    generalize J 0 = a
    rcases a with i | r
    · rw [baseFieldLogFrame_X, piSingle_inl_apply_inl]
      simp only [Sum.elim_inl]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos hj, Pi.single_eq_same, div_self (algebraMap_X_ne_zero i)]
      · rw [if_neg h, Pi.single_eq_of_ne h]; simp
    · rw [baseFieldLogFrame_X, Pi.single_eq_of_ne (by simp)]; simp
  · intro j hj
    funext J
    unfold differential ofCoeffs
    rw [baseFieldMeromorphicLogFrame_algebraMap]
    generalize J 0 = a
    rcases a with i | r
    · rw [baseFieldLogFrame_X, piSingle_inl_apply_inl]
      simp only [Sum.elim_inl]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_neg hj, Pi.single_eq_same, map_one]
      · rw [if_neg h, Pi.single_eq_of_ne h, map_zero]
    · rw [baseFieldLogFrame_X, Pi.single_eq_of_ne (by simp)]; simp
  · intro s
    funext J
    unfold differential ofCoeffs
    rw [baseFieldMeromorphicLogFrame_algebraMap]
    generalize J 0 = a
    rcases a with i | r
    · rw [baseFieldLogFrame_algebraMap, Pi.single_eq_of_ne (by simp)]; simp
    · rw [baseFieldLogFrame_algebraMap, piSingle_inr_apply_inr]
      simp only [Sum.elim_inr, coeffFrame_dual]
      by_cases h : r = s
      · subst h; simp
      · rw [if_neg h, Pi.single_eq_of_ne h]; simp

section DerFree

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K] {τ : Type w}

theorem derivation_eq_zero_of_map_transcendenceBasis [CharZero k] (cf : TranscendenceFrame k K τ) (d : Derivation k K K)
    (h : ∀ s, d (cf.transcendenceBasis s) = 0) : d = 0 := by
  set F := IntermediateField.adjoin k (Set.range cf.transcendenceBasis) with hF
  have hker : ∀ x ∈ F, d x = 0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact h s
    | algebraMap x => exact d.map_algebraMap x
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [d.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsAlgebraic F K := cf.isTranscendenceBasis.isAlgebraic_field
  haveI : Algebra.FormallyUnramified F K := Algebra.FormallyUnramified.of_isSeparable F K
  let dF : Derivation F K K :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun f a => by
        have hf : d (algebraMap F K f) = 0 := hker _ f.2
        rw [Algebra.smul_def, d.leibniz, hf, smul_zero, add_zero, RingHom.id_apply, smul_eq_mul,
          Algebra.smul_def]
      map_one_eq_zero' := d.map_one_eq_zero
      leibniz' := d.leibniz }
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have h1 : dF a = d a := rfl
  rw [← h1, ← dF.liftKaehlerDifferential_comp_D a, Subsingleton.elim (KaehlerDifferential.D F K a) 0, map_zero]

variable {σ : Type w} [Fintype σ]

noncomputable def coeffOfConstDerivation (E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (n : σ →₀ ℕ) :
    Derivation k K K where
  toFun a := coeff n (E (C a))
  map_add' a b := by rw [map_add, map_add, map_add]
  map_smul' r a := by
    show coeff n (E (C (r • a))) = r • coeff n (E (C a))
    have hCs : (C (r • a) : MvPowerSeries σ K) = r • C a := by
      rw [← algebraMap_smul K r (C a : MvPowerSeries σ K), Algebra.smul_def r a,
        Algebra.smul_def (algebraMap k K r) (C a : MvPowerSeries σ K), map_mul]; rfl
    rw [hCs, E.map_smul, ← algebraMap_smul K r (E (C a)), LinearMap.map_smul, algebraMap_smul]
  map_one_eq_zero' := by
    show coeff n (E (C 1)) = 0
    rw [map_one, E.map_one_eq_zero, map_zero]
  leibniz' a b := by
    show coeff n (E (C (a * b))) = a • coeff n (E (C b)) + b • coeff n (E (C a))
    rw [map_mul, E.leibniz, smul_eq_mul, smul_eq_mul, map_add, coeff_C_mul, coeff_C_mul, smul_eq_mul, smul_eq_mul]

theorem derivation_eq_zero_of_map_C_of_map_X (E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hC : ∀ a, E (C a) = 0) (hE : ∀ i, E (X i) = 0) : E = 0 := by
  have hpoly : ∀ p : MvPolynomial σ K, E (p : MvPowerSeries σ K) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, hC]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, E.leibniz, hp, hE, smul_zero, smul_zero, add_zero]
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  have hmem : ∀ N : ℕ, E f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
    intro N
    have h1 := derivationMapsPowSuccToPow k (MvPowerSeries σ K) E _ N _ (sub_truncTotal_mem_pow (N + 1) f)
    rwa [map_sub, hpoly, sub_zero] at h1
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have h2 : E f ∈ (⨅ i : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ i) := Ideal.mem_iInf.mpr hmem
  rw [this, Ideal.mem_bot] at h2
  exact h2

variable [DecidableEq σ] [Fintype τ]

theorem sum_smul_baseFieldLogFrame_empty_X (cf : TranscendenceFrame k K τ) (c : σ ⊕ τ → MvPowerSeries σ K) (i : σ) :
    (∑ a, c a • baseFieldLogFrame k K ∅ cf a) (X i) = c (Sum.inl i) := by
  classical
  rw [derivation_sum_apply, Fintype.sum_sum_type]
  simp only [Derivation.smul_apply, baseFieldLogFrame_X, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, MulZeroClass.mul_zero,
    Finset.sum_const_zero, add_zero, Finset.notMem_empty, if_false, mul_ite, _root_.mul_one]
  rw [Finset.sum_ite_eq']; simp

theorem sum_smul_baseFieldLogFrame_empty_basis (cf : TranscendenceFrame k K τ) (c : σ ⊕ τ → MvPowerSeries σ K) (r : τ) :
    (∑ a, c a • baseFieldLogFrame k K ∅ cf a) (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis r)) = c (Sum.inr r) := by
  classical
  rw [derivation_sum_apply, Fintype.sum_sum_type]
  simp only [Derivation.smul_apply, baseFieldLogFrame_algebraMap, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, MulZeroClass.mul_zero,
    Finset.sum_const_zero, zero_add, coeffFrame_dual]
  simp [apply_ite, Finset.sum_ite_eq']

end DerFree

theorem absoluteDerivationsFree : AbsoluteDerivationsFree.{u, v, w} := by
  intro k _ _ K _ _ σ τ _ _ _ cf E
  classical
  let c : σ ⊕ τ → MvPowerSeries σ K :=
    Sum.elim (fun j => E (X j)) fun s => E (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s))
  refine ⟨c, ?_, fun c' hc' => funext fun a => ?_⟩
  · set E' := E - ∑ a, c a • baseFieldLogFrame k K ∅ cf a with hE'
    have hX : ∀ i, E' (X i) = 0 := fun i => by
      rw [hE', Derivation.sub_apply, sum_smul_baseFieldLogFrame_empty_X]; exact sub_eq_zero.mpr rfl
    have ht : ∀ s, E' (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s)) = 0 := fun s => by
      rw [hE', Derivation.sub_apply, sum_smul_baseFieldLogFrame_empty_basis]; exact sub_eq_zero.mpr rfl
    have hC : ∀ a, E' (C a) = 0 := by
      intro a
      ext n
      have := derivation_eq_zero_of_map_transcendenceBasis cf (coeffOfConstDerivation E' n) (fun s => by
        show coeff n (E' (C (cf.transcendenceBasis s))) = 0
        rw [show (C (cf.transcendenceBasis s) : MvPowerSeries σ K) = algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s) from rfl, ht s,
          map_zero])
      have h2 := congrArg (fun d : Derivation k K K => d a) this
      rw [coeff_zero]
      exact h2
    exact sub_eq_zero.mp (derivation_eq_zero_of_map_C_of_map_X E' hC hX)
  · rcases a with j | s
    · show c' (Sum.inl j) = E (X j)
      rw [hc', sum_smul_baseFieldLogFrame_empty_X]
    · show c' (Sum.inr s) = E (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s))
      rw [hc', sum_smul_baseFieldLogFrame_empty_basis]

end Foliation.CodimOne.PowerSeries
