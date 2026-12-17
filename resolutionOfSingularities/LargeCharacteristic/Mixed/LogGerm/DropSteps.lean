import LargeCharacteristic.Mixed.LogGerm.DropDefs
import LargeCharacteristic.Mixed.LogGerm.DropFacts
import LargeCharacteristic.Mixed.LogGerm.DropMu
import LargeCharacteristic.Mixed.ExcellentFiniteType

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Steps

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

variable {p₀ d : ℕ} {g : Gauge (d + 2)} {u : Fin f → D} {w : Fin a → ℚ}

private theorem logDropNd2_level_of_equation {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
    (ω : Fin k → ℝ) (g : R) {M : ℕ} (c : ℕ → R)
    (hc : ∀ v : RealValuation R, (∀ h : R, 0 ≤ v h) → ∀ r : ℝ, 0 ≤ r →
      (∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) →
        ∀ l : ℕ, (((l : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (c l))
    (heq : g ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) = 0) :
    g ∈ valuativeLevel z ω 1 := by
  intro v _ h0 r hr hz
  have hcl := hc v h0 r hr hz
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have htk : t < 1 * r := by exact_mod_cast hlt
  have hsum : ((M * t : ℝ) : WithTop ℝ) < v (∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l)) := by
    refine v.map_lt_sum (WithTop.coe_ne_top) fun l hl => ?_
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
    rw [v.map_mul, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    refine lt_of_lt_of_le ?_ (add_le_add (hcl l) le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hlM' : (l : ℝ) ≤ M := by exact_mod_cast hlM
    push_cast [Nat.cast_sub hlM]
    nlinarith
  have hgm : v (g ^ M) = ((M * t : ℝ) : WithTop ℝ) := by
    rw [v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have e : g ^ M = -∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) := eq_neg_of_add_eq_zero_left heq
  rw [e, v.map_neg] at hgm
  rw [hgm] at hsum
  exact lt_irrefl _ hsum

private theorem logDropNd2_le_monomial {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
    (n : Fin k → ℕ) (v : RealValuation R) {r : ℝ}
    (hz : ∀ i, (((n i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) (β : Fin k → ℕ) (S : Finset (Fin k)) :
    (((∑ i ∈ S, (n i * β i : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (∏ i ∈ S, z i ^ β i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, v.map_mul, v.map_pow, add_mul,
      WithTop.coe_add]
    refine add_le_add ?_ ih
    have h1 : ((((n j * β j : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) =
        β j • (((n j : ℝ) * r : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    exact nsmul_le_nsmul_right (hz j) _

private theorem logDropNd2_le_monomialIdeal {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
    (n : Fin k → ℕ) (v : RealValuation R) (h0 : ∀ h : R, 0 ≤ v h) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, (((n i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) {K : ℕ} {c : R}
    (hc : c ∈ valuativeMonomialIdeal z n K) : (((K : ℝ) * r : ℝ) : WithTop ℝ) ≤ v c := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    refine le_trans ?_ (logDropNd2_le_monomial z n v hz β Finset.univ)
    refine WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right ?_ hr)
    exact_mod_cast hβ
  | zero => simp
  | add y y' _ _ hy hy' => exact le_trans (le_min hy hy') (v.map_add y y')
  | smul c y _ hy =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hy

private theorem logDropNd2_monomialIdeal_transfer {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {k : ℕ} (z : Fin k → R) (z' : Fin k → S) (t : S) (n : Fin k → ℕ)
    (hφ : ∀ i, φ (z i) = z' i * t ^ n i) {K : ℕ} {c : R}
    (hc : c ∈ valuativeMonomialIdeal z n K) :
    ∃ c' ∈ valuativeMonomialIdeal z' n K, φ c = c' * t ^ K := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    refine ⟨(∏ i, z' i ^ β i) * t ^ (∑ i, n i * β i - K),
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨β, hβ, rfl⟩), ?_⟩
    rw [map_prod]
    simp_rw [map_pow, hφ, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hβ]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨c1, hc1, e1⟩ := hy
    obtain ⟨c2, hc2, e2⟩ := hy'
    exact ⟨c1 + c2, add_mem hc1 hc2, by rw [map_add, e1, e2, add_mul]⟩
  | smul d y _ hy =>
    obtain ⟨c1, hc1, e1⟩ := hy
    exact ⟨φ d * c1, Ideal.mul_mem_left _ _ hc1, by rw [smul_eq_mul, map_mul, e1, mul_assoc]⟩

private theorem logDropNd2_monomial_mul_tau {R : Type*} [CommRing R] (k : ℕ) (y : R) :
    Laurent.monomial (fun _ => -(k : ℤ)) y * Laurent.tau (0 : Fin 1) ^ k =
      algebraMap R (Laurent R 1) y := by
  rw [Laurent.monomial, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply]
  congr 1
  funext i
  fin_cases i
  simp

private theorem logDropNd2_alg_X (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (i : Fin m) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (x i) =
      logVertexX x Y e N nY nE i * logVertexT x Y e N nY nE ^ N := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropNd2_monomial_mul_tau N (x i)).symm

private theorem logDropNd2_alg_Y (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin a) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (Y j) =
      logVertexY x Y e N nY nE j * logVertexT x Y e N nY nE ^ nY j := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropNd2_monomial_mul_tau (nY j) (Y j)).symm

private theorem logDropNd2_alg_E (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin s) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (e j) =
      logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ nE j := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropNd2_monomial_mul_tau (nE j) (e j)).symm

private theorem logDropNd2_T_pow_mul_eq_zero (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) {K : ℕ} {z : logVertexAlgebra x Y e N nY nE}
    (h : logVertexT x Y e N nY nE ^ K * z = 0) : z = 0 := by
  apply Subtype.ext
  have h1 := congrArg (fun y : logVertexAlgebra x Y e N nY nE =>
    Laurent.monomial (fun _ => -(K : ℤ)) (1 : D) * (y : Laurent D 1)) h
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero, mul_zero] at h1
  rw [← mul_assoc] at h1
  have h2 : Laurent.monomial (fun _ => -(K : ℤ)) (1 : D) *
      ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) : Laurent D 1) ^ K = 1 := by
    rw [show ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.tau 0 from rfl, logDropNd2_monomial_mul_tau, map_one]
  rw [h2, one_mul] at h1
  simpa using h1

private theorem logDropNd2_vertex_equation (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    (i : Fin m) : ∃ (M : ℕ) (c' : ℕ → logVertexAlgebra x Y e N nY nE),
      (∀ l, c' l ∈ valuativeMonomialIdeal
        (Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE)) (Fin.append nY nE)
          (l * N)) ∧
      logVertexX x Y e N nY nE i ^ M +
        ∑ l ∈ Finset.Icc 1 M, c' l * logVertexX x Y e N nY nE i ^ (M - l) = 0 := by
  have hN : 0 < N := hS.N_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hεn : ∀ j, ((logEpStar D e g g j : ℚ) : ℝ) = (nE j : ℝ) / N := fun j => by
    rw [hS.ep_eq j]; push_cast; ring
  have hwn : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by
    rw [hS.w_eq j]; push_cast; ring
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  set n : Fin (a + s) → ℕ := Fin.append nY nE with hn
  have hω : Fin.append (fun j => (w j : ℝ)) (fun j => ((logEpStar D e g g j : ℚ) : ℝ)) =
      (1 / (N : ℝ)) • fun k => ((n k : ℕ) : ℝ) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hn, hwn j]
      ring
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hn, hεn j]
      ring
  have hx := hS.mem.2 i
  rw [hω, valuativeLevel_smul_weights _ _ _ (by positivity), one_div_one_div] at hx
  obtain ⟨M, c, -, hc, heq⟩ := (valuativeLevel_iff_equation (Fin.append Y e) n N (x i)).1 hx
  have hφ : ∀ k, algebraMap D (logVertexAlgebra x Y e N nY nE) (Fin.append Y e k) =
      Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) k *
        logVertexT x Y e N nY nE ^ n k := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, hn]
      exact logDropNd2_alg_Y x Y e N nY nE j
    · simp only [Fin.append_right, hn]
      exact logDropNd2_alg_E x Y e N nY nE j
  choose c' hc'mem hc'eq using fun l =>
    logDropNd2_monomialIdeal_transfer (algebraMap D (logVertexAlgebra x Y e N nY nE)) _ _ _ n hφ
      (hc l)
  have hx' := logDropNd2_alg_X x Y e N nY nE i
  have key : logVertexT x Y e N nY nE ^ (N * M) * (logVertexX x Y e N nY nE i ^ M +
      ∑ l ∈ Finset.Icc 1 M, c' l * logVertexX x Y e N nY nE i ^ (M - l)) = 0 := by
    have h0 := congrArg (algebraMap D (logVertexAlgebra x Y e N nY nE)) heq
    rw [map_add, map_zero, map_pow, map_sum, hx'] at h0
    refine Eq.trans ?_ h0
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
      rw [map_mul, map_pow, hx', hc'eq l]
      obtain ⟨q, rfl⟩ : ∃ q, M = l + q := ⟨M - l, by omega⟩
      rw [Nat.add_sub_cancel_left]
      ring
  exact ⟨M, c', hc'mem, logDropNd2_T_pow_mul_eq_zero x Y e N nY nE key⟩

private theorem logDropNd2_level_map (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    {R : Type*} [CommRing R] (ψ : logVertexAlgebra x Y e N nY nE →+* R) {k : ℕ} (z : Fin k → R)
    (ω : Fin k → ℝ)
    (hz : ∀ v : RealValuation R, (∀ h : R, 0 ≤ v h) → ∀ r : ℝ, 0 ≤ r →
      (∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) →
        ∀ j, ((((Fin.append nY nE j : ℕ) : ℝ) * (r / N) : ℝ) : WithTop ℝ) ≤
          v (ψ (Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) j)))
    (i : Fin m) : ψ (logVertexX x Y e N nY nE i) ∈ valuativeLevel z ω 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  obtain ⟨M, c', hc'mem, heqP⟩ := logDropNd2_vertex_equation hS i
  have heqo := congrArg ψ heqP
  rw [map_add, map_zero, map_pow, map_sum] at heqo
  simp only [map_mul, map_pow] at heqo
  refine logDropNd2_level_of_equation _ _ _ (fun l => ψ (c' l)) ?_ heqo
  intro v h0 r hr hzv l
  have hcomap : ∀ y, (v.comap ψ) y = v (ψ y) := fun y => rfl
  have hb := logDropNd2_le_monomialIdeal _ _ (v.comap ψ)
    (fun h => by rw [hcomap]; exact h0 _) (div_nonneg hr hNr.le)
    (fun j => by rw [hcomap]; exact hz v h0 r hr hzv j) (hc'mem l)
  rw [hcomap] at hb
  refine le_trans (le_of_eq ?_) hb
  congr 1
  push_cast
  field_simp

private theorem logDropNd2_vertexIdeal_eq (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE) :
    logVertexIdeal x Y e N nY nE = Ideal.span (Set.range (logVertexX x Y e N nY nE) ∪
      Set.range (logVertexY x Y e N nY nE) ∪
      Set.range (fun k => algebraMap D (logVertexAlgebra x Y e N nY nE) (u k)) ∪
      insert (logVertexT x Y e N nY nE) (Set.range (logVertexE x Y e N nY nE))) := by
  apply le_antisymm
  · apply sup_le
    · rw [Ideal.map_le_iff_le_comap, ← hS.lift.1, Ideal.span_le]
      rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
      · rw [SetLike.mem_coe, Ideal.mem_comap, logDropNd2_alg_X]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
      · rw [SetLike.mem_coe, Ideal.mem_comap, logDropNd2_alg_Y]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
      · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
      · rw [SetLike.mem_coe, Ideal.mem_comap, logDropNd2_alg_E]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
    · rw [Ideal.span_le]
      rintro z (((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Ideal.subset_span (Or.inr (Set.mem_insert _ _))
      · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
      · exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
      · exact Ideal.subset_span (Or.inr (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  · rw [Ideal.span_le]
    rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | (rfl | ⟨j, rfl⟩))
    · exact Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
    · exact Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
    · refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
      rw [← hS.lift.1]
      exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
    · exact Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl))))
    · exact Ideal.mem_sup_right (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

theorem logDrop_lift (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2)) :
    IsLogGermLift (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g
      (logDropX x Y e N nY nE) (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) w := by
  have hdim := logDrop_ringKrullDim hS hG
  have hinv := logDrop_logInv1 hS hG
  set ψ : logVertexAlgebra x Y e N nY nE →+* logDropRing x Y e N nY nE :=
    (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
      (logDropRing x Y e N nY nE)).comp
      (algebraMap (logVertexAlgebra x Y e N nY nE)
        (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) with hψ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hwn : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by
    rw [hS.w_eq j]; push_cast; ring
  unfold IsLogGermLift
  refine ⟨?_, ?_, hS.lift.2.2.1, hS.lift.2.2.2.1.trans hinv.symm, fun i => ?_⟩
  · have hmax : maximalIdeal (logDropRing x Y e N nY nE) =
        (logVertexIdeal x Y e N nY nE).map ψ := by
      rw [AdicCompletion.maximalIdeal_eq_map, hψ, ← Ideal.map_map,
        Localization.AtPrime.map_eq_maximalIdeal]
    rw [hmax, congrArg (Ideal.map ψ) (logDropNd2_vertexIdeal_eq hS), Ideal.map_span]
    congr 1
    simp only [Set.image_union, Set.image_insert_eq, ← Set.range_comp]
    rw [logDropFamily, Fin.range_cons]
    rfl
  · rw [hdim, hS.lift.2.1]
    push_cast
    rw [add_assoc]
  · have hE : ∀ j, logStratumMk (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
        (ψ (logVertexE x Y e N nY nE j)) = 0 := by
      intro j
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.le_radical (Ideal.subset_span ⟨Fin.succ j, ?_⟩)
      rw [logDropFamily, Fin.cons_succ]
      rfl
    refine logDropNd2_level_map hS ((logStratumMk (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))).comp ψ) _ _ ?_ i
    intro v _ r _ hz k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · have h1 := hz j
      simp only [Fin.append_left] at h1 ⊢
      refine le_trans (le_of_eq ?_) h1
      congr 1
      rw [hwn j]
      field_simp
    · simp only [Fin.append_right, RingHom.comp_apply, hE j, v.map_zero]
      exact le_top

theorem logDrop_mem_logOmega (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2)) :
    (fun j => ((Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g)) j : ℝ)) ∈
      logOmega (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
        (logDropX x Y e N nY nE) (logDropY x Y e N nY nE) w := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hεn : ∀ j, ((logEpStar D e g g j : ℚ) : ℝ) = (nE j : ℝ) / N := fun j => by
    rw [hS.ep_eq j]; push_cast; ring
  have hwn : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by
    rw [hS.w_eq j]; push_cast; ring
  rw [logOmega, Set.mem_ofPred_eq]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · cases j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ]
      rw [hεn j]
      positivity
  refine logDropNd2_level_map hS ((algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
      (logDropRing x Y e N nY nE)).comp
      (algebraMap (logVertexAlgebra x Y e N nY nE)
        (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))) _ _ ?_ i
  intro v _ r _ hz k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have h1 := hz (Fin.castAdd (s + 1) j)
    simp only [Fin.append_left] at h1 ⊢
    refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [hwn j]
    field_simp
  · have h1 := hz (Fin.natAdd a (Fin.succ j))
    simp only [Fin.append_right, Fin.cons_succ] at h1 ⊢
    refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [hεn j]
    field_simp

theorem logDrop_logMu (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2)) :
    logMu (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) = logMu D e := by
  exact (logMu_eq_of_mem hG (Nat.succ_pos s)
    (dropMu_mem_logMuRanks hS hG (logDrop_lift hS hG) (logDrop_ringKrullDim hS hG))).symm
private theorem logDropNd2_psi_mono {Ng : ℕ} (g : Gauge Ng) {σ : Type*} [Fintype σ]
    {b c : σ → ℝ} (h : ∀ i, b i ≤ c i) : g.psi b ≤ g.psi c := by
  unfold Gauge.psi
  refine ciSup_mono (Set.finite_range _).bddAbove fun ι => ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (g.pos _).le

private theorem logDropNd2_psi_cons {Ng : ℕ} (g : Gauge Ng) {s : ℕ} (v : Fin s → ℝ)
    (hs : s + 1 ≤ Ng) : g.psi (Fin.cons (α := fun _ => ℝ) 0 v) = g.psi v := by
  have hne1 : Nonempty (Fin (s + 1) ↪ Fin Ng) := ⟨Fin.castLEEmb hs⟩
  have hne0 : Nonempty (Fin s ↪ Fin Ng) := ⟨Fin.castLEEmb (by omega)⟩
  apply le_antisymm
  · refine ciSup_le fun ι => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
    exact g.sum_le_psi v ((Fin.succEmb s).trans ι)
  · refine ciSup_le fun κ => ?_
    obtain ⟨k, hk⟩ : ∃ k : Fin Ng, k ∉ Set.range κ := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective κ := fun k => hall k
      have := Fintype.card_le_of_surjective κ hsurj
      simp only [Fintype.card_fin] at this
      omega
    let ι : Fin (s + 1) ↪ Fin Ng := ⟨Fin.cons k κ, Fin.cons_injective_iff.2 ⟨hk, κ.injective⟩⟩
    refine le_trans (le_of_eq ?_) (g.sum_le_psi _ ι)
    rw [Fin.sum_univ_succ]
    simp [ι]

theorem logDrop_psi_le (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2)) :
    ∀ ε ∈ logOmegaStar (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g,
      ENNReal.ofReal (g.psi fun j => ((Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g)) j : ℝ)) ≤
        ENNReal.ofReal (g.psi ε) := by
  intro ε hε
  obtain ⟨m'', a'', f'', x'', Y'', u'', w'', hL'', hεΩ⟩ := hε
  obtain ⟨x₁, Y₁, hset, hdom, hterm⟩ := logDrop_cone_bridge hS hG hL'' hεΩ
  obtain ⟨h, hh, hmove⟩ := logCompare_move g hset
  obtain ⟨F₀, hF₀, -⟩ := logCone_exists_system hset.toIsLogConeData
  have hNr : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  set εs : Fin s → ℝ := fun j => (nE j : ℝ) / N with hεsdef
  have hεs : (fun j => ((logEpStar D e g g j : ℚ) : ℝ)) = εs := by
    funext j
    rw [hS.ep_eq j]
    push_cast
    ring
  set ε' : Fin s → ℝ := fun j => ε j.succ with hε'def
  have hε'0 : ∀ j, 0 ≤ ε' j := fun j => hεΩ.1 j.succ
  have hεs0 : ∀ j, 0 ≤ εs j := fun j => by positivity
  set t : ℝ := min h 1 / 2 with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    have := min_le_right h 1
    rw [htdef]
    linarith
  have hth : t ≤ h := by
    have := min_le_left h 1
    have := (min_le_left h 1).trans_lt' (lt_min hh one_pos)
    rw [htdef]
    linarith [min_le_left h 1, lt_min hh one_pos]
  set εt : Fin s → ℝ := fun j => (1 - t) * εs j + t * ε' j with hεtdef
  have hεt : εt ∈ logOmega (e := e) x₁ Y₁ w := by
    refine hmove εt (fun j => ?_) (fun j => ?_) (fun j hj => ?_) F₀ hF₀ (fun i l hl1 hl2 => ?_)
    · have := hεs0 j
      have := hε'0 j
      simp only [hεtdef]
      nlinarith
    · have := hεs0 j
      have := hε'0 j
      simp only [hεtdef, hεsdef] at this ⊢
      nlinarith
    · have : 0 < εs j := by
        simp only [hεsdef]
        have : (0 : ℝ) < nE j := by exact_mod_cast hj
        positivity
      have := hε'0 j
      simp only [hεtdef]
      nlinarith
    · refine Submodule.span_mono ?_ (hterm F₀ hF₀ i l hl1 hl2)
      rintro P ⟨b, γ, h1, h2, rfl⟩
      refine ⟨b, γ, h1, ?_, rfl⟩
      have hsplit : ∑ j, (γ j : ℝ) * εt j =
          (1 - t) * ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) + t * ∑ j, (γ j : ℝ) * ε' j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hεtdef, hεsdef]
        ring
      rw [hsplit]
      simp only [hε'def] at h2 ⊢
      nlinarith
  have hεtstar : εt ∈ logOmegaStar D e g := ⟨m, a, f, x₁, Y₁, u, w, hset.lift, hεt⟩
  have hεt0 : 0 ≤ g.psi εt := g.psi_nonneg fun j => by
    have := hεs0 j
    have := hε'0 j
    simp only [hεtdef]
    nlinarith
  have hmin : g.psi εs ≤ g.psi εt := by
    by_cases hex : ∃ ε₀ : Fin s → ℚ, (fun j => (ε₀ j : ℝ)) ∈ logOmegaStar D e g ∧
        ENNReal.ofReal (g.psi fun j => (ε₀ j : ℝ)) = logInv2 D e g g
    · have hes : logEpStar D e g g = hex.choose := by rw [logEpStar, dif_pos hex]
      have h2 := hex.choose_spec.2
      rw [← hes, hεs] at h2
      have h3 : logInv2 D e g g ≤ ENNReal.ofReal (g.psi εt) := by
        unfold logInv2
        exact iInf₂_le εt hεtstar
      rw [← h2] at h3
      exact (ENNReal.ofReal_le_ofReal_iff hεt0).1 h3
    · have hes : logEpStar D e g g = 0 := by rw [logEpStar, dif_neg hex]
      have h0 : εs = 0 := by
        rw [← hεs, hes]
        funext j
        simp
      rw [h0, g.psi_zero]
      exact hεt0
  have hconv : g.psi εt ≤ (1 - t) * g.psi εs + t * g.psi ε' := by
    have := (g.psi_convexOn (σ := Fin s)).2 (Set.mem_univ εs) (Set.mem_univ ε')
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    have he : (1 - t) • εs + t • ε' = εt := by
      funext j
      simp [hεtdef]
    rw [he] at this
    simpa [smul_eq_mul] using this
  have hψ' : g.psi εs ≤ g.psi ε' := by nlinarith
  have hsd : s + 1 ≤ d + 2 := by
    have h1 := hS.dim_le
    rw [hS.lift.2.1] at h1
    have h2 : a + f + s ≤ d := by exact_mod_cast h1
    omega
  have hcons : (fun j => ((Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g)) j : ℝ)) =
      Fin.cons (α := fun _ => ℝ) 0 εs := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ]
      exact congrFun hεs j
  rw [hcons, logDropNd2_psi_cons g εs hsd]
  apply ENNReal.ofReal_le_ofReal
  calc g.psi εs ≤ g.psi ε' := hψ'
    _ = g.psi (Fin.cons (α := fun _ => ℝ) 0 ε') := (logDropNd2_psi_cons g ε' hsd).symm
    _ ≤ g.psi ε := logDropNd2_psi_mono g fun j => by
      cases j using Fin.cases with
      | zero => simpa using hεΩ.1 0
      | succ j => simp [hε'def]

private theorem logDropGerm_psi_cons {Ng : ℕ} (g : Gauge Ng) {s : ℕ} (v : Fin s → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : s + 1 ≤ Ng) :
    g.psi (Fin.cons (α := fun _ => ℝ) 0 v) = g.psi v := by
  let E : Fin (s + 1) ≃ Fin s ⊕ PUnit.{1} :=
    (finSuccEquiv s).trans (Equiv.optionEquivSumPUnit (Fin s))
  have hcomp : (Sum.elim v (0 : PUnit.{1} → ℝ)) ∘ E = Fin.cons (α := fun _ => ℝ) 0 v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [E]
    · simp [E]
  rw [← hcomp, g.psi_comp_equiv E, g.psi_sum_elim_zero hv (by simpa using hs)]

private theorem logDropGerm_card_le {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ d : ℕ} (hD : IsLogGerm D e p₀ N₀) (hdim : ringKrullDim D ≤ (d : WithBot ℕ∞)) :
    s ≤ d := by
  have hle : Ideal.span (Set.range e) ≤ maximalIdeal D :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hD.mem_maximalIdeal j)
  have : Nontrivial (D ⧸ Ideal.span (Set.range e)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hle)
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (D ⧸ Ideal.span (Set.range e)) :=
    ringKrullDim_nonneg_of_nontrivial
  have h1 : (s : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
    calc (s : WithBot ℕ∞) ≤ ringKrullDim (D ⧸ Ideal.span (Set.range e)) + s :=
          le_add_of_nonneg_left h0
      _ = ringKrullDim D := hD.dim_quotient
      _ ≤ d := hdim
  exact_mod_cast h1

theorem logDrop_germ (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2)) :
    IsLogGerm (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2) ∧
      logMu (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) = logMu D e ∧
      logVal (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g g = logVal D e g g ∧
      logEpStar (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g g =
        Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g) ∧
      logPStar (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g g =
        Ideal.span (Set.range (logDropX x Y e N nY nE) ∪ Set.range (logDropY x Y e N nY nE) ∪
          {z | ∃ j, 0 < nE j ∧ z = logDropMk x Y e N nY nE (logVertexE x Y e N nY nE j)}) := by
  have hμ := logDrop_logMu hS hG
  have hL' := logDrop_lift hS hG
  have hmem := logDrop_mem_logOmega hS hG
  have hle := logDrop_psi_le hS hG
  have hgD : g.Good (ringChar (ResidueField D)) := hS.good _ hS.germ.le_residueChar
  have hgo : g.Good (ringChar (ResidueField (logDropRing x Y e N nY nE))) :=
    hS.good _ hG.le_residueChar
  have hs : s + 1 ≤ d + 2 := by
    have := logDropGerm_card_le hS.germ hS.dim_le
    omega
  have hεnn : ∀ j, 0 ≤ (logEpStar D e g g j : ℝ) := hS.mem.1
  have hψ : g.psi (fun j => ((Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g) :
      Fin (s + 1) → ℚ) j : ℝ)) = g.psi (fun j => (logEpStar D e g g j : ℝ)) := by
    have hR : (fun j => ((Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g) : Fin (s + 1) → ℚ) j : ℝ))
        = Fin.cons (α := fun _ => ℝ) 0 (fun j => (logEpStar D e g g j : ℝ)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [hR]
    exact logDropGerm_psi_cons g _ hεnn hs
  have hstar : (fun j => ((Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g) :
      Fin (s + 1) → ℚ) j : ℝ)) ∈ logOmegaStar (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g :=
    ⟨m, a, f, _, _, _, w, hL', hmem⟩
  have hinv2 : logInv2 (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g g =
      ENNReal.ofReal (g.psi fun j => ((Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g) :
        Fin (s + 1) → ℚ) j : ℝ)) := by
    apply le_antisymm
    · exact iInf₂_le _ hstar
    · exact le_iInf₂ fun ε hε => hle ε hε
  obtain ⟨-, hD2, -⟩ := logEpStar_spec g hgD hS.germ
  obtain ⟨-, -, hO3⟩ := logEpStar_spec g hgo hG
  have hεo : logEpStar (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g g =
      Fin.cons (α := fun _ => ℚ) 0 (logEpStar D e g g) := by
    have h := hO3 _ hstar hinv2.symm
    funext j
    have := congrFun h j
    exact_mod_cast this.symm
  refine ⟨hG, hμ, ?_, hεo, ?_⟩
  · unfold logVal
    have h1 : logInv1 (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g = logInv1 D e g :=
      hL'.2.2.2.1.symm.trans hS.lift.2.2.2.1
    have h2 : logInv2 (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g g = logInv2 D e g g := by
      rw [hinv2, hψ, hD2]
    rw [h1, h2]
  · obtain ⟨-, hP⟩ := logDIdeal_eq g hgo hG hL' (by rw [hεo]; exact hmem)
    rw [hP, hεo]
    congr 1
    congr 1
    ext z
    constructor
    · rintro ⟨j, hj, rfl⟩
      revert hj
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hj
        simp at hj
      · intro hj
        refine ⟨j, ?_, ?_⟩
        · have h := hj
          simp only [Fin.cons_succ] at h
          rw [hS.ep_eq j] at h
          have hN : (0 : ℚ) < N := by exact_mod_cast hS.N_pos
          exact_mod_cast (div_pos_iff_of_pos_right hN).mp h
        · simp [logDropFamily, logDropMk]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j.succ, ?_, ?_⟩
      · simp only [Fin.cons_succ]
        rw [hS.ep_eq j]
        have hN : (0 : ℚ) < N := by exact_mod_cast hS.N_pos
        exact div_pos (by exact_mod_cast hj) hN
      · simp [logDropFamily, logDropMk]

end Steps

section AdicEquiv

private theorem logDropNd1_factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hle : m ≤ n) (z : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n z) = AdicCompletion.evalₐ I m z := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I R z
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h1 := SModEq.sub_mem.1 (c.2 hle)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h1
  rw [← neg_sub]
  exact neg_mem h1

variable {R S : Type u} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S) (φ : R →+* S)
  (hle : ∀ n, I ^ n ≤ (J ^ n).comap φ)

private theorem logDropNd1_quot_factor {m n : ℕ} (hmn : m ≤ n) (q : R ⧸ I ^ n) :
    Ideal.quotientMap (J ^ m) φ (hle m) (Ideal.Quotient.factorPow I hmn q) =
      Ideal.Quotient.factorPow J hmn (Ideal.quotientMap (J ^ n) φ (hle n) q) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

private theorem logDropNd1_fwd_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp
        ((Ideal.quotientMap (J ^ n) φ (hle n)).comp (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (J ^ m) φ (hle m)).comp (AdicCompletion.evalₐ I m).toRingHom := by
  refine RingHom.ext fun z => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← logDropNd1_quot_factor I J φ hle hmn, logDropNd1_factorPow_evalₐ]

private def logDropNd1_fwd : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J
    (fun n => (Ideal.quotientMap (J ^ n) φ (hle n)).comp (AdicCompletion.evalₐ I n).toRingHom)
    (logDropNd1_fwd_compat I J φ hle)

private theorem logDropNd1_evalₐ_fwd (n : ℕ) (z : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (logDropNd1_fwd I J φ hle z) =
      Ideal.quotientMap (J ^ n) φ (hle n) (AdicCompletion.evalₐ I n z) :=
  AdicCompletion.evalₐ_liftRingHom _ _ (logDropNd1_fwd_compat I J φ hle) n z

private theorem logDropNd1_bwd_compat
    (hbij : ∀ n, Function.Bijective (Ideal.quotientMap (J ^ n) φ (hle n))) {m n : ℕ}
    (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow I hmn).comp
        ((RingEquiv.ofBijective _ (hbij n)).symm.toRingHom.comp
          (AdicCompletion.evalₐ J n).toRingHom) =
      (RingEquiv.ofBijective _ (hbij m)).symm.toRingHom.comp
          (AdicCompletion.evalₐ J m).toRingHom := by
      refine RingHom.ext fun z => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.toRingHom_eq_coe]
      apply (hbij m).1
      rw [logDropNd1_quot_factor I J φ hle hmn]
      have h1 := (RingEquiv.ofBijective _ (hbij n)).apply_symm_apply (AdicCompletion.evalₐ J n z)
      have h2 := (RingEquiv.ofBijective _ (hbij m)).apply_symm_apply (AdicCompletion.evalₐ J m z)
      rw [RingEquiv.ofBijective_apply] at h1 h2
      rw [h1, h2, logDropNd1_factorPow_evalₐ]

private def logDropNd1_bwd
    (hbij : ∀ n, Function.Bijective (Ideal.quotientMap (J ^ n) φ (hle n))) :
    AdicCompletion J S →+* AdicCompletion I R :=
  AdicCompletion.liftRingHom I
    (fun n => (RingEquiv.ofBijective _ (hbij n)).symm.toRingHom.comp
      (AdicCompletion.evalₐ J n).toRingHom)
    (logDropNd1_bwd_compat I J φ hle hbij)

private theorem logDropNd1_evalₐ_bwd
    (hbij : ∀ n, Function.Bijective (Ideal.quotientMap (J ^ n) φ (hle n))) (n : ℕ)
    (z : AdicCompletion J S) :
    Ideal.quotientMap (J ^ n) φ (hle n)
      (AdicCompletion.evalₐ I n (logDropNd1_bwd I J φ hle hbij z)) = AdicCompletion.evalₐ J n z := by
  rw [logDropNd1_bwd, AdicCompletion.evalₐ_liftRingHom _ _ (logDropNd1_bwd_compat I J φ hle hbij)]
  have h1 := (RingEquiv.ofBijective _ (hbij n)).apply_symm_apply (AdicCompletion.evalₐ J n z)
  rw [RingEquiv.ofBijective_apply] at h1
  exact h1

private theorem logDropNd1_adicEquiv
    (hbij : ∀ n, Function.Bijective (Ideal.quotientMap (J ^ n) φ (hle n))) :
    ∃ Φ : AdicCompletion I R ≃+* AdicCompletion J S,
      ∀ r, Φ (algebraMap R _ r) = algebraMap S _ (φ r) := by
  refine ⟨RingEquiv.ofRingHom (logDropNd1_fwd I J φ hle) (logDropNd1_bwd I J φ hle hbij) ?_ ?_,
    fun r => ?_⟩
  · refine RingHom.ext fun z => AdicCompletion.ext_evalₐ fun n => ?_
    rw [RingHom.comp_apply, logDropNd1_evalₐ_fwd, logDropNd1_evalₐ_bwd, RingHom.id_apply]
  · refine RingHom.ext fun z => AdicCompletion.ext_evalₐ fun n => ?_
    apply (hbij n).1
    rw [RingHom.comp_apply, logDropNd1_evalₐ_bwd, logDropNd1_evalₐ_fwd, RingHom.id_apply]
  · refine AdicCompletion.ext_evalₐ fun n => ?_
    show AdicCompletion.evalₐ J n (logDropNd1_fwd I J φ hle _) = _
    rw [logDropNd1_evalₐ_fwd, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of]

end AdicEquiv

section Local

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (p : Ideal R) (q : Ideal S)
  [p.IsMaximal] [q.IsMaximal] (hp : p = q.comap f)

private theorem logDropNd1_loc_le (n : ℕ) :
    maximalIdeal (Localization.AtPrime p) ^ n ≤
      (maximalIdeal (Localization.AtPrime q) ^ n).comap (Localization.localRingHom p q f hp) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun z hz => ?_) n
  exact (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
    (IsLocalRing.mem_maximalIdeal _).1 hz (hu.of_map _)

private theorem logDropNd1_loc_bij (hcomap : ∀ n, (q ^ n).comap f = p ^ n)
    (hsurj : ∀ n, Function.Surjective ((Ideal.Quotient.mk (q ^ n)).comp f)) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap _ (Localization.localRingHom p q f hp)
      (logDropNd1_loc_le f p q hp n)) := by
  let ER := IsLocalization.AtPrime.equivQuotMaximalIdealPow p (Localization.AtPrime p) n
  let ES := IsLocalization.AtPrime.equivQuotMaximalIdealPow q (Localization.AtPrime q) n
  let ψ := Ideal.quotientMap (q ^ n) f (le_of_eq (hcomap n).symm)
  have hψi : Function.Injective ψ := Ideal.quotientMap_injective' (le_of_eq (hcomap n))
  have hψs : Function.Surjective ψ := by
    intro w
    obtain ⟨r, hr⟩ := hsurj n w
    exact ⟨Ideal.Quotient.mk _ r, by rw [Ideal.quotientMap_mk]; exact hr⟩
  have hsq : ∀ z, Ideal.quotientMap _ (Localization.localRingHom p q f hp)
      (logDropNd1_loc_le f p q hp n) (ER z) = ES (ψ z) := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [ER, ES, ψ, IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,
      Ideal.quotientMap_mk, Localization.localRingHom_to_map]
  have hfun : ⇑(Ideal.quotientMap _ (Localization.localRingHom p q f hp)
      (logDropNd1_loc_le f p q hp n)) = ES ∘ ψ ∘ ER.symm := by
    funext w
    rw [Function.comp_apply, Function.comp_apply, ← hsq, AlgEquiv.apply_symm_apply]
  rw [hfun]
  exact ES.bijective.comp (⟨hψi, hψs⟩ : Function.Bijective ψ) |>.comp ER.symm.bijective

end Local

section Vertex

open scoped TensorProduct

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {s m a : ℕ}
  (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logDropNd1_map_mem (z : logVertexAlgebra x Y e N nY nE) :
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (logCompletion O)) (z : Laurent O 1) ∈
      logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE := by
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    apply Algebra.subset_adjoin
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      left; left; left
      simp [Laurent.tau, Laurent.monomial]
    · left; left; right
      exact ⟨i, by simp [Laurent.monomial]⟩
    · left; right
      exact ⟨j, by simp [Laurent.monomial]⟩
    · right
      exact ⟨j, by simp [Laurent.monomial]⟩
  | algebraMap r =>
    have hr : AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (logCompletion O))
        (algebraMap O (Laurent O 1) r) = algebraMap (logCompletion O) (Laurent (logCompletion O) 1)
          (algebraMap O (logCompletion O) r) := by
      simp [AddMonoidAlgebra.coe_algebraMap]
    rw [hr]
    exact Subalgebra.algebraMap_mem _ _
  | add p q _ _ hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul p q _ _ hp hq =>
    rw [map_mul]
    exact mul_mem hp hq

private def logDropNd1_iota : logVertexAlgebra x Y e N nY nE →+* logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE :=
  ((AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (logCompletion O))).comp
    (logVertexAlgebra x Y e N nY nE).val.toRingHom).codRestrict _
      fun z => logDropNd1_map_mem x Y e N nY nE z

private theorem logDropNd1_iota_coe (z : logVertexAlgebra x Y e N nY nE) :
    ((logDropNd1_iota x Y e N nY nE z : logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) : Laurent (logCompletion O) 1) =
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (logCompletion O)) (z : Laurent O 1) :=
  rfl

private theorem logDropNd1_iota_T :
    logDropNd1_iota x Y e N nY nE (logVertexT x Y e N nY nE) = logVertexT _ _ _ N nY nE := by
  apply Subtype.ext
  simp [logDropNd1_iota_coe, logVertexT, Laurent.tau, Laurent.monomial]

private theorem logDropNd1_iota_X (i : Fin m) :
    logDropNd1_iota x Y e N nY nE (logVertexX x Y e N nY nE i) = logVertexX _ _ _ N nY nE i := by
  apply Subtype.ext
  simp [logDropNd1_iota_coe, logVertexX, Laurent.monomial]

private theorem logDropNd1_iota_Y (j : Fin a) :
    logDropNd1_iota x Y e N nY nE (logVertexY x Y e N nY nE j) = logVertexY _ _ _ N nY nE j := by
  apply Subtype.ext
  simp [logDropNd1_iota_coe, logVertexY, Laurent.monomial]

private theorem logDropNd1_iota_E (j : Fin s) :
    logDropNd1_iota x Y e N nY nE (logVertexE x Y e N nY nE j) = logVertexE _ _ _ N nY nE j := by
  apply Subtype.ext
  simp [logDropNd1_iota_coe, logVertexE, Laurent.monomial]

private theorem logDropNd1_iota_alg (c : O) :
    logDropNd1_iota x Y e N nY nE (algebraMap O _ c) =
      algebraMap (logCompletion O) _ (algebraMap O (logCompletion O) c) := by
  apply Subtype.ext
  simp [logDropNd1_iota_coe, AddMonoidAlgebra.coe_algebraMap]

private theorem logDropNd1_map_ideal :
    (logVertexIdeal x Y e N nY nE).map (logDropNd1_iota x Y e N nY nE) = logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE := by
  have h0 : (logDropNd1_iota x Y e N nY nE).comp (algebraMap O (logVertexAlgebra x Y e N nY nE)) =
      (algebraMap (logCompletion O) (logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE)).comp (algebraMap O (logCompletion O)) :=
    RingHom.ext fun c => logDropNd1_iota_alg x Y e N nY nE c
  have h2 : (logDropNd1_iota x Y e N nY nE) ∘ (logVertexX x Y e N nY nE) = logVertexX _ _ _ N nY nE :=
    funext fun i => logDropNd1_iota_X x Y e N nY nE i
  have h3 : (logDropNd1_iota x Y e N nY nE) ∘ (logVertexY x Y e N nY nE) = logVertexY _ _ _ N nY nE :=
    funext fun j => logDropNd1_iota_Y x Y e N nY nE j
  have h4 : (logDropNd1_iota x Y e N nY nE) ∘ (logVertexE x Y e N nY nE) = logVertexE _ _ _ N nY nE :=
    funext fun j => logDropNd1_iota_E x Y e N nY nE j
  rw [logVertexIdeal, logVertexIdeal, Ideal.map_sup, Ideal.map_map, h0, ← Ideal.map_map,
    ← AdicCompletion.maximalIdeal_eq_map, Ideal.map_span, Set.image_union, Set.image_union,
    Set.image_union, Set.image_singleton, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    h2, h3, h4, logDropNd1_iota_T]

private def logDropNd1_tensorMap :
    logCompletion O ⊗[O] logVertexAlgebra x Y e N nY nE →ₐ[O] Laurent (logCompletion O) 1 :=
  ((AddMonoidAlgebra.scalarTensorEquiv O (logCompletion O) (M := Fin 1 → ℤ)).toAlgHom.restrictScalars
    O).comp (Algebra.TensorProduct.map (AlgHom.id O (logCompletion O))
      (logVertexAlgebra x Y e N nY nE).val)

private theorem logDropNd1_tensorMap_tmul (c : logCompletion O) (z : logVertexAlgebra x Y e N nY nE) :
    logDropNd1_tensorMap x Y e N nY nE (c ⊗ₜ z) =
      c • ((logDropNd1_iota x Y e N nY nE z : logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) : Laurent (logCompletion O) 1) := by
  rw [logDropNd1_iota_coe]
  simp only [logDropNd1_tensorMap, AlgHom.coe_comp, Function.comp_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.coe_restrictScalars']
  exact (AddMonoidAlgebra.scalarTensorEquiv_tmul (R := O) (A := logCompletion O) (M := Fin 1 → ℤ) c
    ((logVertexAlgebra x Y e N nY nE).val z)).trans rfl

private theorem logDropNd1_tensorMap_injective :
    Function.Injective (logDropNd1_tensorMap x Y e N nY nE) := by
  have hlin : (Algebra.TensorProduct.map (AlgHom.id O (logCompletion O))
      (logVertexAlgebra x Y e N nY nE).val).toLinearMap =
      LinearMap.lTensor (logCompletion O) (logVertexAlgebra x Y e N nY nE).val.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have h1 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id O (logCompletion O))
      (logVertexAlgebra x Y e N nY nE).val) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := logCompletion O)
      (logVertexAlgebra x Y e N nY nE).val.toLinearMap Subtype.val_injective
    rw [← hlin] at h
    exact h
  exact (AddMonoidAlgebra.scalarTensorEquiv O (logCompletion O) (M := Fin 1 → ℤ)).injective.comp h1

private theorem logDropNd1_tensorMap_mem (t : logCompletion O ⊗[O] logVertexAlgebra x Y e N nY nE) :
    logDropNd1_tensorMap x Y e N nY nE t ∈ logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | tmul c z =>
    rw [logDropNd1_tensorMap_tmul]
    exact Subalgebra.smul_mem _ (logDropNd1_iota x Y e N nY nE z).2 c
  | add t t' ht ht' => rw [map_add]; exact Subalgebra.add_mem _ ht ht'

private def logDropNd1_toHat :
    logCompletion O ⊗[O] logVertexAlgebra x Y e N nY nE →+* logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE :=
  (logDropNd1_tensorMap x Y e N nY nE).toRingHom.codRestrict _ (logDropNd1_tensorMap_mem x Y e N nY nE)

private theorem logDropNd1_toHat_coe (t : logCompletion O ⊗[O] logVertexAlgebra x Y e N nY nE) :
    ((logDropNd1_toHat x Y e N nY nE t : logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) : Laurent (logCompletion O) 1) =
      logDropNd1_tensorMap x Y e N nY nE t := rfl

private theorem logDropNd1_toHat_surjective : Function.Surjective (logDropNd1_toHat x Y e N nY nE) := by
  rintro ⟨z, hz⟩
  suffices H : ∃ t, logDropNd1_tensorMap x Y e N nY nE t = z by
    obtain ⟨t, ht⟩ := H
    exact ⟨t, Subtype.ext ht⟩
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      refine ⟨1 ⊗ₜ logVertexT x Y e N nY nE, ?_⟩
      rw [logDropNd1_tensorMap_tmul, one_smul, logDropNd1_iota_T]
      rfl
    · refine ⟨1 ⊗ₜ logVertexX x Y e N nY nE i, ?_⟩
      rw [logDropNd1_tensorMap_tmul, one_smul, logDropNd1_iota_X]
      rfl
    · refine ⟨1 ⊗ₜ logVertexY x Y e N nY nE j, ?_⟩
      rw [logDropNd1_tensorMap_tmul, one_smul, logDropNd1_iota_Y]
      rfl
    · refine ⟨1 ⊗ₜ logVertexE x Y e N nY nE j, ?_⟩
      rw [logDropNd1_tensorMap_tmul, one_smul, logDropNd1_iota_E]
      rfl
  | algebraMap c =>
    refine ⟨c ⊗ₜ 1, ?_⟩
    rw [logDropNd1_tensorMap_tmul, map_one, Subalgebra.coe_one, Algebra.algebraMap_eq_smul_one]
  | add p q _ _ hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨t', ht'⟩ := hq
    exact ⟨t + t', by rw [map_add, ht, ht']⟩
  | mul p q _ _ hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨t', ht'⟩ := hq
    exact ⟨t * t', by rw [map_mul, ht, ht']⟩

private theorem logDropNd1_toHat_includeRight :
    (logDropNd1_toHat x Y e N nY nE).comp
      (Algebra.TensorProduct.includeRight : logVertexAlgebra x Y e N nY nE →ₐ[O]
        logCompletion O ⊗[O] logVertexAlgebra x Y e N nY nE).toRingHom =
      logDropNd1_iota x Y e N nY nE := by
  ext z
  rw [RingHom.comp_apply, logDropNd1_toHat_coe]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
  rw [logDropNd1_tensorMap_tmul, one_smul]

private theorem logDropNd1_comap_pow (j : ℕ) :
    ((logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) ^ j).comap (logDropNd1_iota x Y e N nY nE) = (logVertexIdeal x Y e N nY nE) ^ j := by
  classical
  refine le_antisymm (fun z hz => ?_) ?_
  · rw [Ideal.mem_comap, ← logDropNd1_map_ideal, ← Ideal.map_pow,
      ← logDropNd1_toHat_includeRight, ← Ideal.map_map,
      Ideal.mem_map_iff_of_surjective _ (logDropNd1_toHat_surjective x Y e N nY nE)] at hz
    obtain ⟨t, ht, hte⟩ := hz
    have h1 : t = (1 : logCompletion O) ⊗ₜ[O] z := by
      apply logDropNd1_tensorMap_injective x Y e N nY nE
      rw [← logDropNd1_toHat_coe, hte, logDropNd1_toHat_includeRight, logDropNd1_tensorMap_tmul,
        one_smul]
    have hker := Algebra.TensorProduct.lTensor_ker (A := logCompletion O)
      (Ideal.Quotient.mkₐ O ((logVertexIdeal x Y e N nY nE) ^ j))
      (Ideal.Quotient.mkₐ_surjective O _)
    have hk : RingHom.ker (Ideal.Quotient.mkₐ O ((logVertexIdeal x Y e N nY nE) ^ j)) =
        (logVertexIdeal x Y e N nY nE) ^ j := by
      ext z'
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    rw [hk] at hker
    have ht' : t ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id O (logCompletion O))
        (Ideal.Quotient.mkₐ O ((logVertexIdeal x Y e N nY nE) ^ j))) := by
      rw [hker]
      exact ht
    rw [h1, RingHom.mem_ker] at ht'
    have hff : Module.FaithfullyFlat O (logCompletion O) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have h2 := (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := O) (A := logCompletion O)
      (m := Ideal.Quotient.mkₐ O ((logVertexIdeal x Y e N nY nE) ^ j) z)).mp (by simpa using ht')
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h2
  · rw [← logDropNd1_map_ideal, ← Ideal.map_pow]
    exact Ideal.le_comap_map

omit [IsNoetherianRing O] in
private theorem logDropNd1_approx [IsNoetherianRing O] (j : ℕ) (c : logCompletion O) :
    ∃ c₀ : O, c - algebraMap O (logCompletion O) c₀ ∈ maximalIdeal (logCompletion O) ^ j := by
  have fg := (maximalIdeal O).fg_of_isNoetherianRing
  obtain ⟨c₀, hc⟩ := Submodule.Quotient.mk_surjective _ (c.val j)
  refine ⟨c₀, ?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem O,
    ← Ideal.smul_top_eq_map, AdicCompletion.pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker,
    map_sub, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, sub_eq_zero]
  exact hc.symm

private theorem logDropNd1_surjective_mod_pow (j : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk ((logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) ^ j)).comp (logDropNd1_iota x Y e N nY nE)) := by
  classical
  have hmj : ∀ δ ∈ maximalIdeal (logCompletion O) ^ j,
      algebraMap (logCompletion O) (logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) δ ∈ (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) ^ j := by
    intro δ hδ
    have hle : (maximalIdeal (logCompletion O) ^ j).map (algebraMap (logCompletion O) (logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE)) ≤
        (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) ^ j := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono le_sup_left j
    exact hle (Ideal.mem_map_of_mem _ hδ)
  have H : ∀ t : logCompletion O ⊗[O] logVertexAlgebra x Y e N nY nE,
      ∃ z : logVertexAlgebra x Y e N nY nE,
        logDropNd1_toHat x Y e N nY nE t - logDropNd1_iota x Y e N nY nE z ∈ (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) ^ j := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul c z =>
      obtain ⟨c₀, hc⟩ := logDropNd1_approx j c
      refine ⟨algebraMap O (logVertexAlgebra x Y e N nY nE) c₀ * z, ?_⟩
      have heq : logDropNd1_toHat x Y e N nY nE (c ⊗ₜ z) -
          logDropNd1_iota x Y e N nY nE (algebraMap O (logVertexAlgebra x Y e N nY nE) c₀ * z) =
          algebraMap (logCompletion O) (logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j)) N nY nE) (c - algebraMap O (logCompletion O) c₀) *
            logDropNd1_iota x Y e N nY nE z := by
        rw [map_mul, logDropNd1_iota_alg, map_sub, sub_mul]
        congr 1
        apply Subtype.ext
        rw [logDropNd1_toHat_coe, logDropNd1_tensorMap_tmul, Subalgebra.coe_mul,
          Subalgebra.coe_algebraMap, Algebra.smul_def]
      rw [heq]
      exact Ideal.mul_mem_right _ _ (hmj _ hc)
    | add t t' ht ht' =>
      obtain ⟨z, hz⟩ := ht
      obtain ⟨z', hz'⟩ := ht'
      refine ⟨z + z', ?_⟩
      have hsum : logDropNd1_toHat x Y e N nY nE (t + t') - logDropNd1_iota x Y e N nY nE (z + z') =
          (logDropNd1_toHat x Y e N nY nE t - logDropNd1_iota x Y e N nY nE z) +
            (logDropNd1_toHat x Y e N nY nE t' - logDropNd1_iota x Y e N nY nE z') := by
        rw [map_add, map_add]; ring
      rw [hsum]
      exact add_mem hz hz'
  intro q
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨t, rfl⟩ := logDropNd1_toHat_surjective x Y e N nY nE w
  obtain ⟨z, hz⟩ := H t
  refine ⟨z, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem hz

end Vertex

section Core

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a : ℕ}
  (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logDropNd1_coeff_neg (P : Ideal O) (hx : ∀ i, x i ∈ P) (hY : ∀ j, Y j ∈ P)
    (he : ∀ j, e j ∈ P) (z : logVertexAlgebra x Y e N nY nE) :
    ∀ l : Fin 1 → ℤ, l 0 < 0 → (z : Laurent O 1).coeff l ∈ P := by
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    intro l hl
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · exfalso
        have h0 := congrFun h 0
        simp at h0
        omega
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hx i
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hY j
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact he j
      · exact zero_mem _
  | algebraMap r =>
    intro l hl
    show (algebraMap O (Laurent O 1) r).coeff l ∈ P
    rw [AddMonoidAlgebra.coe_algebraMap]
    simp only [Function.comp_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exfalso
      have h0 := congrFun h 0
      simp at h0
      omega
    · exact zero_mem _
  | add f g _ _ ihf ihg =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (ihf l hl) (ihg l hl)
  | mul f g _ _ ihf ihg =>
    intro l hl
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    split_ifs with h
    · have h0 : m₁ 0 + m₂ 0 = l 0 := by
        have := congrFun h 0
        simpa using this
      rcases lt_or_ge (m₁ 0) 0 with h1 | h1
      · exact Ideal.mul_mem_right _ _ (ihf m₁ h1)
      · exact Ideal.mul_mem_left _ _ (ihg m₂ (by omega))
    · exact zero_mem _

private def logDropNd1_J : Ideal (logVertexAlgebra x Y e N nY nE) where
  carrier := {f | ∀ r : logVertexAlgebra x Y e N nY nE,
    ((r : Laurent O 1) * (f : Laurent O 1)).coeff 0 ∈ maximalIdeal O}
  add_mem' := by
    intro f g hf hg r
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, mul_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply] at hf hg ⊢
    exact add_mem (hf r) (hg r)
  zero_mem' := by
    intro r
    simp
  smul_mem' := by
    intro c f hf r
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hf ⊢
    have := hf (r * c)
    rw [Subalgebra.coe_mul, mul_assoc] at this
    exact this

private theorem logDropNd1_le_J (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O) :
    logVertexIdeal x Y e N nY nE ≤ logDropNd1_J x Y e N nY nE := by
  classical
  have hmono : ∀ (l : Fin 1 → ℤ) (c : O)
      (hmem : Laurent.monomial l c ∈ logVertexAlgebra x Y e N nY nE),
      (0 < l 0 ∨ c ∈ maximalIdeal O) →
      (⟨_, hmem⟩ : logVertexAlgebra x Y e N nY nE) ∈ logDropNd1_J x Y e N nY nE := by
    intro l c hmem hl r
    show ((r : Laurent O 1) * AddMonoidAlgebra.single l c).coeff 0 ∈ maximalIdeal O
    rw [AddMonoidAlgebra.coeff_mul_single_apply]
    rcases hl with hl | hl
    · refine Ideal.mul_mem_right _ _
        (logDropNd1_coeff_neg x Y e N nY nE _ hx hY he r _ ?_)
      simp
      omega
    · exact Ideal.mul_mem_left _ _ hl
  apply sup_le
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    exact hmono 0 c ((logVertexAlgebra x Y e N nY nE).algebraMap_mem c) (Or.inr hc)
  · rw [Ideal.span_le]
    intro g hg
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hmono _ 1 _ (Or.inl (by simp))
    · exact hmono _ (x i) _ (Or.inr (hx i))
    · exact hmono _ (Y j) _ (Or.inr (hY j))
    · exact hmono _ (e j) _ (Or.inr (he j))

private theorem logDropNd1_one_notMem_J :
    (1 : logVertexAlgebra x Y e N nY nE) ∉ logDropNd1_J x Y e N nY nE := by
  intro h
  have := h 1
  simp only [OneMemClass.coe_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one, add_zero] at this
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr this)

private theorem logDropNd1_mem_vertex (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O)
    (z : logVertexAlgebra x Y e N nY nE) (hz : ∀ l, (z : Laurent O 1).coeff l ∈ maximalIdeal O) :
    z ∈ logVertexIdeal x Y e N nY nE := by
  classical
  have hmax := logVertexIdeal_isMaximal x Y e N nY nE hx hY he
  have hJ : logVertexIdeal x Y e N nY nE = logDropNd1_J x Y e N nY nE :=
    hmax.eq_of_le (fun h => logDropNd1_one_notMem_J x Y e N nY nE
      ((Ideal.eq_top_iff_one _).mp h)) (logDropNd1_le_J x Y e N nY nE hx hY he)
  rw [hJ]
  intro r
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
  split_ifs
  · exact Ideal.mul_mem_left _ _ (hz m₂)
  · exact zero_mem _

private theorem logDropNd1_exists_const (z : logVertexAlgebra x Y e N nY nE) :
    ∃ c : O, z - algebraMap O _ c ∈ logVertexIdeal x Y e N nY nE := by
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    apply Ideal.mem_sup_right
    apply Ideal.subset_span
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  | algebraMap r =>
    refine ⟨r, ?_⟩
    have : (⟨algebraMap O (Laurent O 1) r, Subalgebra.algebraMap_mem _ r⟩ :
        logVertexAlgebra x Y e N nY nE) = algebraMap O _ r := rfl
    rw [this, sub_self]
    exact zero_mem _
  | add f g hf hg ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    refine ⟨c + d, ?_⟩
    have : (⟨f + g, add_mem hf hg⟩ : logVertexAlgebra x Y e N nY nE) - algebraMap O _ (c + d) =
        ((⟨f, hf⟩ : logVertexAlgebra x Y e N nY nE) - algebraMap O _ c) +
          ((⟨g, hg⟩ : logVertexAlgebra x Y e N nY nE) - algebraMap O _ d) := by
      rw [map_add]
      apply Subtype.ext
      simp only [Subalgebra.coe_add, Subalgebra.coe_sub]
      ring
    rw [this]
    exact add_mem hc hd
  | mul f g hf hg ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    refine ⟨c * d, ?_⟩
    have : (⟨f * g, mul_mem hf hg⟩ : logVertexAlgebra x Y e N nY nE) - algebraMap O _ (c * d) =
        ((⟨f, hf⟩ : logVertexAlgebra x Y e N nY nE) - algebraMap O _ c) * ⟨g, hg⟩ +
          algebraMap O _ c * ((⟨g, hg⟩ : logVertexAlgebra x Y e N nY nE) - algebraMap O _ d) := by
      rw [map_mul]
      apply Subtype.ext
      simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul]
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hd)

end Core

section Residue

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a : ℕ}
  (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logDropNd1_ker (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O) :
    maximalIdeal O = RingHom.ker ((Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE)).comp
      (algebraMap O (logVertexAlgebra x Y e N nY nE))) := by
  have hmax := logVertexIdeal_isMaximal x Y e N nY nE hx hY he
  refine (maximalIdeal.isMaximal O).eq_of_le ?_ ?_
  · intro htop
    apply hmax.ne_top
    rw [Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : (1 : O) ∈ RingHom.ker ((Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE)).comp
        (algebraMap O (logVertexAlgebra x Y e N nY nE))) := htop ▸ Submodule.mem_top
    have h2 := RingHom.mem_ker.mp h1
    rw [map_one] at h2
    rw [map_one]
    exact h2
  · intro c hc
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc)

private theorem logDropNd1_residue (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))] :
    Nonempty (ResidueField O ≃+* ResidueField (logDropRing x Y e N nY nE)) := by
  have hmax := logVertexIdeal_isMaximal x Y e N nY nE hx hY he
  set ψ := (Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE)).comp
    (algebraMap O (logVertexAlgebra x Y e N nY nE)) with hψdef
  have hψ : Function.Surjective ψ := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := logDropNd1_exists_const x Y e N nY nE z
    refine ⟨c, ?_⟩
    rw [hψdef, RingHom.comp_apply, Ideal.Quotient.eq]
    rw [← neg_sub]
    exact neg_mem hc
  let e1 : ResidueField O ≃+* logVertexAlgebra x Y e N nY nE ⧸ logVertexIdeal x Y e N nY nE :=
    (Ideal.quotEquivOfEq (logDropNd1_ker x Y e N nY nE hx hY he)).trans
      (RingHom.quotientKerEquivOfSurjective hψ)
  let e2 := IsLocalization.AtPrime.equivQuotMaximalIdeal (logVertexIdeal x Y e N nY nE)
    (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
  have hL := LocalInvariant.isLocalCompletion_adicCompletion
    (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
  have := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hL
  let e3 : ResidueField (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) ≃+*
      ResidueField (logDropRing x Y e N nY nE) :=
    RingEquiv.ofBijective (ResidueField.map (algebraMap _ (logDropRing x Y e N nY nE)))
      ⟨RingHom.injective _, fun c => by
        obtain ⟨z, hz⟩ := LocalInvariant.baseChange_residue_surjective_of_isLocalCompletion hL c
        exact ⟨residue _ z, by rw [ResidueField.map_residue]; exact hz⟩⟩
  exact ⟨(e1.trans e2.toRingEquiv).trans e3⟩

end Residue

section Chain

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a : ℕ}
  (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private def logDropNd1_Q (P : Ideal O) : Ideal (logVertexAlgebra x Y e N nY nE) :=
  RingHom.ker ((AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (Ideal.Quotient.mk P)).comp
    (logVertexAlgebra x Y e N nY nE).val.toRingHom)

private theorem logDropNd1_mem_Q (P : Ideal O) (z : logVertexAlgebra x Y e N nY nE) :
    z ∈ logDropNd1_Q x Y e N nY nE P ↔ ∀ l, (z : Laurent O 1).coeff l ∈ P := by
  rw [logDropNd1_Q, RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h l
    have := congrArg (fun q : Laurent (O ⧸ P) 1 => q.coeff l) h
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  · intro h
    ext l
    simpa [Ideal.Quotient.eq_zero_iff_mem] using h l

private theorem logDropNd1_alg_coeff (c : O) (l : Fin 1 → ℤ) :
    ((algebraMap O (logVertexAlgebra x Y e N nY nE) c : logVertexAlgebra x Y e N nY nE) :
      Laurent O 1).coeff l = if l = 0 then c else 0 := by
  classical
  show (algebraMap O (Laurent O 1) c).coeff l = _
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp only [Function.comp_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private theorem logDropNd1_height (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O)
    [(logVertexIdeal x Y e N nY nE).IsPrime] :
    (maximalIdeal O).height + 1 ≤ (logVertexIdeal x Y e N nY nE).height := by
  classical
  let F : PrimeSpectrum O → PrimeSpectrum (logVertexAlgebra x Y e N nY nE) := fun P =>
    ⟨logDropNd1_Q x Y e N nY nE P.asIdeal, by have := P.isPrime; exact RingHom.ker_isPrime _⟩
  have hF : StrictMono F := by
    intro P P' hPP'
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hPP' ⊢
    obtain ⟨c, hc', hc⟩ := SetLike.exists_of_lt hPP'
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun z hz => ?_, algebraMap O _ c, ?_, ?_⟩
    · rw [logDropNd1_mem_Q] at hz ⊢
      exact fun l => hPP'.le (hz l)
    · rw [logDropNd1_mem_Q]
      intro l
      rw [logDropNd1_alg_coeff]
      split_ifs
      · exact hc'
      · exact zero_mem _
    · rw [logDropNd1_mem_Q]
      intro h
      have := h 0
      rw [logDropNd1_alg_coeff, if_pos rfl] at this
      exact hc this
  have h1 : (maximalIdeal O).height ≤ (logDropNd1_Q x Y e N nY nE (maximalIdeal O)).height := by
    have := Order.height_le_height_apply_of_strictMono F hF ⟨maximalIdeal O, inferInstance⟩
    rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this
  have : (logDropNd1_Q x Y e N nY nE (maximalIdeal O)).IsPrime := RingHom.ker_isPrime _
  have hT : logVertexT x Y e N nY nE ∈ logVertexIdeal x Y e N nY nE :=
    Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl))))
  have hlt : logDropNd1_Q x Y e N nY nE (maximalIdeal O) < logVertexIdeal x Y e N nY nE := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun z hz => logDropNd1_mem_vertex x Y e N nY nE hx hY he z
      ((logDropNd1_mem_Q x Y e N nY nE _ z).1 hz), logVertexT x Y e N nY nE, hT, ?_⟩
    rw [logDropNd1_mem_Q]
    intro h
    have := h (Pi.single 0 1)
    simp [logVertexT, Laurent.tau, Laurent.monomial] at this
  calc (maximalIdeal O).height + 1 ≤ (logDropNd1_Q x Y e N nY nE (maximalIdeal O)).height + 1 := by
        gcongr
    _ ≤ (logVertexIdeal x Y e N nY nE).height := Ideal.height_add_one_le_of_lt_of_isPrime hlt

end Chain

section Monomial

variable {O : Type u} [CommRing O]

private theorem logDropNd1_mono_mul (k₁ k₂ : ℤ) (c₁ c₂ : O) :
    Laurent.monomial (fun _ : Fin 1 => k₁) c₁ * Laurent.monomial (fun _ : Fin 1 => k₂) c₂ =
      Laurent.monomial (fun _ : Fin 1 => k₁ + k₂) (c₁ * c₂) := by
  rw [Laurent.monomial, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_mul_single]
  rfl

private theorem logDropNd1_mono_pow (k : ℤ) (c : O) (t : ℕ) :
    Laurent.monomial (fun _ : Fin 1 => k) c ^ t = Laurent.monomial (fun _ : Fin 1 => (t : ℤ) * k) (c ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero, Laurent.monomial, AddMonoidAlgebra.one_def]
    congr 1
    funext i
    simp
  | succ t ih =>
    rw [pow_succ, ih, logDropNd1_mono_mul, pow_succ]
    congr 1
    funext i
    push_cast
    ring

private theorem logDropNd1_tau_eq : (Laurent.tau 0 : Laurent O 1) = Laurent.monomial (fun _ => (1 : ℤ)) 1 := by
  rw [Laurent.tau]
  congr 1
  funext i
  fin_cases i
  simp

private theorem logDropNd1_prod_mono {ι : Type*} (S : Finset ι) (k : ι → ℤ) (c : ι → O) :
    ∏ i ∈ S, Laurent.monomial (fun _ : Fin 1 => k i) (c i) =
      Laurent.monomial (fun _ : Fin 1 => ∑ i ∈ S, k i) (∏ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, Laurent.monomial,
      AddMonoidAlgebra.one_def]
    rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, ih, logDropNd1_mono_mul]

end Monomial

section Radical

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a f : ℕ}
  (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
  (u : Fin f → O)

private def logDropNd1_I : Ideal (logVertexAlgebra x Y e N nY nE) :=
  Ideal.span ({logVertexT x Y e N nY nE} ∪ Set.range (logVertexY x Y e N nY nE) ∪
    Set.range (logVertexE x Y e N nY nE) ∪
      Set.range (fun k => algebraMap O (logVertexAlgebra x Y e N nY nE) (u k)))

private theorem logDropNd1_coe_T :
    ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) : Laurent O 1) =
      Laurent.monomial (fun _ => (1 : ℤ)) 1 := logDropNd1_tau_eq

private theorem logDropNd1_monomial (βY : Fin a → ℕ) (βE : Fin s → ℕ) (t : ℕ) :
    ∃ w : logVertexAlgebra x Y e N nY nE,
      (w : Laurent O 1) = Laurent.monomial
        (fun _ => (t : ℤ) - ((∑ j, nY j * βY j + ∑ j, nE j * βE j : ℕ) : ℤ))
        ((∏ j, Y j ^ βY j) * ∏ j, e j ^ βE j) ∧
      ((∃ j, βY j ≠ 0) ∨ (∃ j, βE j ≠ 0) → w ∈ logDropNd1_I x Y e N nY nE u) := by
  classical
  refine ⟨(∏ j, logVertexY x Y e N nY nE j ^ βY j) * (∏ j, logVertexE x Y e N nY nE j ^ βE j) *
    logVertexT x Y e N nY nE ^ t, ?_, ?_⟩
  · have h1 : ((∏ j, logVertexY x Y e N nY nE j ^ βY j : logVertexAlgebra x Y e N nY nE) :
        Laurent O 1) = ∏ j, Laurent.monomial (fun _ : Fin 1 => (βY j : ℤ) * -(nY j : ℤ)) (Y j ^ βY j) := by
      rw [← (logVertexAlgebra x Y e N nY nE).val_apply, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, Subalgebra.val_apply]
      exact logDropNd1_mono_pow _ _ _
    have h2 : ((∏ j, logVertexE x Y e N nY nE j ^ βE j : logVertexAlgebra x Y e N nY nE) :
        Laurent O 1) = ∏ j, Laurent.monomial (fun _ : Fin 1 => (βE j : ℤ) * -(nE j : ℤ)) (e j ^ βE j) := by
      rw [← (logVertexAlgebra x Y e N nY nE).val_apply, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, Subalgebra.val_apply]
      exact logDropNd1_mono_pow _ _ _
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, h1, h2, Subalgebra.coe_pow, logDropNd1_coe_T,
      logDropNd1_mono_pow, logDropNd1_prod_mono, logDropNd1_prod_mono, logDropNd1_mono_mul,
      logDropNd1_mono_mul, one_pow]
    congr 1
    · funext i
      push_cast
      simp only [mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_congr rfl fun j _ => (mul_comm (βY j : ℤ) (nY j : ℤ)),
        Finset.sum_congr rfl fun j _ => (mul_comm (βE j : ℤ) (nE j : ℤ))]
      ring
    · rw [mul_one]
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ?_ _ (Nat.pos_of_ne_zero hj))
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ?_ _ (Nat.pos_of_ne_zero hj))
      exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))

private theorem logDropNd1_alg_mono (c : O) :
    (algebraMap O (Laurent O 1) c) = Laurent.monomial (fun _ => (0 : ℤ)) c := by
  rw [AddMonoidAlgebra.coe_algebraMap]
  rfl

private theorem logDropNd1_sum_mono {ι : Type*} (S : Finset ι) (d : Fin 1 → ℤ) (g : ι → O) :
    ∑ i ∈ S, Laurent.monomial d (g i) = Laurent.monomial d (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Laurent.monomial, AddMonoidAlgebra.single_zero]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, Laurent.monomial, Laurent.monomial,
      Laurent.monomial, AddMonoidAlgebra.single_add]

private theorem logDropNd1_monoIdeal (l : ℕ) (hl : 1 ≤ l) (hN : 0 < N) (g : O)
    (hg : g ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * N)) :
    ∃ w : logVertexAlgebra x Y e N nY nE,
      (w : Laurent O 1) = Laurent.monomial (fun _ => -((l * N : ℕ) : ℤ)) g ∧
        w ∈ logDropNd1_I x Y e N nY nE u := by
  classical
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    have hW : ∑ i, Fin.append nY nE i * β i =
        ∑ j, nY j * β (Fin.castAdd s j) + ∑ j, nE j * β (Fin.natAdd a j) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    have hP : ∏ i, Fin.append Y e i ^ β i =
        (∏ j, Y j ^ β (Fin.castAdd s j)) * ∏ j, e j ^ β (Fin.natAdd a j) := by
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    rw [hW] at hβ
    obtain ⟨w, hw, hwI⟩ := logDropNd1_monomial x Y e N nY nE u (fun j => β (Fin.castAdd s j))
      (fun j => β (Fin.natAdd a j))
      (∑ j, nY j * β (Fin.castAdd s j) + ∑ j, nE j * β (Fin.natAdd a j) - l * N)
    refine ⟨w, ?_, hwI ?_⟩
    · rw [hw, hP]
      congr 1
      funext _
      rw [Nat.cast_sub hβ]
      ring
    · by_contra h
      push Not at h
      obtain ⟨h1, h2⟩ := h
      have h0 : ∑ j, nY j * β (Fin.castAdd s j) + ∑ j, nE j * β (Fin.natAdd a j) = 0 := by
        simp [h1, h2]
      have : 1 ≤ l * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
  | zero =>
    refine ⟨0, ?_, zero_mem _⟩
    rw [Laurent.monomial, AddMonoidAlgebra.single_zero]
    rfl
  | add g g' _ _ ih ih' =>
    obtain ⟨w, hw, hwI⟩ := ih
    obtain ⟨w', hw', hwI'⟩ := ih'
    refine ⟨w + w', ?_, add_mem hwI hwI'⟩
    rw [Subalgebra.coe_add, hw, hw', Laurent.monomial, Laurent.monomial, Laurent.monomial,
      AddMonoidAlgebra.single_add]
  | smul r g _ ih =>
    obtain ⟨w, hw, hwI⟩ := ih
    refine ⟨algebraMap O _ r * w, ?_, Ideal.mul_mem_left _ _ hwI⟩
    rw [Subalgebra.coe_mul, hw]
    show algebraMap O (Laurent O 1) r * _ = _
    rw [logDropNd1_alg_mono, logDropNd1_mono_mul, zero_add, smul_eq_mul]

private theorem logDropNd1_xrad [IsReduced O] [IsNoetherianRing O] (hN : 0 < N) (i : Fin m)
    (hxi : x i ∈ valuativeLevel (Fin.append Y e) (fun k => ((Fin.append nY nE k : ℕ) : ℝ)) (N : ℕ)) :
    logVertexX x Y e N nY nE i ∈ (logDropNd1_I x Y e N nY nE u).radical := by
  classical
  obtain ⟨k, c, hk, hc, heq⟩ := (valuativeLevel_iff_equation _ _ N (x i)).1 hxi
  have hM : ∀ l, ∃ w : logVertexAlgebra x Y e N nY nE,
      (w : Laurent O 1) = Laurent.monomial (fun _ => -((l * N : ℕ) : ℤ)) (c l) ∧
        (1 ≤ l → w ∈ logDropNd1_I x Y e N nY nE u) := by
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · refine ⟨algebraMap O _ (c 0), ?_, fun h => absurd h (by omega)⟩
      show algebraMap O (Laurent O 1) (c 0) = _
      rw [logDropNd1_alg_mono]
      congr 1
      funext _
      simp
    · obtain ⟨w, hw, hwI⟩ := logDropNd1_monoIdeal x Y e N nY nE u l hl hN (c l) (hc l)
      exact ⟨w, hw, fun _ => hwI⟩
  choose W hW hWI using hM
  refine ⟨k, ?_⟩
  have hsum : logVertexX x Y e N nY nE i ^ k +
      ∑ l ∈ Finset.Icc 1 k, W l * logVertexX x Y e N nY nE i ^ (k - l) = 0 := by
    apply Subtype.val_injective
    have hX : ((logVertexX x Y e N nY nE i : logVertexAlgebra x Y e N nY nE) : Laurent O 1) =
        Laurent.monomial (fun _ => -(N : ℤ)) (x i) := rfl
    have hterm : ∀ l ∈ Finset.Icc 1 k,
        ((W l * logVertexX x Y e N nY nE i ^ (k - l) : logVertexAlgebra x Y e N nY nE) :
          Laurent O 1) = Laurent.monomial (fun _ => (k : ℤ) * -(N : ℤ)) (c l * x i ^ (k - l)) := by
      intro l hl
      have hlk := (Finset.mem_Icc.1 hl).2
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hW, hX, logDropNd1_mono_pow, logDropNd1_mono_mul]
      congr 1
      funext _
      rw [Nat.cast_sub hlk]
      push_cast
      ring
    show ((logVertexX x Y e N nY nE i ^ k +
      ∑ l ∈ Finset.Icc 1 k, W l * logVertexX x Y e N nY nE i ^ (k - l) :
        logVertexAlgebra x Y e N nY nE) : Laurent O 1) = 0
    rw [Subalgebra.coe_add, Subalgebra.coe_pow, hX, logDropNd1_mono_pow]
    rw [show ((∑ l ∈ Finset.Icc 1 k, W l * logVertexX x Y e N nY nE i ^ (k - l) :
        logVertexAlgebra x Y e N nY nE) : Laurent O 1) =
        ∑ l ∈ Finset.Icc 1 k, ((W l * logVertexX x Y e N nY nE i ^ (k - l) :
          logVertexAlgebra x Y e N nY nE) : Laurent O 1) from
        map_sum (logVertexAlgebra x Y e N nY nE).val _ _]
    rw [Finset.sum_congr rfl hterm, logDropNd1_sum_mono, Laurent.monomial, Laurent.monomial,
      ← AddMonoidAlgebra.single_add, heq, AddMonoidAlgebra.single_zero]
  have hneg := eq_neg_of_add_eq_zero_left hsum
  rw [hneg]
  exact neg_mem (Ideal.sum_mem _ fun l hl =>
    Ideal.mul_mem_right _ _ (hWI l (Finset.mem_Icc.1 hl).1))

private theorem logDropNd1_alg_shift (c : O) (k : ℕ)
    (hmem : Laurent.monomial (fun _ => -(k : ℤ)) c ∈ logVertexAlgebra x Y e N nY nE) :
    algebraMap O (logVertexAlgebra x Y e N nY nE) c =
      ⟨_, hmem⟩ * logVertexT x Y e N nY nE ^ k := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, logDropNd1_coe_T, logDropNd1_mono_pow,
    logDropNd1_mono_mul]
  show algebraMap O (Laurent O 1) c = _
  rw [logDropNd1_alg_mono]
  congr 1
  · funext _
    ring
  · rw [one_pow, mul_one]

private theorem logDropNd1_vertex_le (hN : 0 < N)
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal O)
    (hxr : ∀ i, logVertexX x Y e N nY nE i ∈ (logDropNd1_I x Y e N nY nE u).radical) :
    logVertexIdeal x Y e N nY nE ≤ (logDropNd1_I x Y e N nY nE u).radical := by
  have hT : logVertexT x Y e N nY nE ∈ logDropNd1_I x Y e N nY nE u :=
    Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  have hYI : ∀ j, logVertexY x Y e N nY nE j ∈ logDropNd1_I x Y e N nY nE u :=
    fun j => Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hEI : ∀ j, logVertexE x Y e N nY nE j ∈ logDropNd1_I x Y e N nY nE u :=
    fun j => Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
  apply sup_le
  · rw [Ideal.map_le_iff_le_comap, ← hm, Ideal.span_le]
    rintro g (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Ideal.mem_comap, logDropNd1_alg_shift x Y e N nY nE (x i) N
        (logVertexX x Y e N nY nE i).2]
      exact Ideal.le_radical (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hT _ hN))
    · rw [SetLike.mem_coe, Ideal.mem_comap, logDropNd1_alg_shift x Y e N nY nE (Y j) (nY j)
        (logVertexY x Y e N nY nE j).2]
      exact Ideal.le_radical (Ideal.mul_mem_right _ _ (hYI j))
    · exact Ideal.le_radical (Ideal.subset_span (Or.inr ⟨k, rfl⟩))
    · rw [SetLike.mem_coe, Ideal.mem_comap, logDropNd1_alg_shift x Y e N nY nE (e j) (nE j)
        (logVertexE x Y e N nY nE j).2]
      exact Ideal.le_radical (Ideal.mul_mem_right _ _ (hEI j))
  · rw [Ideal.span_le]
    rintro g (((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Ideal.le_radical hT
    · exact hxr i
    · exact Ideal.le_radical (hYI j)
    · exact Ideal.le_radical (hEI j)

end Radical

section Level

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {s m a : ℕ}
  (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logDropNd1_level [IsDomain O] (hexc : IsExcellentRing O) (w : Fin a → ℚ)
    (ε : Fin s → ℚ) (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N)
    (hεN : ∀ j, ε j = (nE j : ℚ) / N) (i : Fin m)
    (hxi : algebraMap O (logCompletion O) (x i) ∈ valuativeLevel
      (Fin.append (fun j => algebraMap O (logCompletion O) (Y j))
        (fun j => algebraMap O (logCompletion O) (e j)))
      (Fin.append (fun j => (w j : ℝ)) (fun j => (ε j : ℝ))) 1) :
    x i ∈ valuativeLevel (Fin.append Y e) (fun k => ((Fin.append nY nE k : ℕ) : ℝ)) (N : ℕ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hω : Fin.append (fun j => (w j : ℝ)) (fun j => (ε j : ℝ)) =
      (1 / (N : ℝ)) • (fun k => ((Fin.append nY nE k : ℕ) : ℝ)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hw]
      push_cast
      ring
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hεN]
      push_cast
      ring
  have hz : Fin.append (fun j => algebraMap O (logCompletion O) (Y j))
      (fun j => algebraMap O (logCompletion O) (e j)) =
      fun k => algebraMap O (logCompletion O) (Fin.append Y e k) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  rw [hω, hz, valuativeLevel_smul_weights _ _ _ (by positivity), one_div_one_div] at hxi
  have : IsReduced (logCompletion O) := Excellent.unmixed_isReduced hexc
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  have : Module.FaithfullyFlat O (logCompletion O) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← valuativeLevel_comap_of_faithfullyFlat (D' := logCompletion O)]
  exact hxi

private theorem logDropNd1_span_m {f : ℕ} (u : Fin f → O)
    (h : Ideal.span (Set.range (fun i => algebraMap O (logCompletion O) (x i)) ∪
      Set.range (fun j => algebraMap O (logCompletion O) (Y j)) ∪
      Set.range (fun k => algebraMap O (logCompletion O) (u k)) ∪
      Set.range (fun j => algebraMap O (logCompletion O) (e j))) = maximalIdeal (logCompletion O)) :
    Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal O := by
  have : Module.FaithfullyFlat O (logCompletion O) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have h1 : (Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e)).map
      (algebraMap O (logCompletion O)) = (maximalIdeal O).map (algebraMap O (logCompletion O)) := by
    rw [Ideal.map_span, ← AdicCompletion.maximalIdeal_eq_map, ← h, Set.image_union, Set.image_union,
      Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := logCompletion O)
    (Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e)), h1,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

end Level

section Dim

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a f : ℕ}
  (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
  (u : Fin f → O)

private theorem logDropNd1_max_eq [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))] :
    maximalIdeal (logDropRing x Y e N nY nE) = (logVertexIdeal x Y e N nY nE).map
      ((algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE)).comp
        (algebraMap (logVertexAlgebra x Y e N nY nE) (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))) := by
  rw [← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal]
  exact AdicCompletion.maximalIdeal_eq_map

private theorem logDropNd1_quot_max {R : Type*} [CommRing R] [IsLocalRing R] (J : Ideal R)
    (hJ : J ≤ maximalIdeal R) [IsLocalRing (R ⧸ J)] (q : R ⧸ J) :
    q ∈ maximalIdeal (R ⧸ J) ↔ ∃ d ∈ maximalIdeal R, Ideal.Quotient.mk J d = q := by
  constructor
  · intro hq
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨d, ?_, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at hq ⊢
    exact fun hu => hq (hu.map _)
  · rintro ⟨d, hd, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨d', rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq] at hv
    have h1 : d * d' - 1 ∈ maximalIdeal R := hJ hv
    have h2 : d * d' ∈ maximalIdeal R := Ideal.mul_mem_right _ _ hd
    have h3 : (1 : R) ∈ maximalIdeal R := by
      have := sub_mem h2 h1
      rwa [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h3)

private theorem logDropNd1_dim_quot [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hu : ∀ k, u k ∈ maximalIdeal O)
    (hle : logVertexIdeal x Y e N nY nE ≤ (logDropNd1_I x Y e N nY nE u).radical)
    [IsLocalRing (logDropRing x Y e N nY nE ⧸ Ideal.span (Set.range
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))))]
    (hJ : Ideal.span (Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))) ≤
      maximalIdeal (logDropRing x Y e N nY nE)) :
    ringKrullDim (logDropRing x Y e N nY nE ⧸ Ideal.span (Set.range
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)))) ≤ ((a + f : ℕ) : WithBot ℕ∞) := by
  classical
  have : IsNoetherianRing (logDropRing x Y e N nY nE) :=
    Excellent.completionFacts_isNoetherianRing _
  set φ := (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE)).comp
    (algebraMap (logVertexAlgebra x Y e N nY nE) (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) with hφ
  set J := Ideal.span (Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))) with hJdef
  have hT0 : Ideal.Quotient.mk J (φ (logVertexT x Y e N nY nE)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨0, rfl⟩
  have hE0 : ∀ j, Ideal.Quotient.mk J (φ (logVertexE x Y e N nY nE j)) = 0 := by
    intro j
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨j.succ, rfl⟩
  let SQ : Finset (logDropRing x Y e N nY nE ⧸ J) :=
    (Finset.univ.image fun j => Ideal.Quotient.mk J (φ (logVertexY x Y e N nY nE j))) ∪
      (Finset.univ.image fun k =>
        Ideal.Quotient.mk J (φ (algebraMap O (logVertexAlgebra x Y e N nY nE) (u k))))
  have hmaxD := logDropNd1_max_eq x Y e N nY nE
  have hradD : maximalIdeal (logDropRing x Y e N nY nE) ≤
      ((logDropNd1_I x Y e N nY nE u).map φ).radical := by
    rw [hmaxD]
    exact (Ideal.map_mono hle).trans (Ideal.map_radical_le φ)
  have hspan : ((logDropNd1_I x Y e N nY nE u).map φ).map (Ideal.Quotient.mk J) ≤
      Ideal.span (SQ : Set (logDropRing x Y e N nY nE ⧸ J)) := by
    rw [logDropNd1_I, Ideal.map_span, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    rcases hg with ((hg | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨k, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [hT0]
      exact zero_mem _
    · exact Ideal.subset_span (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · rw [hE0]
      exact zero_mem _
    · exact Ideal.subset_span (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hmin : maximalIdeal (logDropRing x Y e N nY nE ⧸ J) ∈
      (Ideal.span (SQ : Set (logDropRing x Y e N nY nE ⧸ J))).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, fun P hP _ => ?_⟩
    · rw [Ideal.span_le]
      intro q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        refine (logDropNd1_quot_max J hJ _).2 ⟨_, ?_, rfl⟩
        rw [hmaxD]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))))
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
        refine (logDropNd1_quot_max J hJ _).2 ⟨_, ?_, rfl⟩
        rw [hmaxD]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hu k)))
    · intro q hq
      obtain ⟨d, hd, rfl⟩ := (logDropNd1_quot_max J hJ q).1 hq
      obtain ⟨r, hr⟩ := hradD hd
      have : Ideal.Quotient.mk J d ^ r ∈ P := by
        rw [← map_pow]
        exact hP.2 (hspan (Ideal.mem_map_of_mem _ hr))
      exact hP.1.mem_of_pow_mem r this
  have hht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcard : SQ.card ≤ a + f := by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.card_image_le).trans (by simp)
    · exact (Finset.card_image_le).trans (by simp)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have h2 : (maximalIdeal (logDropRing x Y e N nY nE ⧸ J)).height ≤ ((a + f : ℕ) : ℕ∞) :=
    hht.trans (by exact_mod_cast hcard)
  exact_mod_cast h2

end Dim

section Completion

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a : ℕ}

theorem logDrop_completion_equiv [IsNoetherianRing O] (x : Fin m → O) (Y : Fin a → O)
    (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hx : ∀ i, x i ∈ maximalIdeal O) (hY : ∀ j, Y j ∈ maximalIdeal O)
    (he : ∀ j, e j ∈ maximalIdeal O) [(logVertexIdeal x Y e N nY nE).IsPrime]
    [(logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i))
      (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
      N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i))
      (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
      N nY nE))] :
    ∃ Φ : logDropRing x Y e N nY nE ≃+* logDropRing (fun i => algebraMap O (logCompletion O) (x i))
        (fun j => algebraMap O (logCompletion O) (Y j))
        (fun j => algebraMap O (logCompletion O) (e j)) N nY nE,
      Φ (logDropMk x Y e N nY nE (logVertexT x Y e N nY nE)) =
          logDropMk _ _ _ N nY nE (logVertexT _ _ _ N nY nE) ∧
        (∀ i, Φ (logDropX x Y e N nY nE i) = logDropX _ _ _ N nY nE i) ∧
        (∀ j, Φ (logDropY x Y e N nY nE j) = logDropY _ _ _ N nY nE j) ∧
        (∀ j, Φ (logDropMk x Y e N nY nE (logVertexE x Y e N nY nE j)) =
          logDropMk _ _ _ N nY nE (logVertexE _ _ _ N nY nE j)) ∧
        ∀ c : O, Φ (logDropMk x Y e N nY nE (algebraMap O _ c)) =
          logDropMk _ _ _ N nY nE (algebraMap _ _ (algebraMap O (logCompletion O) c)) := by
  have hm : ∀ c ∈ maximalIdeal O, algebraMap O (logCompletion O) c ∈ maximalIdeal (logCompletion O) :=
    fun c hc => by
      rw [AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem _ hc
  have : (logVertexIdeal x Y e N nY nE).IsMaximal :=
    logVertexIdeal_isMaximal x Y e N nY nE hx hY he
  have : (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i))
      (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
      N nY nE).IsMaximal :=
    logVertexIdeal_isMaximal _ _ _ N nY nE (fun i => hm _ (hx i)) (fun j => hm _ (hY j))
      (fun j => hm _ (he j))
  have hp : logVertexIdeal x Y e N nY nE =
      (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i))
        (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
        N nY nE).comap (logDropNd1_iota x Y e N nY nE) := by
    simpa using (logDropNd1_comap_pow x Y e N nY nE 1).symm
  obtain ⟨Φ, hΦ⟩ := logDropNd1_adicEquiv _ _ (Localization.localRingHom _ _ _ hp)
    (logDropNd1_loc_le _ _ _ hp)
    (logDropNd1_loc_bij _ _ _ hp (logDropNd1_comap_pow x Y e N nY nE)
      (logDropNd1_surjective_mod_pow x Y e N nY nE))
  have key : ∀ z, Φ (logDropMk x Y e N nY nE z) =
      logDropMk _ _ _ N nY nE (logDropNd1_iota x Y e N nY nE z) := by
    intro z
    rw [logDropMk, logDropMk, hΦ, Localization.localRingHom_to_map]
  refine ⟨Φ, ?_, fun i => ?_, fun j => ?_, fun j => ?_, fun c => ?_⟩
  · rw [key, logDropNd1_iota_T]
  · rw [logDropX, logDropX, key, logDropNd1_iota_X]
  · rw [logDropY, logDropY, key, logDropNd1_iota_Y]
  · rw [key, logDropNd1_iota_E]
  · exact (key _).trans (congrArg (logDropMk _ _ _ N nY nE) (logDropNd1_iota_alg x Y e N nY nE c))

theorem logDrop_isLogGerm {d p₀ : ℕ} {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {s m a f : ℕ} (e : Fin s → O) (hO : LogLocal p₀ d O e) (hdim : ringKrullDim O ≤ d)
    (gau : Gauge (d + 2)) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ)
    (hL : IsLogGermLift (e := fun j => algebraMap O (logCompletion O) (e j)) gau
      (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j))
      (fun k => algebraMap O (logCompletion O) (u k)) w)
    (hε : (fun j => (logEpStar (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j))
        gau gau j : ℝ)) ∈ logOmega (e := fun j => algebraMap O (logCompletion O) (e j))
      (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) w)
    (hallowed : logEpStar (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j)) gau gau ≠ 0 ∨
      ((ringChar (ResidueField O) : ℕ) : O) = 0)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N)
    (hεN : ∀ j, logEpStar (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j)) gau gau j =
      (nE j : ℚ) / N)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))] :
    IsLogGerm (logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2) := by
  classical
  have hdom : IsDomain O := hO.isDomain
  have hexc : IsExcellentRing O := hO.excellent
  have hm := logDropNd1_span_m x Y e u hL.1
  have hx : ∀ i, x i ∈ maximalIdeal O := fun i => by
    rw [← hm]; exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hY : ∀ j, Y j ∈ maximalIdeal O := fun j => by
    rw [← hm]; exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hu : ∀ k, u k ∈ maximalIdeal O := fun k => by
    rw [← hm]; exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
  have he : ∀ j, e j ∈ maximalIdeal O := fun j => by
    rw [← hm]; exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hdimO : ringKrullDim O = ((a + f + s : ℕ) : WithBot ℕ∞) := by
    rw [← Excellent.completionFacts_ringKrullDim O]
    exact hL.2.1
  have hxr : ∀ i, logVertexX x Y e N nY nE i ∈ (logDropNd1_I x Y e N nY nE u).radical := fun i =>
    logDropNd1_xrad x Y e N nY nE u hN i
      (logDropNd1_level x Y e N nY nE hexc w _ hN hw hεN i (hε.2 i))
  have hle := logDropNd1_vertex_le x Y e N nY nE u hN hm hxr
  have hft : Algebra.FiniteType O (logVertexAlgebra x Y e N nY nE) := by
    unfold logVertexAlgebra
    have hfin : ({Laurent.tau 0} ∪
      Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(nE j : ℤ)) (e j)) : Set (Laurent O 1)).Finite :=
      (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
        (Set.finite_range _)
    exact Algebra.FiniteType.adjoin_of_finite hfin
  have hAexc : IsExcellentRing (logVertexAlgebra x Y e N nY nE) :=
    excellentFiniteType_isExcellentRing hexc
  have hLexc : IsExcellentRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) :=
    Excellent.isExcellentRing_localization (logVertexIdeal x Y e N nY nE).primeCompl _ hAexc
  have hLdom : IsDomain (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) := inferInstance
  have hLc := LocalInvariant.isLocalCompletion_adicCompletion
    (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
  have hDn : IsNoetherianRing (logDropRing x Y e N nY nE) :=
    Excellent.completionFacts_isNoetherianRing _
  have hDdim : ringKrullDim (logDropRing x Y e N nY nE) =
      ((logVertexIdeal x Y e N nY nE).height : WithBot ℕ∞) := by
    rw [Excellent.completionFacts_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height (logVertexIdeal x Y e N nY nE)]
  have hht := logDropNd1_height x Y e N nY nE hx hY he
  have hmO : (maximalIdeal O).height = ((a + f + s : ℕ) : ℕ∞) := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
    rw [hdimO] at h
    exact_mod_cast h
  set φ := (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
    (logDropRing x Y e N nY nE)).comp (algebraMap (logVertexAlgebra x Y e N nY nE)
      (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) with hφ
  have hmaxD := logDropNd1_max_eq x Y e N nY nE
  have hfam : ∀ k, logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) k ∈
      maximalIdeal (logDropRing x Y e N nY nE) := by
    intro k
    rw [hmaxD]
    refine Fin.cases ?_ (fun j => ?_) k
    · show φ (logVertexT x Y e N nY nE) ∈ _
      exact Ideal.mem_map_of_mem φ
        (Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))))
    · show φ (logVertexE x Y e N nY nE j) ∈ _
      exact Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
  have hJ : Ideal.span (Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))) ≤
      maximalIdeal (logDropRing x Y e N nY nE) := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact hfam k
  have : Nontrivial (logDropRing x Y e N nY nE ⧸ Ideal.span (Set.range
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)))) :=
    ⟨⟨0, 1, fun h => by
      have h1 : (1 : logDropRing x Y e N nY nE) ∈ Ideal.span (Set.range
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
        exact h.symm
      exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr (hJ h1))⟩⟩
  have : IsLocalRing (logDropRing x Y e N nY nE ⧸ Ideal.span (Set.range
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)))) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hQ := logDropNd1_dim_quot x Y e N nY nE u hu hle hJ
  have hjac : (Finset.univ.image (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) :
      Set (logDropRing x Y e N nY nE)) ⊆ Ring.jacobson (logDropRing x Y e N nY nE) := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    intro z hz
    rw [Finset.coe_image] at hz
    obtain ⟨k, -, rfl⟩ := hz
    exact hfam k
  have hK := ringKrullDim_le_ringKrullDim_quotient_add_card _ hjac
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hK
  have hcard : (Finset.univ.image (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))).card ≤
      s + 1 := Finset.card_image_le.trans (by simp)
  obtain ⟨kD, hkD⟩ := Excellent.unmixed_exists_nat_dim (logDropRing x Y e N nY nE)
  obtain ⟨kQ, hkQ⟩ := Excellent.unmixed_exists_nat_dim (logDropRing x Y e N nY nE ⧸ Ideal.span
    (Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))))
  have h1 : a + f + s + 1 ≤ kD := by
    have h := hht
    rw [hmO] at h
    rw [hDdim] at hkD
    have hk : (logVertexIdeal x Y e N nY nE).height = (kD : ℕ∞) := by exact_mod_cast hkD
    rw [hk] at h
    exact_mod_cast h
  have h2 : kQ ≤ a + f := by
    rw [hkQ] at hQ
    exact_mod_cast hQ
  have h3 : kD ≤ kQ + (s + 1) := by
    rw [hkD, hkQ] at hK
    have h' : (kD : WithBot ℕ∞) ≤ ((kQ + (s + 1) : ℕ) : WithBot ℕ∞) := by
      refine hK.trans ?_
      have : ((Finset.univ.image (logDropFamily x Y e N nY nE
          (logVertexIdeal x Y e N nY nE))).card : WithBot ℕ∞) ≤ ((s + 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast hcard
      calc (kQ : WithBot ℕ∞) + ((Finset.univ.image (logDropFamily x Y e N nY nE
            (logVertexIdeal x Y e N nY nE))).card : WithBot ℕ∞)
          ≤ (kQ : WithBot ℕ∞) + ((s + 1 : ℕ) : WithBot ℕ∞) := by gcongr
        _ = ((kQ + (s + 1) : ℕ) : WithBot ℕ∞) := by push_cast; rfl
    exact_mod_cast h'
  have hns : a + f + s ≤ d := by
    rw [hdimO] at hdim
    exact_mod_cast hdim
  have hkD' : kD = a + f + s + 1 := by omega
  have hkQ' : kQ = a + f := by omega
  obtain ⟨φR⟩ := logDropNd1_residue x Y e N nY nE hx hY he
  have hchar : ringChar (ResidueField (logDropRing x Y e N nY nE)) = ringChar (ResidueField O) := by
    have : CharP (ResidueField O) (ringChar (ResidueField O)) := ringChar.charP _
    have : CharP (ResidueField (logDropRing x Y e N nY nE)) (ringChar (ResidueField O)) :=
      charP_of_injective_ringHom (f := φR.toRingHom) φR.injective _
    exact ringChar.eq _ _
  have hEs : ∀ j, algebraMap O (logVertexAlgebra x Y e N nY nE) (e j) =
      logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ nE j := fun j =>
    logDropNd1_alg_shift x Y e N nY nE (e j) (nE j) (logVertexE x Y e N nY nE j).2
  have hp : ((ringChar (ResidueField O) : ℕ) : logDropRing x Y e N nY nE) =
      φ (algebraMap O (logVertexAlgebra x Y e N nY nE) (ringChar (ResidueField O) : O)) := by
    rw [map_natCast, map_natCast]
  refine ⟨hDn, hLc.isAdicComplete, Excellent.unmixed_isReduced hLexc, ?_,
    ⟨a + f + s + 1, by omega, by rw [hkD, hkD'], fun P hP => ?_⟩, ?_, ?_, ?_, hfam, ?_⟩
  · have := hO.infinite_residueField
    exact Infinite.of_injective φR φR.injective
  · rw [Excellent.unmixed_dim hLexc P hP, ← Excellent.completionFacts_ringKrullDim, hkD, hkD']
  · rw [hchar]
    exact hO.prime_residueChar
  · rw [hchar]
    exact hO.le_residueChar
  · rw [hchar]
    rcases hallowed with hne | h0
    · right
      refine ⟨Nat.succ_pos s, fun k => ?_⟩
      have hexp : ∀ j, ∃ c : O, ((ringChar (ResidueField O) : ℕ) : logDropRing x Y e N nY nE) =
          φ (algebraMap O _ c * logVertexT x Y e N nY nE ^ nE j) * φ (logVertexE x Y e N nY nE j) := by
        intro j
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hO.residueChar_mem j)
        refine ⟨c, ?_⟩
        rw [hp, ← hc, map_mul (algebraMap O _), hEs]
        simp only [map_mul, map_pow]
        ring
      refine Fin.cases ?_ (fun j => ?_) k
      · obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne
        have hn0 : nE j0 ≠ 0 := by
          intro h
          apply hj0
          rw [hεN, h]
          simp
        obtain ⟨c, hc⟩ := hexp j0
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        show _ ∈ Ideal.span {φ (logVertexT x Y e N nY nE)}
        rw [Ideal.mem_span_singleton']
        refine ⟨φ (algebraMap O _ c * logVertexT x Y e N nY nE ^ t * logVertexE x Y e N nY nE j0), ?_⟩
        rw [hc, ht, pow_succ]
        simp only [map_mul, map_pow]
        ring
      · obtain ⟨c, hc⟩ := hexp j
        show _ ∈ Ideal.span {φ (logVertexE x Y e N nY nE j)}
        rw [Ideal.mem_span_singleton']
        exact ⟨_, hc.symm⟩
    · left
      rw [hp, h0, map_zero, map_zero]
  · rw [hkQ, hkD, hkQ', hkD']
    exact_mod_cast (by omega : a + f + (s + 1) = a + f + s + 1)

end Completion

section Transport

theorem logGerm_ringEquiv {D D' : Type u} [CommRing D] [IsLocalRing D] [CommRing D']
    [IsLocalRing D'] (φ : D ≃+* D') {s : ℕ} (e : Fin s → D) {p₀ N₀ : ℕ}
    (hD : IsLogGerm D e p₀ N₀) {Ng : ℕ} (g : Gauge Ng) :
    IsLogGerm D' (fun j => φ (e j)) p₀ N₀ ∧ logMu D' (fun j => φ (e j)) = logMu D e ∧
      logVal D' (fun j => φ (e j)) g g = logVal D e g g ∧
      logEpStar D' (fun j => φ (e j)) g g = logEpStar D e g g ∧
      logPStar D' (fun j => φ (e j)) g g = (logPStar D e g g).map φ :=
  logTransport_ringEquiv φ e hD g

end Transport

end LargeCharacteristic.Mixed

end
