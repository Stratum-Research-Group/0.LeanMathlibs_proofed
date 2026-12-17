import LargeCharacteristic.Mixed.LogGerm.DropDefs

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropLevel

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

variable {p₀ d : ℕ} {g : Gauge (d + 2)} {u : Fin f → D} {w : Fin a → ℚ}

private theorem logDropLevel_level_of_equation {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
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

private theorem logDropLevel_le_monomial {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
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

private theorem logDropLevel_le_monomialIdeal {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
    (n : Fin k → ℕ) (v : RealValuation R) (h0 : ∀ h : R, 0 ≤ v h) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, (((n i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) {K : ℕ} {c : R}
    (hc : c ∈ valuativeMonomialIdeal z n K) : (((K : ℝ) * r : ℝ) : WithTop ℝ) ≤ v c := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    refine le_trans ?_ (logDropLevel_le_monomial z n v hz β Finset.univ)
    refine WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right ?_ hr)
    exact_mod_cast hβ
  | zero => simp
  | add y y' _ _ hy hy' => exact le_trans (le_min hy hy') (v.map_add y y')
  | smul c y _ hy =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hy

private theorem logDropLevel_monomialIdeal_transfer {R S : Type*} [CommRing R] [CommRing S]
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

private theorem logDropLevel_monomial_mul_tau {R : Type*} [CommRing R] (k : ℕ) (y : R) :
    Laurent.monomial (fun _ => -(k : ℤ)) y * Laurent.tau (0 : Fin 1) ^ k =
      algebraMap R (Laurent R 1) y := by
  rw [Laurent.monomial, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply]
  congr 1
  funext i
  fin_cases i
  simp

private theorem logDropLevel_alg_X (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (i : Fin m) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (x i) =
      logVertexX x Y e N nY nE i * logVertexT x Y e N nY nE ^ N := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropLevel_monomial_mul_tau N (x i)).symm

private theorem logDropLevel_alg_Y (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin a) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (Y j) =
      logVertexY x Y e N nY nE j * logVertexT x Y e N nY nE ^ nY j := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropLevel_monomial_mul_tau (nY j) (Y j)).symm

private theorem logDropLevel_alg_E (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin s) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (e j) =
      logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ nE j := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropLevel_monomial_mul_tau (nE j) (e j)).symm

private theorem logDropLevel_T_pow_mul_eq_zero (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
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
      Laurent.tau 0 from rfl, logDropLevel_monomial_mul_tau, map_one]
  rw [h2, one_mul] at h1
  simpa using h1

theorem logDropLevel_vertex_equation (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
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
      exact logDropLevel_alg_Y x Y e N nY nE j
    · simp only [Fin.append_right, hn]
      exact logDropLevel_alg_E x Y e N nY nE j
  choose c' hc'mem hc'eq using fun l =>
    logDropLevel_monomialIdeal_transfer (algebraMap D (logVertexAlgebra x Y e N nY nE)) _ _ _ n hφ
      (hc l)
  have hx' := logDropLevel_alg_X x Y e N nY nE i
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
  exact ⟨M, c', hc'mem, logDropLevel_T_pow_mul_eq_zero x Y e N nY nE key⟩

private theorem logDropLevel_level_map (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    {R : Type*} [CommRing R] (ψ : logVertexAlgebra x Y e N nY nE →+* R) {k : ℕ} (z : Fin k → R)
    (ω : Fin k → ℝ)
    (hz : ∀ v : RealValuation R, (∀ h : R, 0 ≤ v h) → ∀ r : ℝ, 0 ≤ r →
      (∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) →
        ∀ j, ((((Fin.append nY nE j : ℕ) : ℝ) * (r / N) : ℝ) : WithTop ℝ) ≤
          v (ψ (Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) j)))
    (i : Fin m) : ψ (logVertexX x Y e N nY nE i) ∈ valuativeLevel z ω 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  obtain ⟨M, c', hc'mem, heqP⟩ := logDropLevel_vertex_equation hS i
  have heqo := congrArg ψ heqP
  rw [map_add, map_zero, map_pow, map_sum] at heqo
  simp only [map_mul, map_pow] at heqo
  refine logDropLevel_level_of_equation _ _ _ (fun l => ψ (c' l)) ?_ heqo
  intro v h0 r hr hzv l
  have hcomap : ∀ y, (v.comap ψ) y = v (ψ y) := fun y => rfl
  have hb := logDropLevel_le_monomialIdeal _ _ (v.comap ψ)
    (fun h => by rw [hcomap]; exact h0 _) (div_nonneg hr hNr.le)
    (fun j => by rw [hcomap]; exact hz v h0 r hr hzv j) (hc'mem l)
  rw [hcomap] at hb
  refine le_trans (le_of_eq ?_) hb
  congr 1
  push_cast
  field_simp

private theorem logDropLevel_vertexIdeal_eq (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE) :
    logVertexIdeal x Y e N nY nE = Ideal.span (Set.range (logVertexX x Y e N nY nE) ∪
      Set.range (logVertexY x Y e N nY nE) ∪
      Set.range (fun k => algebraMap D (logVertexAlgebra x Y e N nY nE) (u k)) ∪
      insert (logVertexT x Y e N nY nE) (Set.range (logVertexE x Y e N nY nE))) := by
  apply le_antisymm
  · apply sup_le
    · rw [Ideal.map_le_iff_le_comap, ← hS.lift.1, Ideal.span_le]
      rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
      · rw [SetLike.mem_coe, Ideal.mem_comap, logDropLevel_alg_X]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
      · rw [SetLike.mem_coe, Ideal.mem_comap, logDropLevel_alg_Y]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
      · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
      · rw [SetLike.mem_coe, Ideal.mem_comap, logDropLevel_alg_E]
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

theorem logDropLevel_span_eq (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))] :
    Ideal.span (Set.range (logDropX x Y e N nY nE) ∪ Set.range (logDropY x Y e N nY nE) ∪
      Set.range (logDropU x Y e N nY nE u) ∪
      Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))) =
      maximalIdeal (logDropRing x Y e N nY nE) := by
  set ψ : logVertexAlgebra x Y e N nY nE →+* logDropRing x Y e N nY nE :=
    (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
      (logDropRing x Y e N nY nE)).comp
      (algebraMap (logVertexAlgebra x Y e N nY nE)
        (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) with hψ
  have hmax : maximalIdeal (logDropRing x Y e N nY nE) =
      (logVertexIdeal x Y e N nY nE).map ψ := by
    rw [AdicCompletion.maximalIdeal_eq_map, hψ, ← Ideal.map_map,
      Localization.AtPrime.map_eq_maximalIdeal]
  rw [hmax, congrArg (Ideal.map ψ) (logDropLevel_vertexIdeal_eq hS), Ideal.map_span]
  congr 1
  simp only [Set.image_union, Set.image_insert_eq, ← Set.range_comp]
  rw [logDropFamily, Fin.range_cons]
  rfl

theorem logDropLevel_x_mem (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))] (i : Fin m) :
    logStratumMk (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) (logDropX x Y e N nY nE i) ∈
      valuativeLevel (fun j => logStratumMk (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) (logDropY x Y e N nY nE j))
        (fun j => (w j : ℝ)) 1 := by
  set ψ : logVertexAlgebra x Y e N nY nE →+* logDropRing x Y e N nY nE :=
    (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
      (logDropRing x Y e N nY nE)).comp
      (algebraMap (logVertexAlgebra x Y e N nY nE)
        (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) with hψ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hwn : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by
    rw [hS.w_eq j]; push_cast; ring
  have hE : ∀ j, logStratumMk (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
      (ψ (logVertexE x Y e N nY nE j)) = 0 := by
    intro j
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.le_radical (Ideal.subset_span ⟨Fin.succ j, ?_⟩)
    rw [logDropFamily, Fin.cons_succ]
    rfl
  refine logDropLevel_level_map hS ((logStratumMk (logDropRing x Y e N nY nE)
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

end DropLevel

end LargeCharacteristic.Mixed

end
