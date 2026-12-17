import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Stage.GeneralStep
import LargeCharacteristic.Stage.GradedLocal

noncomputable section

namespace LargeCharacteristic

namespace PlusGenerators

open IsLocalRing AffineStage StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)

theorem mapDomain_monomial {n m : ℕ} (f : (Fin n → ℤ) → (Fin m → ℤ)) (l : Fin n → ℤ) (a : R) :
    AddMonoidAlgebra.mapDomain f (Laurent.monomial l a) = Laurent.monomial (f l) a := by
  simp [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]

theorem monomial_mul_monomial {n : ℕ} (l m : Fin n → ℤ) (a b : R) :
    Laurent.monomial l a * Laurent.monomial m b = Laurent.monomial (l + m) (a * b) := by
  simp [Laurent.monomial, AddMonoidAlgebra.single_mul_single]

theorem snoc_zero_add_single (l : Fin r → ℤ) (k : ℤ) :
    (Fin.snoc l 0 : Fin (r + 1) → ℤ) + Pi.single (Fin.last r) k = Fin.snoc l k := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [(Fin.castSucc_lt_last i).ne]

theorem baseDegree_apply (l : Fin r → ℤ) : baseDegree l = (Fin.snoc l 0 : Fin (r + 1) → ℤ) :=
  rfl

theorem coe_plusT_pow (k : ℕ) :
    ((D.plusT ^ k : D.plus) : Laurent R (r + 1)) =
      Laurent.monomial (Pi.single (Fin.last r) (k : ℤ)) 1 := by
  induction k with
  | zero =>
    simp [Laurent.monomial, AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih]
    show Laurent.monomial _ 1 * Laurent.monomial _ 1 = _
    rw [monomial_mul_monomial, mul_one, ← Pi.single_add]
    push_cast
    rfl

theorem degreeMap_injective : Function.Injective D.degreeMap := by
  intro v w h
  have h1 : Fin.init v = Fin.init w := by
    have := congrArg Fin.init h
    simpa [degreeMap] using this
  have h2 := congrArg (fun u => u (Fin.last r)) h
  simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last] at h2
  rw [h1] at h2
  have hnu : (D.nu : ℤ) ≠ 0 := by have := D.one_le_nu; omega
  have h3 : v (Fin.last r) = w (Fin.last r) := by
    have := mul_left_cancel₀ hnu (by linarith : (D.nu : ℤ) * v (Fin.last r) = D.nu * w (Fin.last r))
    exact this
  rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, h1, h3]

theorem toPlus_injective' (M j : ℕ) (hM : 1 ≤ M) : Function.Injective (D.toPlus M j hM) := by
  intro x y h
  apply Subtype.ext
  have h1 : AddMonoidAlgebra.mapDomain D.degreeMap (x : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain D.degreeMap (y : Laurent R (r + 1)) := congrArg Subtype.val h
  exact AddMonoidAlgebra.mapDomain_injective (degreeMap_injective D) h1

abbrev Tmon (k : ℤ) : Laurent R (r + 1) :=
  Laurent.monomial (Pi.single (Fin.last r) k) 1

theorem Tmon_mul (a b : ℤ) : (Tmon a : Laurent R (r + 1)) * Tmon b = Tmon (a + b) := by
  rw [Tmon, Tmon, monomial_mul_monomial, mul_one, ← Pi.single_add]

theorem coe_includeBase (x : st.algebra) :
    ((D.includeBase x : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r) :=
  rfl

theorem coe_toPlus (M j : ℕ) (hM : 1 ≤ M) (y : (D.next M j hM).algebra) :
    ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain D.degreeMap (y : Laurent R (r + 1)) :=
  rfl

theorem isHomogeneousIdealOf_comap {n m : ℕ} {S : Subalgebra R (Laurent R n)}
    {S' : Subalgebra R (Laurent R m)} (φ : S →ₐ[R] S') (f : (Fin n → ℤ) → (Fin m → ℤ))
    (hf : Function.Injective f)
    (hφ : ∀ x, (φ x : Laurent R m) = AddMonoidAlgebra.mapDomain f (x : Laurent R n))
    (hS' : IsGradedSubalgebra S') {I : Ideal S'} (hI : IsHomogeneousIdealOf I) :
    IsHomogeneousIdealOf (I.comap φ) := by
  intro x hx l hl
  rw [Ideal.mem_comap] at hx ⊢
  have hc : Laurent.component (φ x : Laurent R m) (f l) ∈ S' := hS' _ (φ x).2 _
  have h1 := hI (φ x) hx (f l) hc
  convert h1 using 1
  apply Subtype.ext
  rw [hφ]
  show AddMonoidAlgebra.mapDomain f (Laurent.component (x : Laurent R n) l) =
    Laurent.component (φ x : Laurent R m) (f l)
  rw [hφ, Laurent.component, Laurent.component, mapDomain_monomial,
    AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hf]

theorem baseDegree_injective :
    Function.Injective (baseDegree : (Fin r → ℤ) → (Fin (r + 1) → ℤ)) := by
  intro a b h
  simpa [baseDegree] using congrArg Fin.init h

theorem mem_iff_of_mul_Tmon {qp : Ideal D.plus} [qp.IsPrime] (hT : D.plusT ∉ qp) {x y : D.plus}
    {a b : ℕ} (h : (x : Laurent R (r + 1)) * Tmon (a : ℤ) = (y : Laurent R (r + 1)) * Tmon (b : ℤ)) :
    x ∈ qp ↔ y ∈ qp := by
  have hTpow : ∀ k : ℕ, D.plusT ^ k ∉ qp := fun k hk =>
    hT (‹qp.IsPrime›.mem_of_pow_mem k hk)
  have h' : x * D.plusT ^ a = y * D.plusT ^ b := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_plusT_pow, coe_plusT_pow]
    exact h
  constructor
  · intro hx
    have h2 : y * D.plusT ^ b ∈ qp := h' ▸ Ideal.mul_mem_right _ _ hx
    exact (‹qp.IsPrime›.mem_or_mem h2).resolve_right (hTpow b)
  · intro hy
    have h2 : x * D.plusT ^ a ∈ qp := h' ▸ Ideal.mul_mem_right _ _ hy
    exact (‹qp.IsPrime›.mem_or_mem h2).resolve_right (hTpow a)

theorem mem_iff_of_eq_mul_Tmon {qp : Ideal D.plus} [qp.IsPrime] (hT : D.plusT ∉ qp) {x : D.plus}
    {y : st.algebra} {z : ℤ}
    (h : (x : Laurent R (r + 1)) = (D.includeBase y : Laurent R (r + 1)) * Tmon z) :
    x ∈ qp ↔ D.includeBase y ∈ qp := by
  refine mem_iff_of_mul_Tmon D hT (a := (-z).toNat) (b := z.toNat) ?_
  rw [h, mul_assoc, Tmon_mul]
  congr 2
  omega

theorem plusIdeal_mem_of {v : Fin (r + 1) → ℤ} {a : R} (ha : a ∈ st.J (Fin.init v))
    (y : st.algebra) (hy : y ∈ D.FF (-v (Fin.last r)))
    (hya : (y : Laurent R r) = Laurent.monomial (Fin.init v) a) : a ∈ D.plusIdeal v :=
  Ideal.mem_inf.2 ⟨ha, Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨y, hy, hya⟩)⟩

theorem degreeMap_snoc (l : Fin r → ℤ) (c : ℤ) :
    D.degreeMap (Fin.snoc l c) =
      Fin.snoc l ((D.nu : ℤ) * c - ∑ i, (D.eps i : ℤ) * l i) := by
  simp [degreeMap, Fin.init_snoc, Fin.snoc_last]

theorem exists_next_of_homogeneous (M j : ℕ) (hM : 1 ≤ M) {y : st.algebra} {l : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree l) (c0 : ℤ)
    (hk : 0 ≤ (D.nu : ℤ) * c0 - ∑ i, (D.eps i : ℤ) * l i) :
    ∃ y' : (D.next M j hM).algebra, ((D.toPlus M j hM y' : D.plus) : Laurent R (r + 1)) =
      (D.includeBase y : Laurent R (r + 1)) *
        Tmon ((D.nu : ℤ) * c0 - ∑ i, (D.eps i : ℤ) * l i) := by
  have hyl := eq_monomial_of_isHomogeneousOfDegree hy
  have ha : (y : Laurent R r).coeff l ∈ st.J l := y.2 l
  have hmem : (y : Laurent R r).coeff l ∈ (D.next M j hM).J (Fin.snoc l c0) := by
    show _ ∈ D.plusIdeal (D.degreeMap (Fin.snoc l c0))
    rw [degreeMap_snoc]
    refine plusIdeal_mem_of D (by simpa [Fin.init_snoc] using ha) y ?_ ?_
    · rw [Fin.snoc_last, D.FF_of_nonpos _ (by linarith)]
      exact Submodule.mem_top
    · rw [Fin.init_snoc]
      exact hyl
  refine ⟨⟨_, (D.next M j hM).monomial_mem_algebra hmem⟩, ?_⟩
  rw [coe_toPlus, coe_includeBase]
  show AddMonoidAlgebra.mapDomain D.degreeMap
      (Laurent.monomial (Fin.snoc l c0) ((y : Laurent R r).coeff l)) = _
  rw [mapDomain_monomial, degreeMap_snoc]
  conv_rhs => rw [hyl]
  rw [mapDomain_monomial, Tmon, monomial_mul_monomial, mul_one, baseDegree_apply,
    snoc_zero_add_single]

theorem mem_range_degreeMap_of_toPlus (M j : ℕ) (hM : 1 ≤ M) (y : (D.next M j hM).algebra)
    {w : Fin (r + 1) → ℤ} (hw : ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)).coeff w ≠ 0) :
    ∃ u, D.degreeMap u = w := by
  by_contra h
  push Not at h
  apply hw
  rw [coe_toPlus, AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨u, hu⟩
  exact h u hu

theorem degreeMap_eq_snoc {u : Fin (r + 1) → ℤ} {a : Fin r → ℤ} {b : ℤ}
    (h : D.degreeMap u = Fin.snoc a b) :
    Fin.init u = a ∧ (D.nu : ℤ) * u (Fin.last r) - ∑ i, (D.eps i : ℤ) * a i = b := by
  have h1 := congrArg Fin.init h
  have h2 := congrArg (fun z => z (Fin.last r)) h
  simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.init_snoc, Fin.snoc_last] at h1 h2
  refine ⟨h1, ?_⟩
  rw [← h1]
  exact h2

theorem exponent_bounds (ν X E C : ℤ) (hν : 1 ≤ ν) (hC : 0 ≤ C) :
    0 ≤ ν * (|X| + |E| + C) - X ∧ ∀ ci, ci ≤ C → 0 ≤ E + (ν * (|X| + |E| + C) - X) - ci := by
  have hX := le_abs_self X
  have hE := neg_abs_le E
  have hX0 := abs_nonneg X
  have hE0 := abs_nonneg E
  have hB : |X| + |E| + C ≤ ν * (|X| + |E| + C) := by nlinarith
  refine ⟨by linarith, fun ci hci => by linarith⟩

theorem sum_eps_add_sub (l m d : Fin r → ℤ) :
    ∑ i, (D.eps i : ℤ) * (l + m - d) i =
      ∑ i, (D.eps i : ℤ) * l i + ∑ i, (D.eps i : ℤ) * m i - ∑ i, (D.eps i : ℤ) * d i := by
  simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

theorem exists_coeff (M j : ℕ) (hM : 1 ≤ M) (t : st.algebra) (dt : Fin r → ℤ)
    (ht : (t : Laurent R r).IsHomogeneousOfDegree dt) (t' : (D.next M j hM).algebra) (ct : ℤ)
    (ht' : ((D.toPlus M j hM t' : D.plus) : Laurent R (r + 1)) =
      (D.includeBase t : Laurent R (r + 1)) * Tmon ct)
    (G : st.algebra) (l m : Fin r → ℤ) (hG : (G : Laurent R r).IsHomogeneousOfDegree (l + m - dt))
    (v : Fin (r + 1) → ℤ) (E : ℤ) (hv : D.degreeMap v = Fin.snoc l E) (B k : ℤ)
    (hk : k = (D.nu : ℤ) * B - ∑ i, (D.eps i : ℤ) * m i) (hkc : 0 ≤ E + k - ct) :
    ∃ G' : (D.next M j hM).algebra,
      ((D.toPlus M j hM (G' * t') : D.plus) : Laurent R (r + 1)) =
        (D.includeBase (G * t) : Laurent R (r + 1)) * Tmon (E + k) := by
  classical
  by_cases hti : t = 0
  · refine ⟨0, ?_⟩
    simp [hti]
  have hne : (t : Laurent R r).coeff dt ≠ 0 := by
    intro h0
    apply hti
    apply Subtype.ext
    rw [eq_monomial_of_isHomogeneousOfDegree ht, h0]
    simp [Laurent.monomial]
  have hcw : ((D.toPlus M j hM t' : D.plus) : Laurent R (r + 1)).coeff (Fin.snoc dt ct) ≠ 0 := by
    rw [ht', coe_includeBase]
    conv_lhs => rw [eq_monomial_of_isHomogeneousOfDegree ht]
    rw [mapDomain_monomial, Tmon, monomial_mul_monomial, mul_one, baseDegree_apply,
      snoc_zero_add_single]
    simpa [Laurent.monomial] using hne
  obtain ⟨u, hu⟩ := mem_range_degreeMap_of_toPlus D M j hM t' hcw
  obtain ⟨hu1, hu2⟩ := degreeMap_eq_snoc D hu
  obtain ⟨hv1, hv2⟩ := degreeMap_eq_snoc D hv
  have hexp : (D.nu : ℤ) * (v (Fin.last r) + B - u (Fin.last r)) -
      ∑ i, (D.eps i : ℤ) * (l + m - dt) i = E + k - ct := by
    rw [sum_eps_add_sub]
    linear_combination hv2 - hu2 - hk
  obtain ⟨G', hG'⟩ := exists_next_of_homogeneous D M j hM hG
    (v (Fin.last r) + B - u (Fin.last r)) (by rw [hexp]; exact hkc)
  rw [hexp] at hG'
  refine ⟨G', ?_⟩
  rw [map_mul, Subalgebra.coe_mul, hG', ht', map_mul, Subalgebra.coe_mul]
  rw [show (D.includeBase G : Laurent R (r + 1)) * Tmon (E + k - ct) *
      ((D.includeBase t : Laurent R (r + 1)) * Tmon ct) =
      (D.includeBase G : Laurent R (r + 1)) * (D.includeBase t : Laurent R (r + 1)) *
        (Tmon (E + k - ct) * Tmon ct) by ring, Tmon_mul, sub_add_cancel]

theorem exists_mul_eq_sum [IsNoetherianRing st.algebra] (M j : ℕ) (hM : 1 ≤ M)
    (qp : Ideal D.plus) [qp.IsPrime] (hq : IsHomogeneousIdealOf (qp.comap D.includeBase))
    (hT : D.plusT ∉ qp) {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ)
    (ht : ∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (d i))
    (htq : ∀ i, t i ∈ qp.comap D.includeBase)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) =
      maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)))
    (t' : Fin e → (D.next M j hM).algebra) (c : Fin e → ℤ)
    (ht'' : ∀ i, ((D.toPlus M j hM (t' i) : D.plus) : Laurent R (r + 1)) =
      (D.includeBase (t i) : Laurent R (r + 1)) * Tmon (c i))
    (h : (D.next M j hM).algebra) (v : Fin (r + 1) → ℤ)
    (hv : (h : Laurent R (r + 1)).IsHomogeneousOfDegree v)
    (hhq : h ∈ qp.comap (D.toPlus M j hM)) :
    ∃ (s' : (D.next M j hM).algebra) (G' : Fin e → (D.next M j hM).algebra),
      s' ∉ qp.comap (D.toPlus M j hM) ∧ s' * h = ∑ i, G' i * t' i := by
  classical
  obtain ⟨l, E, hlE⟩ : ∃ l E, D.degreeMap v = Fin.snoc l E :=
    ⟨_, _, (Fin.snoc_init_self (D.degreeMap v)).symm⟩
  have hcoef : (h : Laurent R (r + 1)).coeff v ∈ st.J l := by
    have h1 : (h : Laurent R (r + 1)).coeff v ∈ D.plusIdeal (D.degreeMap v) := h.2 v
    have h2 := (Ideal.mem_inf.1 h1).1
    rwa [hlE, Fin.init_snoc] at h2
  let g : st.algebra := ⟨_, st.monomial_mem_algebra hcoef⟩
  have hgdeg : (g : Laurent R r).IsHomogeneousOfDegree l :=
    Laurent.monomial_isHomogeneousOfDegree _ _
  have hhg : ((D.toPlus M j hM h : D.plus) : Laurent R (r + 1)) =
      (D.includeBase g : Laurent R (r + 1)) * Tmon E := by
    rw [coe_toPlus, coe_includeBase]
    conv_lhs => rw [eq_monomial_of_isHomogeneousOfDegree hv]
    show _ = AddMonoidAlgebra.mapDomain baseDegree
      (Laurent.monomial l ((h : Laurent R (r + 1)).coeff v)) * Tmon E
    rw [mapDomain_monomial, mapDomain_monomial, Tmon, monomial_mul_monomial, mul_one,
      baseDegree_apply, snoc_zero_add_single, hlE]
  have hgq : g ∈ qp.comap D.includeBase :=
    (mem_iff_of_eq_mul_Tmon D hT hhg).1 hhq
  obtain ⟨s, m, G, hsdeg, hsq, hGdeg, hsG⟩ :=
    exists_homogeneous_expression st.algebra_isGraded _ hq t d ht htq hspan g l hgdeg hgq
  have hC : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg (c i)
  have hci : ∀ i, c i ≤ ∑ i, |c i| := fun i =>
    (le_abs_self (c i)).trans (Finset.single_le_sum (f := fun i => |c i|)
      (fun i _ => abs_nonneg (c i)) (Finset.mem_univ i))
  have hnu : (1 : ℤ) ≤ D.nu := by exact_mod_cast D.one_le_nu
  obtain ⟨hk0, hkc⟩ := exponent_bounds (D.nu : ℤ) (∑ i, (D.eps i : ℤ) * m i) E (∑ i, |c i|) hnu hC
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = |∑ i, (D.eps i : ℤ) * m i| + |E| + ∑ i, |c i| := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (D.nu : ℤ) * B - ∑ i, (D.eps i : ℤ) * m i := ⟨_, rfl⟩
  rw [← hB, ← hk] at hk0
  have hkc' : ∀ i, 0 ≤ E + k - c i := fun i => by
    have := hkc (c i) (hci i)
    rwa [← hB, ← hk] at this
  obtain ⟨s', hs'⟩ := exists_next_of_homogeneous D M j hM hsdeg B (hk ▸ hk0)
  rw [← hk] at hs'
  have hs'q : s' ∉ qp.comap (D.toPlus M j hM) := fun h1 =>
    hsq ((mem_iff_of_eq_mul_Tmon D hT hs').1 h1)
  have hG' : ∀ i, ∃ G' : (D.next M j hM).algebra,
      ((D.toPlus M j hM (G' * t' i) : D.plus) : Laurent R (r + 1)) =
        (D.includeBase (G i * t i) : Laurent R (r + 1)) * Tmon (E + k) := fun i =>
    exists_coeff D M j hM (t i) (d i) (ht i) (t' i) (c i) (ht'' i) (G i) l m (hGdeg i) v E hlE B k
      hk (hkc' i)
  choose G' hG'eq using hG'
  refine ⟨s', G', hs'q, ?_⟩
  apply toPlus_injective' D M j hM
  apply Subtype.ext
  rw [map_mul, Subalgebra.coe_mul, hs', hhg, map_sum, AddSubmonoidClass.coe_finsetSum]
  simp only [hG'eq]
  rw [← Finset.sum_mul, ← AddSubmonoidClass.coe_finsetSum, ← map_sum, ← hsG, map_mul, Subalgebra.coe_mul]
  rw [show (D.includeBase s : Laurent R (r + 1)) * Tmon k *
      ((D.includeBase g : Laurent R (r + 1)) * Tmon E) =
      (D.includeBase s : Laurent R (r + 1)) * (D.includeBase g : Laurent R (r + 1)) *
        (Tmon k * Tmon E) by ring, Tmon_mul, add_comm k E]

theorem span_eq_maximalIdeal [IsNoetherianRing st.algebra] (M j : ℕ) (hM : 1 ≤ M)
    (qp : Ideal D.plus) [qp.IsPrime] (hqp : IsHomogeneousIdealOf qp) (hT : D.plusT ∉ qp)
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ)
    (ht : ∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (d i))
    (htq : ∀ i, t i ∈ qp.comap D.includeBase)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) =
      maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)))
    (t' : Fin e → (D.next M j hM).algebra) (c : Fin e → ℤ)
    (ht' : ∀ i, ((D.toPlus M j hM (t' i) : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain baseDegree (t i : Laurent R r) *
        Laurent.monomial (Pi.single (Fin.last r) (c i)) 1) :
    Ideal.span (Set.range fun i => algebraMap (D.next M j hM).algebra
        (Localization.AtPrime (qp.comap (D.toPlus M j hM))) (t' i)) =
      maximalIdeal (Localization.AtPrime (qp.comap (D.toPlus M j hM))) := by
  classical
  have hq : IsHomogeneousIdealOf (qp.comap D.includeBase) :=
    isHomogeneousIdealOf_comap D.includeBase baseDegree baseDegree_injective (fun _ => rfl)
      (D.plusStage 1 0 le_rfl).algebra_isGraded hqp
  have hq' : IsHomogeneousIdealOf (qp.comap (D.toPlus M j hM)) :=
    isHomogeneousIdealOf_comap (D.toPlus M j hM) D.degreeMap (degreeMap_injective D) (fun _ => rfl)
      (D.plusStage 1 0 le_rfl).algebra_isGraded hqp
  have ht'' : ∀ i, ((D.toPlus M j hM (t' i) : D.plus) : Laurent R (r + 1)) =
      (D.includeBase (t i) : Laurent R (r + 1)) * Tmon (c i) := ht'
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (qp.comap (D.toPlus M j hM)) _).2
      (Ideal.mem_comap.2 ((mem_iff_of_eq_mul_Tmon D hT (ht'' i)).2 (htq i)))
  rw [← span_homogeneous_eq_maximalIdeal (D.next M j hM).algebra_isGraded _ hq', Ideal.span_le]
  rintro _ ⟨h, hhq, ⟨v, hv⟩, rfl⟩
  obtain ⟨s', G', hs'q, heq⟩ :=
    exists_mul_eq_sum D M j hM qp hq hT t d ht htq hspan t' c ht'' h v hv hhq
  have hunit : IsUnit (algebraMap (D.next M j hM).algebra
      (Localization.AtPrime (qp.comap (D.toPlus M j hM))) s') :=
    IsLocalization.map_units _ (⟨s', hs'q⟩ : (qp.comap (D.toPlus M j hM)).primeCompl)
  have hmem : algebraMap (D.next M j hM).algebra
      (Localization.AtPrime (qp.comap (D.toPlus M j hM))) s' *
      algebraMap (D.next M j hM).algebra (Localization.AtPrime (qp.comap (D.toPlus M j hM))) h ∈
        Ideal.span (Set.range fun i => algebraMap (D.next M j hM).algebra
          (Localization.AtPrime (qp.comap (D.toPlus M j hM))) (t' i)) := by
    rw [← map_mul, heq, RingHom.map_finsetSum]
    exact Ideal.sum_mem _ fun i _ => by
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨u, hu⟩ := hunit
  have h2 := Ideal.mul_mem_left _ (↑u⁻¹ : Localization.AtPrime (qp.comap (D.toPlus M j hM))) hmem
  rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2

end PlusGenerators

end LargeCharacteristic

end
