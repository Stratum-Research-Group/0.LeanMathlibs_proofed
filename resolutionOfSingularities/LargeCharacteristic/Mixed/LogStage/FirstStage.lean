import LargeCharacteristic.Mixed.LogStage.Stage
import LargeCharacteristic.Mixed.GoodSet
import LargeCharacteristic.Excellent.Stage.Localisation
import LargeCharacteristic.Mixed.ExcellentFiniteType
import LargeCharacteristic.Stage.AffineOpens
import LargeCharacteristic.Mixed.LogStage.FirstStageRegular

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace LargeCharacteristic.Mixed

variable {X : Scheme.{u}}

def logFirstStageExp (t : ℤ) : ℕ :=
  ((-t + 1) / 2).toNat

def logComponentsIdeal (X : Scheme.{u}) : X.IdealSheafData :=
  ⨆ Z ∈ irreducibleComponents (X : Type u),
    Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (⋃₀ (irreducibleComponents (X : Type u) \ {Z})))

def logFirstStageIdeal {m : ℕ} (Wb : X.IdealSheafData) (H : Fin m → X.IdealSheafData)
    (Ic : X.IdealSheafData) (l : Fin (m + 2) → ℤ) : X.IdealSheafData :=
  Wb ^ logFirstStageExp (l 0) * (∏ j : Fin m, H j ^ logFirstStageExp (l j.succ.castSucc)) *
    Ic ^ logFirstStageExp (l (Fin.last (m + 1)))

theorem logFirstStageExp_of_nonneg {t : ℤ} (ht : 0 ≤ t) : logFirstStageExp t = 0 := by
  unfold logFirstStageExp; omega

theorem logFirstStageExp_add_le (a b : ℤ) :
    logFirstStageExp (a + b) ≤ logFirstStageExp a + logFirstStageExp b := by
  unfold logFirstStageExp; omega

theorem logFirstStageExp_sub_one_of_odd {t : ℤ} (ht : Odd t) :
    logFirstStageExp (t - 1) = logFirstStageExp t := by
  obtain ⟨k, rfl⟩ := ht
  unfold logFirstStageExp; omega

theorem logFirstStageExp_add_two {t : ℤ} (ht : t < 0) :
    logFirstStageExp (t + 2) + 1 = logFirstStageExp t := by
  unfold logFirstStageExp; omega

theorem logFirstStageExp_neg_two_mul (k : ℕ) : logFirstStageExp (-2 * (k : ℤ)) = k := by
  unfold logFirstStageExp; omega

theorem logFirstStageExp_neg_two : logFirstStageExp (-2) = 1 := by
  unfold logFirstStageExp; decide

theorem logFirstStage_prod_mono {ι R : Type*} [CommRing R] (s : Finset ι) (f g : ι → Ideal R)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem logFirstStage_ideal_prod {ι : Type*} (s : Finset ι) (f : ι → X.IdealSheafData)
    (U : X.affineOpens) : (∏ i ∈ s, f i).ideal U = ∏ i ∈ s, (f i).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Ideal.one_eq_top]
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    rfl

def logFirstStageIdeals {m : ℕ} (Wb : X.IdealSheafData) (H : Fin m → X.IdealSheafData)
    (Ic : X.IdealSheafData) (U : X.affineOpens) : Fin (m + 2) → Ideal Γ(X, U) :=
  Fin.cons (Wb.ideal U) (Fin.snoc (fun j => (H j).ideal U) (Ic.ideal U))

theorem logFirstStageIdeal_ideal {m : ℕ} (Wb : X.IdealSheafData) (H : Fin m → X.IdealSheafData)
    (Ic : X.IdealSheafData) (l : Fin (m + 2) → ℤ) (U : X.affineOpens) :
    (logFirstStageIdeal Wb H Ic l).ideal U =
      ∏ i, logFirstStageIdeals Wb H Ic U i ^ logFirstStageExp (l i) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [logFirstStageIdeals, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
  show (Wb ^ _ * (∏ j : Fin m, H j ^ _)).ideal U * (Ic ^ _).ideal U = _
  rw [show (Wb ^ logFirstStageExp (l 0) * (∏ j : Fin m, H j ^ logFirstStageExp (l j.succ.castSucc))).ideal U
      = (Wb ^ logFirstStageExp (l 0)).ideal U * (∏ j : Fin m, H j ^ logFirstStageExp (l j.succ.castSucc)).ideal U
      from rfl, logFirstStage_ideal_prod]
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Fin.succ_last, Fin.succ_castSucc, mul_assoc]

theorem logFirstStage_exists_stage {m : ℕ} (Wb : X.IdealSheafData) (H : Fin m → X.IdealSheafData)
    (Ic : X.IdealSheafData) :
    ∃ (st : Stage X) (h : st.r = m + 2),
      (∀ l : Fin st.r → ℤ, st.J l = logFirstStageIdeal Wb H Ic (fun i => l (Fin.cast h.symm i))) ∧
      ∀ i, st.lam i = -2 := by
  refine ⟨⟨m + 2, fun l => logFirstStageIdeal Wb H Ic l, ?_, ?_, fun _ => -2, ?_⟩, rfl,
    fun l => rfl, fun i => rfl⟩
  · intro l hl
    apply Scheme.IdealSheafData.ext
    funext U
    rw [logFirstStageIdeal_ideal]
    simp only [logFirstStageExp_of_nonneg (hl _), pow_zero, Finset.prod_const_one]
    simp [Ideal.one_eq_top]
  · intro l l' U
    simp only [logFirstStageIdeal_ideal, ← Finset.prod_mul_distrib, ← pow_add]
    exact logFirstStage_prod_mono _ _ _ fun i _ => Ideal.pow_le_pow_right (logFirstStageExp_add_le _ _)
  · intro h
    have := congrFun h 0
    norm_num at this

structure LogFirstStageData (p₀ d : ℕ) (X : Scheme.{u}) (U₀ : X.Opens) {m : ℕ}
    (H : Fin m → X.IdealSheafData) (U₁ : X.Opens) : Prop where
  excellent : ExcellentHypotheses d X
  residueChar : ResidueCharacteristicsZeroOrAtLeast p₀ X
  good_iff : ∀ x, x ∈ U₁ ↔ boundaryGoodAt U₀ H x
  le : U₀ ≤ U₁
  generic : ∀ x : X, (∀ y : X, y ⤳ x → y = x) → x ∈ U₀
  natCast_mem : ∀ x : X, x ∉ U₁ → ∃ p : ℕ, p.Prime ∧ p₀ ≤ p ∧ ∀ (V : X.affineOpens)
    (hxV : x ∈ V.1), ((p : ℕ) : X.presheaf.stalk x) ∈
      Ideal.map (X.presheaf.germ V.1 x hxV).hom ((goodSetBad U₁).ideal V)

section Affine

variable {R : Type*} [CommRing R] {r : ℕ}

theorem logFirstStage_monomial_mem (st : AffineStage R r) {l : Fin r → ℤ} {a : R}
    (h : a ∈ st.J l) : Laurent.monomial l a ∈ st.algebra := by
  classical
  intro m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hm
  · subst hm
    exact h
  · exact Ideal.zero_mem _

theorem logFirstStage_eq_monomial {x : Laurent R r} {l : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) : x = Laurent.monomial l (x.coeff l) := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj]
  ext m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h
    rfl
  · exact hx m (Ne.symm h)

theorem logFirstStage_coeff_monomial_self (l : Fin r → ℤ) (a : R) :
    (Laurent.monomial l a : Laurent R r).coeff l = a := by
  classical
  simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]

theorem logFirstStage_J_single {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (i : Fin r) (t : ℤ) :
    st.J (Pi.single i t) = I i ^ logFirstStageExp t := by
  classical
  rw [hJ, Fintype.prod_eq_single i fun k hk => by
    rw [Pi.single_eq_of_ne hk, logFirstStageExp_of_nonneg le_rfl, pow_zero], Pi.single_eq_same]

theorem logFirstStage_S5 {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) : st.S5 := by
  classical
  intro q _ _ j _ l g hg hodd
  have hmem : (g : Laurent R r).coeff l ∈ st.J (l - Pi.single j 1) := by
    have e : st.J (l - Pi.single j 1) = st.J l := by
      rw [hJ, hJ]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · subst hk
        simp only [Pi.sub_apply, Pi.single_eq_same]
        rw [logFirstStageExp_sub_one_of_odd hodd]
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hk, sub_zero]
    rw [e]
    exact g.2 l
  let g' : st.algebra := ⟨_, logFirstStage_monomial_mem st hmem⟩
  have hgg : g = st.tauElem j * g' := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul]
    show (g : Laurent R r) = Laurent.tau j * Laurent.monomial _ _
    conv_lhs => rw [logFirstStage_eq_monomial hg]
    simp only [Laurent.tau, Laurent.monomial]
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    abel
  rw [hgg, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem logFirstStage_J_le_prime {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) {x : Ideal R} (hx : x.IsPrime)
    {l : Fin r → ℤ} (h : st.J l ≤ x) : ∃ i, I i ≤ x := by
  classical
  rw [hJ] at h
  obtain ⟨i, _, hi⟩ := hx.prod_le.1 h
  exact ⟨i, hx.le_of_pow_le hi⟩

theorem logFirstStage_S4 {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (Z : Set (Ideal R))
    (hZ : ∀ x ∈ Z, x.IsPrime ∧ ∀ i, ¬ I i ≤ x) : st.S4 Z := by
  intro x hx l h
  obtain ⟨i, hi⟩ := logFirstStage_J_le_prime hJ (hZ x hx).1 h
  exact (hZ x hx).2 i hi

theorem logFirstStage_J_lam {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (hlam : ∀ i, st.lam i = -2) :
    st.J st.lam = ∏ i, I i := by
  rw [hJ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hlam, logFirstStageExp_neg_two, pow_one]

theorem logFirstStage_not_le_comap {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (hlam : ∀ i, st.lam i = -2)
    (q : Ideal st.algebra) (hq : q.IsPrime) (hgood : IsGoodPrime st.lam q)
    (hτ : ∀ j, st.tauElem j ∉ q) (i : Fin r) : ¬ I i ≤ q.comap (algebraMap R st.algebra) := by
  classical
  obtain ⟨x, hx, hxq⟩ := hgood
  intro hle
  have ha : (x : Laurent R r).coeff st.lam ∈ I i := by
    have h1 := x.2 st.lam
    rw [logFirstStage_J_lam hJ hlam] at h1
    exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i)) h1
  have hprod : x * ∏ j, st.tauElem j ^ 2 =
      algebraMap R st.algebra ((x : Laurent R r).coeff st.lam) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
    simp only [SubmonoidClass.coe_pow]
    conv_lhs => rw [logFirstStage_eq_monomial hx]
    simp only [AffineStage.tauElem, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
      one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one, AddMonoidAlgebra.single_mul_single,
      mul_one]
    have e : st.lam + ∑ j : Fin r, 2 • (Pi.single j 1 : Fin r → ℤ) = 0 := by
      funext k
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hlam,
        Pi.zero_apply]
      norm_num
    rw [e, Subalgebra.coe_algebraMap]
    simp [AddMonoidAlgebra.coe_algebraMap]
  have hnot : x * ∏ j, st.tauElem j ^ 2 ∉ q := by
    intro hm
    rcases hq.mem_or_mem hm with h | h
    · exact hxq h
    · obtain ⟨j, _, hj⟩ := (hq.prod_mem_iff).1 h
      exact hτ j (hq.mem_of_pow_mem _ hj)
  exact hnot (hprod ▸ hle ha)

end Affine

section Affine2

variable {R : Type*} [CommRing R] {r : ℕ}

def logFirstStageNeg (st : AffineStage R r) (Q : Ideal st.algebra) (n : Fin r → ℤ) : Ideal R :=
  Submodule.comap (AddMonoidAlgebra.lsingle (R := R) (S := R) n)
    ((Q.restrictScalars R).map st.algebra.val.toLinearMap)

theorem logFirstStage_mem_neg {st : AffineStage R r} {Q : Ideal st.algebra} {n : Fin r → ℤ}
    {a : R} : a ∈ logFirstStageNeg st Q n ↔ ∃ y ∈ Q, (y : Laurent R r) = Laurent.monomial n a := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    exact ⟨y, hy, e⟩
  · rintro ⟨y, hy, e⟩
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨y, hy, e⟩)

theorem logFirstStage_mem_of_mem_neg {st : AffineStage R r} {Q : Ideal st.algebra}
    {n : Fin r → ℤ} {a : R} (h : a ∈ logFirstStageNeg st Q n) (x : st.algebra)
    (hx : (x : Laurent R r) = Laurent.monomial n a) : x ∈ Q := by
  obtain ⟨y, hy, e⟩ := logFirstStage_mem_neg.1 h
  have : y = x := Subtype.ext (e.trans hx.symm)
  exact this ▸ hy

theorem logFirstStage_mem_of_neg_coord {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (Q : Ideal st.algebra) (i : Fin r)
    (hK : I i ≤ logFirstStageNeg st Q (Pi.single i (-2))) {n : Fin r → ℤ} (hn : n i < 0)
    (y : st.algebra) (hy : (y : Laurent R r).IsHomogeneousOfDegree n) : y ∈ Q := by
  classical
  set n' : Fin r → ℤ := n + Pi.single i 2 with hn'
  have hJn : st.J n ≤ I i * st.J n' := by
    rw [hJ, hJ, Fintype.prod_eq_mul_prod_compl i,
      Fintype.prod_eq_mul_prod_compl i (fun k => I k ^ logFirstStageExp (n' k))]
    have h1 : logFirstStageExp (n i) = logFirstStageExp (n' i) + 1 := by
      simp only [hn', Pi.add_apply, Pi.single_eq_same]
      exact (logFirstStageExp_add_two hn).symm
    have h2 : ∏ k ∈ ({i}ᶜ : Finset (Fin r)), I k ^ logFirstStageExp (n' k) =
        ∏ k ∈ ({i}ᶜ : Finset (Fin r)), I k ^ logFirstStageExp (n k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := by simpa using hk
      simp only [hn', Pi.add_apply, Pi.single_eq_of_ne hki, add_zero]
    rw [h1, h2, pow_succ]
    exact le_of_eq (by ring)
  have hmem : (y : Laurent R r).coeff n ∈ logFirstStageNeg st Q n := by
    refine (Ideal.mul_le.2 fun c hc b hb => ?_) (hJn (y.2 n))
    obtain ⟨z, hz, hze⟩ := logFirstStage_mem_neg.1 (hK hc)
    refine logFirstStage_mem_neg.2 ⟨z * ⟨_, logFirstStage_monomial_mem st hb⟩,
      Ideal.mul_mem_right _ _ hz, ?_⟩
    rw [Subalgebra.coe_mul, hze]
    simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single]
    congr 1
    funext k
    simp only [hn', Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  exact logFirstStage_mem_of_mem_neg hmem y (logFirstStage_eq_monomial hy)

theorem logFirstStage_sum_single_apply (e : Fin r → ℕ) (k : Fin r) :
    (∑ i, e i • (Pi.single i (-2) : Fin r → ℤ)) k = -2 * (e k : ℤ) := by
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul]
    ring
  · intro b _ hb
    simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
  · simp

theorem logFirstStage_mem_degreeSet {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (Q : Ideal st.algebra) (hQ : Q.IsPrime)
    (c : Fin r → R) (hc : ∀ i, c i ∈ I i)
    (hcQ : ∀ i, c i ∉ logFirstStageNeg st Q (Pi.single i (-2))) (e : Fin r → ℕ) :
    (∑ i, e i • (Pi.single i (-2) : Fin r → ℤ)) ∈ degreeSet Q := by
  classical
  have hm : ∀ i, Laurent.monomial (Pi.single i (-2)) (c i) ∈ st.algebra := fun i =>
    logFirstStage_monomial_mem st (by
      rw [logFirstStage_J_single hJ, logFirstStageExp_neg_two, pow_one]; exact hc i)
  let u : Fin r → st.algebra := fun i => ⟨_, hm i⟩
  have hu : ∀ i, u i ∉ Q := fun i h => hcQ i (logFirstStage_mem_neg.2 ⟨u i, h, rfl⟩)
  refine ⟨∏ i, u i ^ e i, ?_, fun h => ?_⟩
  · rw [SubmonoidClass.coe_finsetProd]
    simp only [SubmonoidClass.coe_pow, u, Laurent.monomial, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.prod_single]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  · obtain ⟨i, _, hi⟩ := (hQ.prod_mem_iff).1 h
    exact hu i (hQ.mem_of_pow_mem _ hi)

theorem logFirstStage_exists_gen {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (hlam : ∀ i, st.lam i = -2)
    (Q : Ideal st.algebra) (hgood : IsGoodPrime st.lam Q) (i : Fin r) :
    ∃ c ∈ I i, c ∉ logFirstStageNeg st Q (Pi.single i (-2)) := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, hxQ⟩ := hgood
  exact hxQ (logFirstStage_mem_of_neg_coord hJ Q i (fun c hc => h c hc)
    (by rw [hlam]; norm_num) x hx)

theorem logFirstStage_S2 {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (hlam : ∀ i, st.lam i = -2) :
    st.S2 := by
  classical
  intro Q hQ
  refine ⟨fun hgood δ => ?_, fun hbad => ?_⟩
  · choose c hc hcQ using logFirstStage_exists_gen hJ hlam Q hgood
    set M : ℕ := ∑ i, (δ i).toNat with hM
    refine ⟨2, M, by norm_num, ?_⟩
    have hle : ∀ k, δ k ≤ M := fun k => by
      have h1 : (δ k).toNat ≤ M := Finset.single_le_sum (f := fun i => (δ i).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    have e : (M : ℤ) • st.lam + ((2 : ℕ) : ℤ) • δ =
        ∑ i, (M - δ i).toNat • (Pi.single i (-2) : Fin r → ℤ) := by
      funext k
      rw [logFirstStage_sum_single_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlam]
      have := hle k
      push_cast
      omega
    rw [e]
    exact logFirstStage_mem_degreeSet hJ Q hQ c hc hcQ _
  · have hex : ∃ i, I i ≤ logFirstStageNeg st Q (Pi.single i (-2)) := by
      by_contra h
      push Not at h
      choose c hc hcQ using fun i => SetLike.not_le_iff_exists.1 (h i)
      apply hbad
      have e : st.lam = ∑ i, (1 : ℕ) • (Pi.single i (-2) : Fin r → ℤ) := by
        funext k
        rw [logFirstStage_sum_single_apply, hlam]
        norm_num
      show st.lam ∈ degreeSet Q
      rw [e]
      exact logFirstStage_mem_degreeSet hJ Q hQ c hc hcQ _
    obtain ⟨i, hi⟩ := hex
    refine ⟨Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i, fun n hn => ?_, by simp [hlam]⟩
    obtain ⟨y, hy, hyQ⟩ := hn
    simp only [Pi.evalAddMonoidHom_apply]
    by_contra hneg
    push Not at hneg
    exact hyQ (logFirstStage_mem_of_neg_coord hJ Q i hi hneg y hy)

theorem logFirstStage_S3 {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (hlam : ∀ i, st.lam i = -2)
    (i₀ : Fin r)
    (hI : I i₀ ≤ Ideal.span {c | c ∈ I i₀ ∧ ∃ P ∈ minimalPrimes R, ∀ y ∈ P, c * y = 0}) :
    st.S3 := by
  classical
  intro Q _ hgood
  obtain ⟨x, hx, hxQ⟩ := hgood
  set K : Ideal R := ∏ k ∈ ({i₀}ᶜ : Finset (Fin r)), I k with hK
  have hJl : st.J st.lam = I i₀ * K := by
    rw [logFirstStage_J_lam hJ hlam, Fintype.prod_eq_mul_prod_compl i₀]
  by_contra hcon
  push Not at hcon
  apply hxQ
  have hall : Ideal.span {c | c ∈ I i₀ ∧ ∃ P ∈ minimalPrimes R, ∀ y ∈ P, c * y = 0} * K ≤
      logFirstStageNeg st Q st.lam := by
    rw [Ideal.mul_le]
    intro c hc k hk
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨hcI, P, hP, hPc⟩ := hc
      have hmem : c * k ∈ st.J st.lam := by rw [hJl]; exact Ideal.mul_mem_mul hcI hk
      by_contra hnot
      obtain ⟨y, hy, hy0⟩ := hcon st.lam ⟨_, logFirstStage_monomial_mem st hmem⟩
        (Laurent.monomial_isHomogeneousOfDegree _ _)
        (fun hgQ => hnot (logFirstStage_mem_neg.2 ⟨_, hgQ, rfl⟩)) P hP
      apply hy0
      show (Laurent.monomial st.lam (c * k)).coeff st.lam * y = 0
      rw [logFirstStage_coeff_monomial_self, mul_comm c k, mul_assoc, hPc y hy, mul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Ideal.add_mem _ ha hb
    | smul a b _ hb => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hb
  have ha : (x : Laurent R r).coeff st.lam ∈ logFirstStageNeg st Q st.lam := by
    apply hall
    have h1 := x.2 st.lam
    rw [hJl] at h1
    exact Ideal.mul_mono_left hI h1
  exact logFirstStage_mem_of_mem_neg ha x (logFirstStage_eq_monomial hx)

end Affine2

section Affine3

variable {R : Type*} [CommRing R] {r : ℕ}

theorem logFirstStage_sum_component (x : Laurent R r) :
    x = ∑ l ∈ x.coeff.support, Laurent.monomial l (x.coeff l) := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj]
  ext m
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : m ∈ x.coeff.support
  · rw [Finset.sum_eq_single m]
    · simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
    · intro b _ hb
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, hb]
    · intro h
      exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · simpa using hm
    · intro b hb
      have : b ≠ m := fun h => hm (h ▸ hb)
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, this]

theorem logFirstStage_monomial_add (l : Fin r → ℤ) (a b : R) :
    (Laurent.monomial l (a + b) : Laurent R r) = Laurent.monomial l a + Laurent.monomial l b :=
  AddMonoidAlgebra.single_add _ _ _

theorem logFirstStage_monomial_mul (l l' : Fin r → ℤ) (a b : R) :
    (Laurent.monomial (l + l') (a * b) : Laurent R r) =
      Laurent.monomial l a * Laurent.monomial l' b := by
  simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single]

theorem logFirstStage_monomial_zero_eq (a : R) :
    (Laurent.monomial 0 a : Laurent R r) = algebraMap R (Laurent R r) a := by
  simp [Laurent.monomial, AddMonoidAlgebra.coe_algebraMap]

theorem logFirstStage_S1 [IsNoetherianRing R] {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) : st.S1 := by
  classical
  choose s hs using fun i => (IsNoetherian.noetherian (I i) : (I i).FG)
  let G : Finset (Laurent R r) := Finset.univ.image (fun j => Laurent.tau j) ∪
    Finset.univ.biUnion (fun i => (s i).image (Laurent.monomial (Pi.single i (-1))) ∪
      (s i).image (Laurent.monomial (Pi.single i (-2))))
  have hsI : ∀ i, ∀ c ∈ s i, c ∈ I i := fun i c hc => hs i ▸ Ideal.subset_span hc
  refine ⟨G, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [G, Finset.coe_union, Finset.coe_image, Finset.coe_biUnion, Finset.coe_univ,
      Set.mem_union, Set.mem_image, Set.mem_univ, true_and, Set.mem_iUnion, Finset.mem_coe,
      exists_prop] at hx
    rcases hx with ⟨j, rfl⟩ | ⟨i, ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩⟩
    · exact st.tau_mem j
    · apply logFirstStage_monomial_mem
      rw [logFirstStage_J_single hJ, show logFirstStageExp (-1) = 1 by decide, pow_one]
      exact hsI i c hc
    · apply logFirstStage_monomial_mem
      rw [logFirstStage_J_single hJ, logFirstStageExp_neg_two, pow_one]
      exact hsI i c hc
  · set A := Algebra.adjoin R (G : Set (Laurent R r)) with hA
    have hzero : ∀ l : Fin r → ℤ, (Laurent.monomial l 0 : Laurent R r) ∈ A := fun l => by
      simp only [Laurent.monomial, AddMonoidAlgebra.single_zero]
      exact A.zero_mem
    have hgen : ∀ i, ∀ c ∈ I i, (Laurent.monomial (Pi.single i (-1)) c : Laurent R r) ∈ A ∧
        (Laurent.monomial (Pi.single i (-2)) c : Laurent R r) ∈ A := by
      intro i c hc
      rw [← hs i] at hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        refine ⟨Algebra.subset_adjoin ?_, Algebra.subset_adjoin ?_⟩ <;>
          simp only [G, Finset.coe_union, Finset.coe_image, Finset.coe_biUnion, Finset.coe_univ,
            Set.mem_union, Set.mem_image, Set.mem_univ, true_and, Set.mem_iUnion, Finset.mem_coe,
            exists_prop]
        · exact Or.inr ⟨i, Or.inl ⟨c, hc, rfl⟩⟩
        · exact Or.inr ⟨i, Or.inr ⟨c, hc, rfl⟩⟩
      | zero => exact ⟨hzero _, hzero _⟩
      | add a b _ _ ha hb =>
        rw [logFirstStage_monomial_add, logFirstStage_monomial_add]
        exact ⟨A.add_mem ha.1 hb.1, A.add_mem ha.2 hb.2⟩
      | smul a b _ hb =>
        have e : ∀ t : Fin r → ℤ, (Laurent.monomial t (a • b) : Laurent R r) =
            algebraMap R (Laurent R r) a * Laurent.monomial t b := fun t => by
          rw [← logFirstStage_monomial_zero_eq, ← logFirstStage_monomial_mul, zero_add,
            smul_eq_mul]
        rw [e, e]
        exact ⟨A.mul_mem (A.algebraMap_mem a) hb.1, A.mul_mem (A.algebraMap_mem a) hb.2⟩
    have hpow : ∀ i (e : ℕ), ∀ b ∈ I i ^ (e + 1),
        (Laurent.monomial (Pi.single i (-2 * ((e : ℤ) + 1))) b : Laurent R r) ∈ A ∧
        (Laurent.monomial (Pi.single i (-2 * ((e : ℤ) + 1) + 1)) b : Laurent R r) ∈ A := by
      intro i e
      induction e with
      | zero =>
        intro b hb
        rw [zero_add, pow_one] at hb
        have := hgen i b hb
        refine ⟨?_, ?_⟩
        · convert this.2 using 3; norm_num
        · convert this.1 using 3; norm_num
      | succ e ih =>
        intro b hb
        rw [pow_succ] at hb
        refine Submodule.mul_induction_on hb ?_ ?_
        · intro m hm n hn
          have h1 := ih m hm
          have h2 := (hgen i n hn).2
          have d1 : (Pi.single i (-2 * (((e + 1 : ℕ) : ℤ) + 1)) : Fin r → ℤ) =
              Pi.single i (-2 * ((e : ℤ) + 1)) + Pi.single i (-2) := by
            rw [← Pi.single_add]; congr 1
          have d2 : (Pi.single i (-2 * (((e + 1 : ℕ) : ℤ) + 1) + 1) : Fin r → ℤ) =
              Pi.single i (-2 * ((e : ℤ) + 1) + 1) + Pi.single i (-2) := by
            rw [← Pi.single_add]; congr 1
          rw [d1, d2, logFirstStage_monomial_mul, logFirstStage_monomial_mul]
          exact ⟨A.mul_mem h1.1 h2, A.mul_mem h1.2 h2⟩
        · intro x y hx hy
          rw [logFirstStage_monomial_add, logFirstStage_monomial_add]
          exact ⟨A.add_mem hx.1 hy.1, A.add_mem hx.2 hy.2⟩
    have hcoord : ∀ i (t : ℤ), ∀ b ∈ I i ^ logFirstStageExp t,
        (Laurent.monomial (Pi.single i t) b : Laurent R r) ∈ A := by
      intro i t b hb
      by_cases ht : 0 ≤ t
      · have e : (Laurent.monomial (Pi.single i t) b : Laurent R r) =
            algebraMap R (Laurent R r) b * Laurent.tau i ^ t.toNat := by
          rw [← logFirstStage_monomial_zero_eq]
          simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
            AddMonoidAlgebra.single_mul_single, mul_one, zero_add]
          congr 1
          funext k
          simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_eq_mul, mul_one]
          split_ifs <;> omega
        rw [e]
        exact A.mul_mem (A.algebraMap_mem b)
          (A.pow_mem (Algebra.subset_adjoin (by simp [G])) _)
      · push Not at ht
        obtain ⟨e, he⟩ : ∃ e : ℕ, logFirstStageExp t = e + 1 := ⟨logFirstStageExp t - 1, by
          unfold logFirstStageExp; omega⟩
        rw [he] at hb
        have hp := hpow i e b hb
        have ht' : t = -2 * ((e : ℤ) + 1) ∨ t = -2 * ((e : ℤ) + 1) + 1 := by
          unfold logFirstStageExp at he; omega
        rcases ht' with rfl | rfl
        · exact hp.1
        · exact hp.2
    have hprod : ∀ (l : Fin r → ℤ) (t : Finset (Fin r)),
        ∀ a ∈ ∏ k ∈ t, I k ^ logFirstStageExp (l k),
          (Laurent.monomial (∑ k ∈ t, Pi.single k (l k)) a : Laurent R r) ∈ A := by
      intro l t
      induction t using Finset.induction_on with
      | empty =>
        intro a _
        rw [Finset.sum_empty, logFirstStage_monomial_zero_eq]
        exact A.algebraMap_mem a
      | insert k t hk ih =>
        intro a ha
        rw [Finset.prod_insert hk] at ha
        rw [Finset.sum_insert hk]
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro m hm n hn
          rw [logFirstStage_monomial_mul]
          exact A.mul_mem (hcoord k _ m hm) (ih n hn)
        · intro x y hx hy
          rw [logFirstStage_monomial_add]
          exact A.add_mem hx hy
    intro x hx
    rw [logFirstStage_sum_component x]
    refine Subalgebra.sum_mem _ fun l _ => ?_
    have h1 := hprod l Finset.univ (x.coeff l) (by rw [← hJ]; exact hx l)
    rwa [Finset.univ_sum_single] at h1

end Affine3

section Scheme

theorem logFirstStage_fromSpec_mem (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U)) :
    U.2.fromSpec p ∈ U.1 := by
  show _ ∈ ((U.1 : X.Opens) : Set X)
  rw [← U.2.range_fromSpec]
  exact Set.mem_range_self p

theorem logFirstStage_le_iff_mem_support (I : X.IdealSheafData) (U : X.affineOpens)
    (p : PrimeSpectrum Γ(X, U)) : I.ideal U ≤ p.asIdeal ↔ U.2.fromSpec p ∈ I.support := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (logFirstStage_fromSpec_mem U p),
    Scheme.mem_zeroLocus_iff]
  have hb : ∀ f : Γ(X, U), U.2.fromSpec p ∈ X.basicOpen f ↔ f ∉ p.asIdeal := fun f => by
    rw [← PrimeSpectrum.mem_basicOpen, ← U.2.fromSpec_preimage_basicOpen]
    rfl
  simp only [hb, not_not]
  rfl

theorem logFirstStage_mem_support_goodSetBad (V : X.Opens) (x : X) :
    x ∈ (goodSetBad V).support ↔ x ∉ V := by
  show x ∈ ((goodSetBad V).support : Set X) ↔ _
  rw [goodSetBad, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem logFirstStage_noetherianSpace {d : ℕ} (hX : ExcellentHypotheses d X) :
    TopologicalSpace.NoetherianSpace X := by
  have : IsLocallyNoetherian X :=
    ⟨fun U => Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U⟩
  have : CompactSpace X := hX.1
  have : AlgebraicGeometry.IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  infer_instance

theorem logFirstStage_eq_of_specializes {x : X} (hx : closure {x} ∈ irreducibleComponents X)
    {y : X} (h : y ⤳ x) : y = x := by
  have h1 : closure {x} ⊆ closure {y} := specializes_iff_closure_subset.mp h
  have h2 : closure {y} ⊆ closure {x} := hx.2 isIrreducible_singleton.closure h1
  exact (h.antisymm (specializes_iff_closure_subset.mpr h2)).eq

theorem logFirstStage_closure_mem {x : X} (hx : ∀ y : X, y ⤳ x → y = x) :
    closure {x} ∈ irreducibleComponents X := by
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hZc : IsClosed (irreducibleComponent x) := isClosed_of_mem_irreducibleComponents _ hZ
  have hg := hZ.1.isGenericPoint_genericPoint_closure
  rw [hZc.closure_eq] at hg
  have hηx : hZ.1.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hg.def]
    exact mem_irreducibleComponent
  have heq := hx _ hηx
  rw [← heq, hg.def]
  exact hZ

theorem logFirstStage_closure_fromSpec_mem (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U))
    (hp : p.asIdeal ∈ minimalPrimes Γ(X, U)) :
    closure {U.2.fromSpec p} ∈ irreducibleComponents X := by
  apply logFirstStage_closure_mem
  intro y hy
  have hyU : y ∈ ((U.1 : X.Opens) : Set X) :=
    hy.mem_open U.1.2 (logFirstStage_fromSpec_mem U p)
  rw [← U.2.range_fromSpec] at hyU
  obtain ⟨q, rfl⟩ := hyU
  have := U.2.isOpenImmersion_fromSpec
  have hq : (q : PrimeSpectrum Γ(X, U)) ⤳ p :=
    (U.2.fromSpec.isOpenEmbedding.isInducing.specializes_iff).1 hy
  have hq' : (q : PrimeSpectrum Γ(X, U)).asIdeal ≤ p.asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).2 hq
  have hle : p.asIdeal ≤ (q : PrimeSpectrum Γ(X, U)).asIdeal := hp.2 ⟨q.isPrime, bot_le⟩ hq'
  have : (q : PrimeSpectrum Γ(X, U)) = p := PrimeSpectrum.ext (le_antisymm hq' hle)
  rw [this]

theorem logFirstStage_annihilates [IsReduced X] (U : X.affineOpens) [Nontrivial Γ(X, U)]
    {Z : Set X} {c : Γ(X, U)}
    (hc : c ∈ (Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (⋃₀ (irreducibleComponents X \ {Z})))).ideal U) :
    ∃ P ∈ minimalPrimes Γ(X, U), ∀ y ∈ P, c * y = 0 := by
  classical
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hc
  have hcP : ∀ p : PrimeSpectrum Γ(X, U), p.asIdeal ∈ minimalPrimes Γ(X, U) →
      closure {U.2.fromSpec p} ≠ Z → c ∈ p.asIdeal := by
    intro p hp hne
    refine (PrimeSpectrum.mem_vanishingIdeal _ _).1 hc p ?_
    show U.2.fromSpec p ∈ closure (⋃₀ (irreducibleComponents X \ {Z}))
    exact subset_closure ⟨closure {U.2.fromSpec p},
      ⟨logFirstStage_closure_fromSpec_mem U p hp, hne⟩, subset_closure rfl⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X, U)
  obtain ⟨P₁, hP₁, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal Γ(X, U))) (J := m)
    bot_le
  obtain ⟨P₀, hP₀, hP₀Z⟩ : ∃ P₀ ∈ minimalPrimes Γ(X, U), ∀ p : PrimeSpectrum Γ(X, U),
      p.asIdeal ∈ minimalPrimes Γ(X, U) → closure {U.2.fromSpec p} = Z → p.asIdeal = P₀ := by
    by_cases hex : ∃ p : PrimeSpectrum Γ(X, U), p.asIdeal ∈ minimalPrimes Γ(X, U) ∧
        closure {U.2.fromSpec p} = Z
    · obtain ⟨p, hp, hpZ⟩ := hex
      refine ⟨p.asIdeal, hp, fun p' _ hp'Z => ?_⟩
      have h1 : IsGenericPoint (U.2.fromSpec p') Z := hp'Z
      have h2 : IsGenericPoint (U.2.fromSpec p) Z := hpZ
      have := U.2.isOpenImmersion_fromSpec
      rw [U.2.fromSpec.isOpenEmbedding.injective (h1.eq h2)]
    · push Not at hex
      exact ⟨P₁, hP₁, fun p hp hpZ => absurd hpZ (hex p hp)⟩
  refine ⟨P₀, hP₀, fun y hy => ?_⟩
  have hrad : c * y ∈ sInf (minimalPrimes Γ(X, U)) := by
    rw [Ideal.mem_sInf]
    intro P hP
    by_cases hPZ : closure {U.2.fromSpec ⟨P, hP.1.1⟩} = Z
    · have := hP₀Z ⟨P, hP.1.1⟩ hP hPZ
      simp only at this
      rw [this]
      exact Ideal.mul_mem_left _ _ hy
    · exact Ideal.mul_mem_right _ _ (hcP ⟨P, hP.1.1⟩ hP hPZ)
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hrad
  obtain ⟨n, hn⟩ := hrad
  exact IsReduced.eq_zero _ ⟨n, by simpa using hn⟩

end Scheme

section Scheme2

theorem logFirstStage_component_eq (U : X.affineOpens) (x : X) (hxU : x ∈ U.1)
    [IsDomain (X.presheaf.stalk x)] {Z : Set X} (hZ : Z ∈ irreducibleComponents X) (hxZ : x ∈ Z) :
    Z = closure {(U.2.fromSpec
      ⟨RingHom.ker (X.presheaf.germ U.1 x hxU).hom, RingHom.ker_isPrime _⟩)} := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  set K : PrimeSpectrum Γ(X, U) :=
    ⟨RingHom.ker (X.presheaf.germ U.1 x hxU).hom, RingHom.ker_isPrime _⟩ with hK
  have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  have hg := hZ.1.isGenericPoint_genericPoint_closure
  rw [hZc.closure_eq] at hg
  set η := hZ.1.genericPoint with hη
  have hηx : η ⤳ x := by
    rw [specializes_iff_mem_closure, hg.def]
    exact hxZ
  have hηU : η ∈ ((U.1 : X.Opens) : Set X) := hηx.mem_open U.1.2 hxU
  rw [← U.2.range_fromSpec] at hηU
  obtain ⟨q, hq⟩ := hηU
  have hcomp : closure {η} ∈ irreducibleComponents X := by
    rw [hg.def]
    exact hZ
  set px := U.2.primeIdealOf ⟨x, hxU⟩ with hpx'
  have hpx : U.2.fromSpec px = x := U.2.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hqpx : (q : PrimeSpectrum Γ(X, U)).asIdeal ≤ px.asIdeal := by
    have h1 : (q : PrimeSpectrum Γ(X, U)) ⤳ px :=
      (U.2.fromSpec.isOpenEmbedding.isInducing.specializes_iff).1 (by rw [hq, hpx]; exact hηx)
    exact (PrimeSpectrum.le_iff_specializes _ _).2 h1
  have hKq : K.asIdeal ≤ (q : PrimeSpectrum Γ(X, U)).asIdeal := by
    intro a ha
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : (U.1 : X.Opens))
    have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) px.asIdeal :=
      U.2.isLocalization_stalk ⟨x, hxU⟩
    obtain ⟨⟨s, hs⟩, hsa⟩ :=
      (IsLocalization.map_eq_zero_iff px.asIdeal.primeCompl (X.presheaf.stalk x) a).1 ha
    have hsq : s ∉ (q : PrimeSpectrum Γ(X, U)).asIdeal := fun h => hs (hqpx h)
    have h0 : s * a ∈ (q : PrimeSpectrum Γ(X, U)).asIdeal := by
      rw [hsa]
      exact Ideal.zero_mem _
    exact ((q : PrimeSpectrum Γ(X, U)).isPrime.mem_or_mem h0).resolve_left hsq
  have hKη : U.2.fromSpec K ⤳ η := by
    rw [← hq]
    exact (U.2.fromSpec.isOpenEmbedding.isInducing.specializes_iff).2
      ((PrimeSpectrum.le_iff_specializes _ _).1 hKq)
  have heq := logFirstStage_eq_of_specializes hcomp hKη
  rw [heq]
  exact hg.def.symm

theorem logFirstStage_Ic_not_le {d : ℕ} (hX : ExcellentHypotheses d X) (U : X.affineOpens)
    (x : X) (hxU : x ∈ U.1) [IsDomain (X.presheaf.stalk x)] :
    ¬ (logComponentsIdeal X).ideal U ≤ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal := by
  intro hle
  set Z := irreducibleComponent x with hZdef
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hsub : Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (⋃₀ (irreducibleComponents X \ {Z}))) ≤
        logComponentsIdeal X :=
    le_iSup₂_of_le (f := fun Z (_ : Z ∈ irreducibleComponents (X : Type u)) =>
      Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure (⋃₀ (irreducibleComponents (X : Type u) \ {Z}))))
      Z hZ le_rfl
  have h1 := (Scheme.IdealSheafData.ideal_mono hsub U).trans hle
  rw [logFirstStage_le_iff_mem_support, U.2.fromSpec_primeIdealOf] at h1
  have h2 : x ∈ closure (⋃₀ (irreducibleComponents X \ {Z})) := by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
    exact h1
  have := logFirstStage_noetherianSpace hX
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcl : IsClosed (⋃₀ (irreducibleComponents X \ {Z})) :=
    Set.sUnion_eq_biUnion (s := irreducibleComponents X \ {Z}) ▸
      (hfin.subset Set.diff_subset).isClosed_biUnion fun s hs =>
        isClosed_of_mem_irreducibleComponents s hs.1
  rw [hcl.closure_eq] at h2
  obtain ⟨Z', ⟨hZ', hne⟩, hxZ'⟩ := h2
  apply hne
  rw [Set.mem_singleton_iff, logFirstStage_component_eq U x hxU hZ' hxZ',
    logFirstStage_component_eq U x hxU (Z := Z) hZ mem_irreducibleComponent]

theorem logFirstStage_Ic_le_span [IsReduced X] (U : X.affineOpens) :
    (logComponentsIdeal X).ideal U ≤ Ideal.span {c | c ∈ (logComponentsIdeal X).ideal U ∧
      ∃ P ∈ minimalPrimes Γ(X, U), ∀ y ∈ P, c * y = 0} := by
  rcases subsingleton_or_nontrivial Γ(X, U) with hs | hs
  · intro c _
    rw [Subsingleton.elim c 0]
    exact Ideal.zero_mem _
  · have e : logComponentsIdeal X = sSup ((fun Z => Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure (⋃₀ (irreducibleComponents (X : Type u) \ {Z})))) ''
          irreducibleComponents (X : Type u)) := by
      rw [sSup_image]
      rfl
    have hle : ∀ Z ∈ irreducibleComponents (X : Type u), (Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure (⋃₀ (irreducibleComponents (X : Type u) \ {Z})))).ideal U ≤
          Ideal.span {c | c ∈ (logComponentsIdeal X).ideal U ∧
            ∃ P ∈ minimalPrimes Γ(X, U), ∀ y ∈ P, c * y = 0} := by
      intro Z hZ c hc
      refine Ideal.subset_span ⟨?_, logFirstStage_annihilates U hc⟩
      exact Scheme.IdealSheafData.ideal_mono (le_iSup₂_of_le (f := fun Z
        (_ : Z ∈ irreducibleComponents (X : Type u)) => Scheme.IdealSheafData.vanishingIdeal
          (TopologicalSpace.Closeds.closure (⋃₀ (irreducibleComponents (X : Type u) \ {Z}))))
        Z hZ le_rfl) U hc
    conv_lhs => rw [e]
    rw [Scheme.IdealSheafData.ideal_sSup, sSup_apply]
    refine iSup_le fun ⟨f, hf⟩ => ?_
    obtain ⟨I, ⟨Z, hZ, rfl⟩, rfl⟩ := hf
    exact hle Z hZ

theorem logFirstStage_affine_J {m : ℕ} {Wb : X.IdealSheafData} {H : Fin m → X.IdealSheafData}
    {Ic : X.IdealSheafData} (st : Stage X) (h : st.r = m + 2)
    (hJ : ∀ l : Fin st.r → ℤ, st.J l = logFirstStageIdeal Wb H Ic (fun i => l (Fin.cast h.symm i)))
    (U : X.affineOpens) (l : Fin st.r → ℤ) :
    (st.affine U).J l =
      ∏ i, logFirstStageIdeals Wb H Ic U (Fin.cast h i) ^ logFirstStageExp (l i) := by
  show (st.J l).ideal U = _
  rw [hJ, logFirstStageIdeal_ideal]
  exact Fintype.prod_equiv (finCongr h.symm) _ _ fun i => by simp

theorem logFirstStageIdeals_zero {m : ℕ} (Wb : X.IdealSheafData) (H : Fin m → X.IdealSheafData)
    (Ic : X.IdealSheafData) (U : X.affineOpens) : logFirstStageIdeals Wb H Ic U 0 = Wb.ideal U := by
  simp [logFirstStageIdeals]

theorem logFirstStageIdeals_mid {m : ℕ} (Wb : X.IdealSheafData) (H : Fin m → X.IdealSheafData)
    (Ic : X.IdealSheafData) (U : X.affineOpens) (j : Fin m) :
    logFirstStageIdeals Wb H Ic U j.succ.castSucc = (H j).ideal U := by
  simp [logFirstStageIdeals]

theorem logFirstStageIdeals_last {m : ℕ} (Wb : X.IdealSheafData) (H : Fin m → X.IdealSheafData)
    (Ic : X.IdealSheafData) (U : X.affineOpens) :
    logFirstStageIdeals Wb H Ic U (Fin.last (m + 1)) = Ic.ideal U := by
  simp [logFirstStageIdeals, ← Fin.succ_last]

theorem logFirstStage_fin_cases {m : ℕ} {P : Fin (m + 2) → Prop} (h0 : P 0)
    (hmid : ∀ j : Fin m, P j.succ.castSucc) (hlast : P (Fin.last (m + 1))) : ∀ i, P i := by
  intro i
  refine Fin.cases h0 (fun i' => ?_) i
  refine Fin.lastCases ?_ (fun j => ?_) i'
  · rw [Fin.succ_last]; exact hlast
  · rw [Fin.succ_castSucc]; exact hmid j

end Scheme2

theorem logFirstStage_axioms {p₀ d : ℕ} {U₀ : X.Opens} {m : ℕ} {H : Fin m → X.IdealSheafData}
    {U₁ : X.Opens} (hD : LogFirstStageData p₀ d X U₀ H U₁) (st : Stage X) (h : st.r = m + 2)
    (hJ : ∀ l : Fin st.r → ℤ, st.J l =
      logFirstStageIdeal (goodSetBad U₁) H (logComponentsIdeal X) (fun i => l (Fin.cast h.symm i)))
    (hlam : ∀ i, st.lam i = -2) (U : X.affineOpens) :
    (st.affine U).S1 ∧ (st.affine U).S2 ∧ (st.affine U).S3 ∧
      (st.affine U).S4 (primesIn (U₀ : Set X) U) ∧ (st.affine U).S5 ∧
      (st.affine U).S7 ((goodSetBad U₀).ideal U) := by
  have hJ' := logFirstStage_affine_J st h hJ U
  have hlam' : ∀ i, (st.affine U).lam i = -2 := hlam
  have : IsReduced X := hD.excellent.2.1
  have : IsNoetherianRing Γ(X, U) :=
    Excellent.isNoetherianRing_affineOpen_of_excellent hD.excellent.2.2.1 U
  have hidx : ∀ i : Fin (m + 2), logFirstStageIdeals (goodSetBad U₁) H (logComponentsIdeal X) U
      (Fin.cast h (Fin.cast h.symm i)) = logFirstStageIdeals (goodSetBad U₁) H (logComponentsIdeal X) U i :=
    fun i => by simp

  have hpt : ∀ p : PrimeSpectrum Γ(X, U), (U.2.fromSpec p ∈ U₀ →
      ∀ i, ¬ logFirstStageIdeals (goodSetBad U₁) H (logComponentsIdeal X) U i ≤ p.asIdeal) ∧
      ((∀ i, ¬ logFirstStageIdeals (goodSetBad U₁) H (logComponentsIdeal X) U i ≤ p.asIdeal) →
        U.2.fromSpec p ∈ U₀) := by
    intro p
    have hxU := logFirstStage_fromSpec_mem U p
    constructor
    · intro hx0
      have hx1 : U.2.fromSpec p ∈ U₁ := hD.le hx0
      have hgood := (hD.good_iff _).1 hx1
      refine logFirstStage_fin_cases ?_ (fun j => ?_) ?_
      · rw [logFirstStageIdeals_zero, logFirstStage_le_iff_mem_support,
          logFirstStage_mem_support_goodSetBad]
        exact fun h' => h' hx1
      · rw [logFirstStageIdeals_mid, logFirstStage_le_iff_mem_support]
        exact (hgood.2.2 _ specializes_rfl).1 hx0 j
      · rw [logFirstStageIdeals_last]
        have : IsRegularLocalRing (X.presheaf.stalk (U.2.fromSpec p)) := hgood.1
        have : IsDomain (X.presheaf.stalk (U.2.fromSpec p)) := IsRegularLocalRing.isDomain _
        have hp : U.2.primeIdealOf ⟨U.2.fromSpec p, hxU⟩ = p := by
          have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
          apply U.2.fromSpec.isOpenEmbedding.injective
          exact U.2.fromSpec_primeIdealOf ⟨_, hxU⟩
        have := logFirstStage_Ic_not_le hD.excellent U (U.2.fromSpec p) hxU
        rwa [hp] at this
    · intro hall
      have hx1 : U.2.fromSpec p ∈ U₁ := by
        have := hall 0
        rwa [logFirstStageIdeals_zero, logFirstStage_le_iff_mem_support,
          logFirstStage_mem_support_goodSetBad, not_not] at this
      have hgood := (hD.good_iff _).1 hx1
      refine (hgood.2.2 _ specializes_rfl).2 fun j => ?_
      have := hall j.succ.castSucc
      rwa [logFirstStageIdeals_mid, logFirstStage_le_iff_mem_support] at this
  refine ⟨logFirstStage_S1 hJ', logFirstStage_S2 hJ' hlam', ?_, ?_, logFirstStage_S5 hJ', ?_⟩
  · refine logFirstStage_S3 hJ' hlam' (Fin.cast h.symm (Fin.last (m + 1))) ?_
    rw [hidx, logFirstStageIdeals_last]
    exact logFirstStage_Ic_le_span U
  · refine logFirstStage_S4 hJ' _ fun P hP => ?_
    obtain ⟨x, hx0, rfl⟩ := hP
    refine ⟨(U.2.primeIdealOf x).isPrime, fun i => ?_⟩
    have h1 := (hpt (U.2.primeIdealOf x)).1 (by rw [U.2.fromSpec_primeIdealOf]; exact hx0)
    exact h1 _
  · intro q hq hτ
    have hqp : q.IsPrime := hq.1
    have hno := logFirstStage_not_le_comap hJ' hlam' q hqp hq.2.2 hτ
    let p : PrimeSpectrum Γ(X, U) := ⟨q.comap (algebraMap Γ(X, U) (st.affine U).algebra),
      Ideal.comap_isPrime _ _⟩
    have hx0 : U.2.fromSpec p ∈ U₀ := (hpt p).2 fun i => by
      have := hno (Fin.cast h.symm i)
      rwa [hidx] at this
    intro hle
    have h2 : (goodSetBad U₀).ideal U ≤ p.asIdeal := hle
    rw [logFirstStage_le_iff_mem_support, logFirstStage_mem_support_goodSetBad] at h2
    exact h2 hx0

theorem logFirstStage_tau_ne_zero {R : Type*} [CommRing R] {r : ℕ} (st : AffineStage R r)
    (q : Ideal st.algebra) [q.IsPrime] (j : Fin r) :
    algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ≠ 0 := by
  intro h0
  obtain ⟨⟨s, hs⟩, hsτ⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).1 h0
  apply hs
  have h1 : (s : Laurent R r) * Laurent.tau j = 0 := by
    have := congrArg Subtype.val hsτ
    simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero] at this
    exact this
  have h2 : (s : Laurent R r) = 0 := by
    have e : (s : Laurent R r) = (s : Laurent R r) * Laurent.tau j *
        Laurent.monomial (-(Pi.single j 1 : Fin r → ℤ)) 1 := by
      simp only [Laurent.tau, Laurent.monomial, mul_assoc, AddMonoidAlgebra.single_mul_single,
        add_neg_cancel, mul_one]
      rw [← AddMonoidAlgebra.one_def, mul_one]
    rw [e, h1, zero_mul]
  have : s = 0 := Subtype.ext h2
  rw [this]
  exact q.zero_mem

theorem logFirstStage_infinite_residueField {R : Type*} [CommRing R] {r : ℕ}
    (st : AffineStage R r) (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) :
    Infinite (ResidueField (Localization.AtPrime q)) := by
  classical
  obtain ⟨g, hg, hgq⟩ := hq.2.2
  have hlam : st.lam ≠ 0 := st.lam_ne
  refine Infinite.of_injective (fun n : ℕ =>
    IsLocalRing.residue (Localization.AtPrime q) (algebraMap _ _ g) ^ n) ?_
  intro n k hnk
  by_contra hne
  have hmem : g ^ n - g ^ k ∈ q := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q,
      ← IsLocalRing.residue_eq_zero_iff]
    simp only [RingHom.map_sub, RingHom.map_pow]
    simp only at hnk
    rw [hnk, sub_self]
  have hcoef : (g : Laurent R r) = Laurent.monomial st.lam ((g : Laurent R r).coeff st.lam) :=
    logFirstStage_eq_monomial hg
  set a := (g : Laurent R r).coeff st.lam
  have hpow : ∀ t : ℕ, ((g ^ t : st.algebra) : Laurent R r) = Laurent.monomial (t • st.lam) (a ^ t) :=
    fun t => by
      rw [SubmonoidClass.coe_pow, hcoef, Laurent.monomial, AddMonoidAlgebra.single_pow]
      rfl
  have hne' : k • st.lam ≠ n • st.lam := by
    intro he
    apply hne
    by_contra hnk'
    apply hlam
    have h2 : ((k : ℤ) - n) • st.lam = 0 := by
      rw [sub_smul, natCast_zsmul, natCast_zsmul, he, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (by omega)
  have hc : Laurent.component ((g ^ n - g ^ k : st.algebra) : Laurent R r) (n • st.lam) =
      ((g ^ n : st.algebra) : Laurent R r) := by
    rw [Laurent.component, AddSubgroupClass.coe_sub, hpow, hpow, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, logFirstStage_coeff_monomial_self]
    rw [show (Laurent.monomial (k • st.lam) (a ^ k) : Laurent R r).coeff (n • st.lam) = 0 by
      rw [Laurent.monomial, AddMonoidAlgebra.coeff_single]
      first
        | exact Finsupp.single_eq_of_ne hne'
        | exact Finsupp.single_eq_of_ne (Ne.symm hne'), sub_zero]
  have hmem' := hq.2.1 _ hmem (n • st.lam)
    (st.algebra_isGraded _ (g ^ n - g ^ k).2 (n • st.lam))
  have e : (⟨_, st.algebra_isGraded _ (g ^ n - g ^ k).2 (n • st.lam)⟩ : st.algebra) = g ^ n :=
    Subtype.ext hc
  rw [e] at hmem'
  exact hgq (hq.1.mem_of_pow_mem n hmem')

theorem logFirstStage_V12 {p₀ d : ℕ} {U₀ : X.Opens} {m : ℕ} {H : Fin m → X.IdealSheafData}
    {U₁ : X.Opens} (hD : LogFirstStageData p₀ d X U₀ H U₁) (st : Stage X) (h : st.r = m + 2)
    (hJ : ∀ l : Fin st.r → ℤ, st.J l =
      logFirstStageIdeal (goodSetBad U₁) H (logComponentsIdeal X) (fun i => l (Fin.cast h.symm i)))
    (hlam : ∀ i, st.lam i = -2) (U : X.affineOpens) :
    logV12 p₀ d (st.affine U) {Fin.cast h.symm 0} := by
  classical
  obtain ⟨h1, h2, h3, -, -, -⟩ := logFirstStage_axioms hD st h hJ hlam U
  have hJ' := logFirstStage_affine_J st h hJ U
  set v : Fin st.r := Fin.cast h.symm 0 with hv
  intro q _ hq hact
  have hτ : (st.affine U).tauElem v ∈ q := by
    obtain ⟨j, hj, hjq⟩ := hact
    rw [Finset.mem_singleton] at hj
    rwa [hj] at hjq
  set O := Localization.AtPrime q
  set φ := algebraMap (st.affine U).algebra O
  have hR : IsExcellentRing Γ(X, U) := Excellent.isExcellentRing_affineOpen hD.excellent.2.2.1 U
  have : IsNoetherianRing Γ(X, U) := hR.1
  have hdim : ringKrullDim O ≤ (d : WithBot ℕ∞) :=
    ((Excellent.AffineStage.ringKrullDim_localization_le (st.affine U) h1 h2 h3 q hq).trans
      (ringKrullDim_affineOpen_le U)).trans hD.excellent.2.2.2
  have hdom : IsDomain O := (st.affine U).isDomain_localization h3 q hq.2.2
  have : Algebra.FiniteType Γ(X, U) (st.affine U).algebra := (Subalgebra.fg_iff_finiteType _).1 h1
  have hB : IsExcellentRing (st.affine U).algebra := excellentFiniteType_isExcellentRing hR
  have hexc : IsExcellentRing O := Excellent.isExcellentRing_localization q.primeCompl _ hB
  have : IsNoetherianRing O := hexc.1

  have hIv : logFirstStageIdeals (goodSetBad U₁) H (logComponentsIdeal X) U (Fin.cast h v) =
      (goodSetBad U₁).ideal U := by
    rw [hv, Fin.cast_cast, Fin.cast_eq_self, logFirstStageIdeals_zero]
  have hWmem : ∀ w ∈ (goodSetBad U₁).ideal U,
      Laurent.monomial (Pi.single v (-2)) w ∈ (st.affine U).algebra := fun w hw =>
    logFirstStage_monomial_mem _ (by
      rw [logFirstStage_J_single hJ', logFirstStageExp_neg_two, pow_one, hIv]; exact hw)
  have hWτ : ∀ w (hw : w ∈ (goodSetBad U₁).ideal U),
      algebraMap Γ(X, U) (st.affine U).algebra w =
        (st.affine U).tauElem v * ((st.affine U).tauElem v * ⟨_, hWmem w hw⟩) := by
    intro w hw
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, AffineStage.tauElem, Laurent.tau,
      Laurent.monomial, AddMonoidAlgebra.single_mul_single, one_mul]
    rw [← logFirstStage_monomial_zero_eq]
    simp only [Laurent.monomial]
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs <;> norm_num
  let p : PrimeSpectrum Γ(X, U) :=
    ⟨q.comap (algebraMap Γ(X, U) (st.affine U).algebra), Ideal.comap_isPrime _ _⟩
  have hWp : (goodSetBad U₁).ideal U ≤ p.asIdeal := fun w hw => by
    show algebraMap Γ(X, U) (st.affine U).algebra w ∈ q
    rw [hWτ w hw]
    exact q.mul_mem_right _ hτ
  have hx1 : U.2.fromSpec p ∉ U₁ := by
    have := (logFirstStage_le_iff_mem_support _ U p).1 hWp
    rwa [logFirstStage_mem_support_goodSetBad] at this
  have hxU := logFirstStage_fromSpec_mem U p
  obtain ⟨ℓ, hℓ, hℓp₀, hℓmem⟩ := hD.natCast_mem _ hx1
  have hℓU := hℓmem U hxU
  letI : Algebra Γ(X, U) (X.presheaf.stalk (U.2.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨U.2.fromSpec p, hxU⟩ : (U.1 : X.Opens))
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (U.2.fromSpec p)) p.asIdeal :=
    U.2.isLocalization_stalk' p hxU
  have hℓU' : ((ℓ : ℕ) : X.presheaf.stalk (U.2.fromSpec p)) ∈
      Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk (U.2.fromSpec p)))
        ((goodSetBad U₁).ideal U) := hℓU
  obtain ⟨⟨⟨w, hw⟩, ⟨s, hs⟩⟩, he⟩ :=
    (IsLocalization.mem_map_algebraMap_iff p.asIdeal.primeCompl _).1 hℓU'
  have hz : algebraMap Γ(X, U) (X.presheaf.stalk (U.2.fromSpec p)) ((ℓ : Γ(X, U)) * s - w) = 0 := by
    simp only at he
    rw [map_sub, map_mul, map_natCast, he, sub_self]
  obtain ⟨⟨t, ht⟩, htz⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ _).1 hz
  have hts : t * s ∉ p.asIdeal := fun hm => (p.isPrime.mem_or_mem hm).elim ht hs
  have htw : t * w ∈ (goodSetBad U₁).ideal U := Ideal.mul_mem_left _ _ hw
  have hrel : algebraMap Γ(X, U) (st.affine U).algebra (t * s) * (ℓ : (st.affine U).algebra) =
      algebraMap Γ(X, U) (st.affine U).algebra (t * w) := by
    rw [← map_natCast (algebraMap Γ(X, U) (st.affine U).algebra) ℓ, ← map_mul]
    congr 1
    linear_combination htz
  have hunit : IsUnit (φ (algebraMap Γ(X, U) (st.affine U).algebra (t * s))) :=
    IsLocalization.map_units O (⟨_, hts⟩ : q.primeCompl)
  have hℓτ : ((ℓ : ℕ) : O) ∈ Ideal.span {φ ((st.affine U).tauElem v)} := by
    rw [← map_natCast φ ℓ]
    refine (Ideal.unit_mul_mem_iff_mem _ hunit).1 ?_
    rw [← map_mul, hrel, hWτ _ htw, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hτm : φ ((st.affine U).tauElem v) ∈ maximalIdeal O :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff O q _).2 hτ
  have hℓm : ((ℓ : ℕ) : O) ∈ maximalIdeal O :=
    (Ideal.span_singleton_le_iff_mem _).2 hτm hℓτ
  have hchar : ringChar (ResidueField O) = ℓ := by
    have h0 : ((ℓ : ℕ) : ResidueField O) = 0 := by
      rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff]
      exact hℓm
    rcases hℓ.eq_one_or_self_of_dvd _ (ringChar.dvd h0) with h1' | h1'
    · exact absurd h1' CharP.ringChar_ne_one
    · exact h1'
  have hfam : ∀ j : {j : Fin st.r // j ∈ ({v} : Finset (Fin st.r)) ∧ (st.affine U).tauElem j ∈ q},
      j.1 = v := fun j => Finset.mem_singleton.1 j.2.1
  refine ⟨⟨hdom, hexc, hdim.trans (by exact_mod_cast Nat.le_succ d),
    ⟨⟨v, Finset.mem_singleton_self v, hτ⟩⟩, logFirstStage_infinite_residueField _ q hq,
    by rw [hchar]; exact hℓ, by rw [hchar]; exact hℓp₀, fun j => ?_, fun j => ?_, ?_⟩, hdim⟩
  · rw [hchar]
    show _ ∈ Ideal.span {φ ((st.affine U).tauElem j.1)}
    rw [hfam j]
    exact hℓτ
  · show φ ((st.affine U).tauElem j.1) ∈ maximalIdeal O
    rw [hfam j]
    exact hτm
  · have hrange : Set.range (logVerticalFamily (st.affine U) {v} q) = {φ ((st.affine U).tauElem v)} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        show φ ((st.affine U).tauElem j.1) = _
        rw [hfam j]
      · rintro rfl
        exact ⟨⟨v, Finset.mem_singleton_self v, hτ⟩, rfl⟩
    have hcard : Fintype.card {j : Fin st.r // j ∈ ({v} : Finset (Fin st.r)) ∧
        (st.affine U).tauElem j ∈ q} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨v, Finset.mem_singleton_self v, hτ⟩, fun j => Subtype.ext (hfam j)⟩
    rw [hrange, hcard, Nat.cast_one]
    have hnz : φ ((st.affine U).tauElem v) ∈ nonZeroDivisors O :=
      mem_nonZeroDivisors_of_ne_zero (logFirstStage_tau_ne_zero _ q v)
    exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors hnz
      (IsLocalRing.maximalIdeal_height_eq_ringKrullDim) hτm

section Chart

variable {R : Type*} [CommRing R] {r : ℕ}

theorem logFirstStage_algebraMap_eq_tau_sq {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (i : Fin r) {c : R} (hc : c ∈ I i) :
    ∃ hm : Laurent.monomial (Pi.single i (-2)) c ∈ st.algebra,
      algebraMap R st.algebra c = st.tauElem i ^ 2 * ⟨_, hm⟩ := by
  refine ⟨logFirstStage_monomial_mem st (by
    rw [logFirstStage_J_single hJ, logFirstStageExp_neg_two, pow_one]; exact hc), ?_⟩
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap,
    AffineStage.tauElem, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, one_mul]
  rw [← logFirstStage_monomial_zero_eq]
  simp only [Laurent.monomial]
  congr 1
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply]
  split_ifs <;> simp

theorem logFirstStage_tau_mem_iff {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (hlam : ∀ i, st.lam i = -2)
    (q : Ideal st.algebra) [hq : q.IsPrime] (hgood : IsGoodPrime st.lam q) (i : Fin r) :
    st.tauElem i ∈ q ↔ I i ≤ q.comap (algebraMap R st.algebra) := by
  constructor
  · intro hτ c hc
    obtain ⟨hm, he⟩ := logFirstStage_algebraMap_eq_tau_sq hJ i hc
    show algebraMap R st.algebra c ∈ q
    rw [he]
    exact q.mul_mem_right _ (q.pow_mem_of_mem hτ 2 two_pos)
  · intro hle
    by_contra hτ
    obtain ⟨c, hc, hcq⟩ := logFirstStage_exists_gen hJ hlam q hgood i
    obtain ⟨hm, he⟩ := logFirstStage_algebraMap_eq_tau_sq hJ i hc
    have h1 : algebraMap R st.algebra c ∈ q := hle hc
    rw [he] at h1
    rcases hq.mem_or_mem h1 with h2 | h2
    · exact hτ (hq.mem_of_pow_mem 2 h2)
    · exact hcq (logFirstStage_mem_neg.2 ⟨_, h2, rfl⟩)

end Chart

section Transfer

variable {A : Type*} [CommRing A] {r : ℕ}

theorem logFirstStage_chart_tauInv_mem (T : Finset (Fin r)) (z : Fin r → A) {i : Fin r}
    (hi : i ∉ T) :
    (Laurent.monomial (-(Pi.single i 1 : Fin r → ℤ)) 1 : Laurent A r) ∈ firstStageChart T z :=
  Algebra.subset_adjoin (Or.inr ⟨i, by simpa using hi, rfl⟩)

theorem logFirstStage_chart_single_mem_of_not_mem (T : Finset (Fin r)) (z : Fin r → A) {i : Fin r}
    (hi : i ∉ T) (t : ℤ) (β : A) :
    (Laurent.monomial (Pi.single i t) β : Laurent A r) ∈ firstStageChart T z := by
  have e : (Laurent.monomial (Pi.single i t) β : Laurent A r) =
      algebraMap A (Laurent A r) β * (Laurent.tau i) ^ t.toNat *
        (Laurent.monomial (-(Pi.single i 1 : Fin r → ℤ)) 1) ^ (-t).toNat := by
    rw [← logFirstStage_monomial_zero_eq]
    simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, Pi.zero_apply,
      smul_eq_mul]
    split_ifs <;> simp <;> omega
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ β)
    (Subalgebra.pow_mem _ (firstStageChartTau T z i).2 _))
    (Subalgebra.pow_mem _ (logFirstStage_chart_tauInv_mem T z hi) _)

theorem logFirstStage_chart_single_mem (T : Finset (Fin r)) (z : Fin r → A) (i : Fin r) (t : ℤ)
    (β : A) :
    (Laurent.monomial (Pi.single i t) (β * z i ^ logFirstStageExp t) : Laurent A r) ∈
      firstStageChart T z := by
  have e : (Laurent.monomial (Pi.single i t) (β * z i ^ logFirstStageExp t) : Laurent A r) =
      algebraMap A (Laurent A r) β * (firstStageChartV T z i : Laurent A r) ^ logFirstStageExp t *
        (Laurent.tau i) ^ (t + 2 * logFirstStageExp t).toNat := by
    rw [← logFirstStage_monomial_zero_eq]
    simp only [firstStageChartV, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
      one_pow, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply, smul_eq_mul]
    split_ifs
    · simp only [nsmul_eq_mul, mul_one, zero_add]
      unfold logFirstStageExp
      omega
    · simp
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ β)
    (Subalgebra.pow_mem _ (firstStageChartV T z i).2 _))
    (Subalgebra.pow_mem _ (firstStageChartTau T z i).2 _)

def logFirstStageChartIdeal (T : Finset (Fin r)) (z : Fin r → A) (i : Fin r) : Ideal A :=
  if i ∈ T then Ideal.span {z i} else ⊤

theorem logFirstStage_chart_coord_mem (T : Finset (Fin r)) (z : Fin r → A) (i : Fin r) (t : ℤ)
    {α : A} (hα : α ∈ logFirstStageChartIdeal T z i ^ logFirstStageExp t) :
    (Laurent.monomial (Pi.single i t) α : Laurent A r) ∈ firstStageChart T z := by
  unfold logFirstStageChartIdeal at hα
  split_ifs at hα with hi
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hα
    obtain ⟨β, rfl⟩ := hα
    exact logFirstStage_chart_single_mem T z i t β
  · exact logFirstStage_chart_single_mem_of_not_mem T z hi t α

theorem logFirstStage_chart_prod_mem (T : Finset (Fin r)) (z : Fin r → A) (l : Fin r → ℤ)
    (s : Finset (Fin r)) :
    ∀ α ∈ ∏ k ∈ s, logFirstStageChartIdeal T z k ^ logFirstStageExp (l k),
      (Laurent.monomial (∑ k ∈ s, Pi.single k (l k)) α : Laurent A r) ∈ firstStageChart T z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α _
    rw [Finset.sum_empty, logFirstStage_monomial_zero_eq]
    exact Subalgebra.algebraMap_mem _ α
  | insert k s hk ih =>
    intro α hα
    rw [Finset.prod_insert hk] at hα
    rw [Finset.sum_insert hk]
    refine Submodule.mul_induction_on hα ?_ ?_
    · intro a ha b hb
      rw [logFirstStage_monomial_mul]
      exact Subalgebra.mul_mem _ (logFirstStage_chart_coord_mem T z k _ ha) (ih b hb)
    · intro x y hx hy
      rw [logFirstStage_monomial_add]
      exact Subalgebra.add_mem _ hx hy

end Transfer

section Transfer2

variable {R : Type*} [CommRing R] {r : ℕ} {A : Type*} [CommRing A] [Algebra R A]

theorem logFirstStage_map_prod_le {ι : Type*} (f : R →+* A) (s : Finset ι) (I : ι → Ideal R)
    (K : ι → Ideal A) (h : ∀ i ∈ s, Ideal.map f (I i) ≤ K i) :
    Ideal.map f (∏ i ∈ s, I i) ≤ ∏ i ∈ s, K i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem logFirstStage_map_mem_chart {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (T : Finset (Fin r)) (z : Fin r → A)
    (hI : ∀ i, Ideal.map (algebraMap R A) (I i) ≤ logFirstStageChartIdeal T z i)
    (b : st.algebra) :
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R A) (b : Laurent R r) ∈
      firstStageChart T z := by
  classical
  rw [logFirstStage_sum_component (b : Laurent R r), map_sum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  rw [show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R A)
      (Laurent.monomial l ((b : Laurent R r).coeff l)) =
        Laurent.monomial l (algebraMap R A ((b : Laurent R r).coeff l)) from
    AddMonoidAlgebra.mapRingHom_single _ _ _]
  have h1 : (b : Laurent R r).coeff l ∈ ∏ k, I k ^ logFirstStageExp (l k) := by
    rw [← hJ]; exact b.2 l
  have hmem := logFirstStage_map_prod_le (algebraMap R A) Finset.univ
    (fun k => I k ^ logFirstStageExp (l k))
    (fun k => logFirstStageChartIdeal T z k ^ logFirstStageExp (l k))
    (fun k _ => by rw [Ideal.map_pow]; exact Ideal.pow_right_mono (hI k) _)
    (Ideal.mem_map_of_mem _ h1)
  have := logFirstStage_chart_prod_mem T z l Finset.univ _ hmem
  rwa [Finset.univ_sum_single] at this

def logFirstStageChartMap {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (T : Finset (Fin r)) (z : Fin r → A)
    (hI : ∀ i, Ideal.map (algebraMap R A) (I i) ≤ logFirstStageChartIdeal T z i) :
    st.algebra →+* firstStageChart T z :=
  ((AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R A)).comp
    st.algebra.val.toRingHom).codRestrict (firstStageChart T z)
      (logFirstStage_map_mem_chart hJ T z hI)

theorem logFirstStageChartMap_coe {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (T : Finset (Fin r)) (z : Fin r → A)
    (hI : ∀ i, Ideal.map (algebraMap R A) (I i) ≤ logFirstStageChartIdeal T z i)
    (b : st.algebra) :
    (logFirstStageChartMap hJ T z hI b : Laurent A r) =
      AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R A) (b : Laurent R r) := rfl

theorem logFirstStageChartMap_algebraMap {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (T : Finset (Fin r)) (z : Fin r → A)
    (hI : ∀ i, Ideal.map (algebraMap R A) (I i) ≤ logFirstStageChartIdeal T z i) (a : R) :
    logFirstStageChartMap hJ T z hI (algebraMap R st.algebra a) =
      algebraMap A (firstStageChart T z) (algebraMap R A a) := by
  apply Subtype.ext
  rw [logFirstStageChartMap_coe, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    ← logFirstStage_monomial_zero_eq, ← logFirstStage_monomial_zero_eq]
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

theorem logFirstStageChartMap_tau {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (T : Finset (Fin r)) (z : Fin r → A)
    (hI : ∀ i, Ideal.map (algebraMap R A) (I i) ≤ logFirstStageChartIdeal T z i) (j : Fin r) :
    logFirstStageChartMap hJ T z hI (st.tauElem j) = firstStageChartTau T z j := by
  apply Subtype.ext
  rw [logFirstStageChartMap_coe]
  show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R A) (Laurent.tau j) = Laurent.tau j
  simp [Laurent.tau, Laurent.monomial]

theorem logFirstStageChartMap_monomial {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (T : Finset (Fin r)) (z : Fin r → A)
    (hI : ∀ i, Ideal.map (algebraMap R A) (I i) ≤ logFirstStageChartIdeal T z i)
    {l : Fin r → ℤ} {a : R} (hm : Laurent.monomial l a ∈ st.algebra) :
    (logFirstStageChartMap hJ T z hI ⟨_, hm⟩ : Laurent A r) =
      Laurent.monomial l (algebraMap R A a) := by
  rw [logFirstStageChartMap_coe]
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

end Transfer2

section Transfer3

variable {R : Type*} [CommRing R] {r : ℕ} {A : Type*} [CommRing A] [Algebra R A]

theorem logFirstStage_chart_isLocalization {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (T : Finset (Fin r)) (z : Fin r → A)
    (hI : ∀ i, Ideal.map (algebraMap R A) (I i) ≤ logFirstStageChartIdeal T z i)
    (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p]
    (hnT : ∀ i ∉ T, ¬ I i ≤ p) (hT : ∀ i ∈ T, z i ∈ Ideal.map (algebraMap R A) (I i)) :
    letI := (logFirstStageChartMap hJ T z hI).toAlgebra
    IsLocalization (Submonoid.map (algebraMap R st.algebra) p.primeCompl) (firstStageChart T z) := by
  classical
  letI := (logFirstStageChartMap hJ T z hI).toAlgebra
  set Φ := logFirstStageChartMap hJ T z hI with hΦ
  have hΦa : ∀ a, Φ (algebraMap R st.algebra a) = algebraMap A _ (algebraMap R A a) :=
    logFirstStageChartMap_algebraMap hJ T z hI
  have hcoeA : ∀ α : A, ((algebraMap A (firstStageChart T z) α : firstStageChart T z) : Laurent A r) =
      Laurent.monomial 0 α := fun α => by
    rw [Subalgebra.coe_algebraMap, logFirstStage_monomial_zero_eq]
  have hc : ∀ i, i ∉ T → ∃ c ∈ I i, c ∉ p := fun i hi => SetLike.not_le_iff_exists.1 (hnT i hi)
  have hmemI : ∀ i t, logFirstStageExp t = 1 → ∀ c ∈ I i,
      Laurent.monomial (Pi.single i t) c ∈ st.algebra := fun i t ht c hc' =>
    logFirstStage_monomial_mem st (by rw [logFirstStage_J_single hJ, ht, pow_one]; exact hc')
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩⟩
    show IsUnit (Φ (algebraMap R st.algebra s))
    rw [hΦa]
    exact (IsLocalization.map_units A (⟨s, hs⟩ : p.primeCompl)).map _
  · intro c
    suffices key : ∀ (x : Laurent A r) (hx : x ∈ firstStageChart T z), ∃ (b : st.algebra) (s : R),
        s ∈ p.primeCompl ∧
          (⟨x, hx⟩ : firstStageChart T z) * Φ (algebraMap R st.algebra s) = Φ b by
      obtain ⟨b, s, hs, he⟩ := key c.1 c.2
      exact ⟨⟨b, ⟨_, ⟨s, hs, rfl⟩⟩⟩, he⟩
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, hi, rfl⟩
      · refine ⟨st.tauElem j, 1, p.primeCompl.one_mem, ?_⟩
        rw [map_one, map_one, mul_one, logFirstStageChartMap_tau]
        rfl
      · by_cases hj : j ∈ T
        · obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hzs⟩ :=
            (IsLocalization.mem_map_algebraMap_iff p.primeCompl A).1 (hT j hj)
          refine ⟨⟨_, hmemI j (-2) logFirstStageExp_neg_two a ha⟩, s, hs, ?_⟩
          apply Subtype.ext
          rw [Subalgebra.coe_mul, hΦa, hcoeA, logFirstStageChartMap_monomial]
          simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, add_zero]
          simp only at hzs
          rw [hzs]
        · obtain ⟨c, hcI, hcp⟩ := hc j hj
          obtain ⟨⟨r', s'⟩, hr⟩ := IsLocalization.mk'_surjective p.primeCompl (z j)
          have hzs : z j * algebraMap R A s' = algebraMap R A r' := by
            rw [← hr]; exact IsLocalization.mk'_spec A r' s'
          refine ⟨algebraMap R st.algebra r' * ⟨_, hmemI j (-2) logFirstStageExp_neg_two c hcI⟩,
            s' * c, p.primeCompl.mul_mem s'.2 hcp, ?_⟩
          apply Subtype.ext
          rw [Subalgebra.coe_mul, hΦa, hcoeA, map_mul Φ, Subalgebra.coe_mul, hΦa, hcoeA,
            logFirstStageChartMap_monomial]
          simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, add_zero, zero_add,
            map_mul]
          rw [← mul_assoc, hzs]
      · have hi' : i ∉ T := by simpa using hi
        obtain ⟨c, hcI, hcp⟩ := hc i hi'
        refine ⟨⟨_, hmemI i (-1) (by decide) c hcI⟩, c, hcp, ?_⟩
        apply Subtype.ext
        rw [Subalgebra.coe_mul, hΦa, hcoeA, logFirstStageChartMap_monomial]
        simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
        rw [← Pi.single_neg]
    | algebraMap α =>
      obtain ⟨⟨r', s'⟩, hr⟩ := IsLocalization.mk'_surjective p.primeCompl α
      refine ⟨algebraMap R st.algebra r', s', s'.2, ?_⟩
      have e1 : (⟨algebraMap A (Laurent A r) α, Subalgebra.algebraMap_mem _ α⟩ :
          firstStageChart T z) = algebraMap A (firstStageChart T z) α := rfl
      rw [e1, hΦa, hΦa, ← map_mul, ← hr, IsLocalization.mk'_spec]
    | add x y hx hy ihx ihy =>
      obtain ⟨b₁, s₁, hs₁, e₁⟩ := ihx
      obtain ⟨b₂, s₂, hs₂, e₂⟩ := ihy
      refine ⟨b₁ * algebraMap R st.algebra s₂ + b₂ * algebraMap R st.algebra s₁, s₁ * s₂,
        p.primeCompl.mul_mem hs₁ hs₂, ?_⟩
      have e3 : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : firstStageChart T z) = ⟨x, hx⟩ + ⟨y, hy⟩ :=
        rfl
      rw [e3, map_mul, map_mul, map_add, map_mul, map_mul, ← e₁, ← e₂]
      ring
    | mul x y hx hy ihx ihy =>
      obtain ⟨b₁, s₁, hs₁, e₁⟩ := ihx
      obtain ⟨b₂, s₂, hs₂, e₂⟩ := ihy
      refine ⟨b₁ * b₂, s₁ * s₂, p.primeCompl.mul_mem hs₁ hs₂, ?_⟩
      have e3 : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : firstStageChart T z) = ⟨x, hx⟩ * ⟨y, hy⟩ :=
        rfl
      rw [e3, map_mul, map_mul, map_mul, ← e₁, ← e₂]
      ring
  · intro b₁ b₂ he
    have he' : Φ (b₁ - b₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact he
    have hcoef : ∀ l, algebraMap R A (((b₁ - b₂ : st.algebra) : Laurent R r).coeff l) = 0 := by
      intro l
      have h1 := congrArg (fun y : firstStageChart T z => ((y : Laurent A r).coeff l)) he'
      simp only [logFirstStageChartMap_coe, AddMonoidAlgebra.coeff_mapRingHom,
        ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply] at h1
      exact h1
    choose s hsb using (fun l => (IsLocalization.map_eq_zero_iff p.primeCompl A _).1 (hcoef l) :
      ∀ l, ∃ m : p.primeCompl, (m : R) * (((b₁ - b₂ : st.algebra) : Laurent R r).coeff l) = 0)
    set F := (((b₁ - b₂ : st.algebra) : Laurent R r)).coeff.support
    set σ : R := ∏ l ∈ F, ((s l : p.primeCompl) : R) with hσ
    have hσp : σ ∈ p.primeCompl := Submonoid.prod_mem _ fun l _ => (s l).2
    refine ⟨⟨algebraMap R st.algebra σ, ⟨σ, hσp, rfl⟩⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub]
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero, ← Algebra.smul_def,
      ← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hm : m ∈ F
    · rw [hσ, ← Finset.mul_prod_erase F (fun l => ((s l : p.primeCompl) : R)) hm,
        mul_comm ((s m : p.primeCompl) : R), mul_assoc, hsb m, mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hm, mul_zero]

end Transfer3

section Transfer4

variable {R : Type*} [CommRing R] {r : ℕ} {A : Type*} [CommRing A] [Algebra R A]

open Classical in

theorem logFirstStage_S6_of_chart {I : Fin r → Ideal R} {st : AffineStage R r}
    (hJ : ∀ l, st.J l = ∏ i, I i ^ logFirstStageExp (l i)) (hlam : ∀ i, st.lam i = -2)
    (q : Ideal st.algebra) [hqp : q.IsPrime] (hq : st.IsPoint q)
    [IsRegularLocalRing A] [IsLocalization.AtPrime A (q.comap (algebraMap R st.algebra))]
    (z : Fin r → A)
    (hz : ∀ i, st.tauElem i ∈ q → Ideal.map (algebraMap R A) (I i) = Ideal.span {z i})
    (hzind : ∀ a : Fin r → A, ∑ i ∈ Finset.univ.filter (fun i => st.tauElem i ∈ q), a i * z i ∈
        maximalIdeal A ^ 2 → ∀ i, st.tauElem i ∈ q → a i ∈ maximalIdeal A) :
    logS6At st q := by
  classical
  set p := q.comap (algebraMap R st.algebra) with hp
  set T := Finset.univ.filter (fun i => st.tauElem i ∈ q) with hT
  have hτT : ∀ i, i ∈ T ↔ st.tauElem i ∈ q := fun i => by simp [hT]
  have hIp : ∀ i, i ∈ T ↔ I i ≤ p := fun i =>
    (hτT i).trans (logFirstStage_tau_mem_iff hJ hlam q hq.2.2 i)
  have hI : ∀ i, Ideal.map (algebraMap R A) (I i) ≤ logFirstStageChartIdeal T z i := by
    intro i
    unfold logFirstStageChartIdeal
    split_ifs with hi
    · exact (hz i ((hτT i).1 hi)).le
    · exact le_top
  let _ := (logFirstStageChartMap hJ T z hI).toAlgebra
  set Φ := logFirstStageChartMap hJ T z hI with hΦ
  have hloc := logFirstStage_chart_isLocalization hJ T z hI p
    (fun i hi h => hi ((hIp i).2 h))
    (fun i hi => by rw [hz i ((hτT i).1 hi)]; exact Ideal.mem_span_singleton_self _)
  set M := Submonoid.map (algebraMap R st.algebra) p.primeCompl with hM
  have hdisj : Disjoint (M : Set st.algebra) (q : Set st.algebra) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsq
    exact hs hsq
  set Q := Ideal.map (algebraMap st.algebra (firstStageChart T z)) q with hQ
  have hQp : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M _ q hqp hdisj
  have hQc : Q.comap (algebraMap st.algebra (firstStageChart T z)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint M _ hqp hdisj
  have hAtQ : IsLocalization.AtPrime (Localization.AtPrime Q) q := by
    have inst := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime Q) Q
    have e' : (Q.comap (algebraMap st.algebra (firstStageChart T z))).primeCompl =
        q.primeCompl :=
      Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hQc]
    show IsLocalization q.primeCompl _
    rw [← e']
    exact inst
  let e : Localization.AtPrime q ≃ₐ[st.algebra] Localization.AtPrime Q :=
    IsLocalization.algEquiv q.primeCompl _ _
  have hΦa : ∀ a, Φ (algebraMap R st.algebra a) = algebraMap A _ (algebraMap R A a) :=
    logFirstStageChartMap_algebraMap hJ T z hI
  have hmA : Ideal.map (algebraMap R A) p = maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal p A
  have hzm : ∀ j ∈ T, z j ∈ maximalIdeal A := by
    intro j hj
    rw [← hmA]
    refine Ideal.map_mono ((hIp j).1 hj) ?_
    rw [hz j ((hτT j).1 hj)]
    exact Ideal.mem_span_singleton_self _
  have hQA : Q.comap (algebraMap A (firstStageChart T z)) = maximalIdeal A := by
    symm
    refine (maximalIdeal.isMaximal A).eq_of_le (Ideal.comap_isPrime _ Q).ne_top ?_
    rw [← hmA, Ideal.map_le_iff_le_comap]
    intro a ha
    show algebraMap A _ (algebraMap R A a) ∈ Q
    rw [← hΦa]
    exact Ideal.mem_map_of_mem _ ha
  have hv : ∀ j ∈ T, firstStageChartV T z j ∉ Q := by
    intro j hj hvQ
    obtain ⟨c, hc, hcq⟩ := logFirstStage_exists_gen hJ hlam q hq.2.2 j
    have hcm : algebraMap R A c ∈ Ideal.span {z j} := by
      rw [← hz j ((hτT j).1 hj)]
      exact Ideal.mem_map_of_mem _ hc
    obtain ⟨ρ, hρ⟩ := Ideal.mem_span_singleton'.1 hcm
    have hm : Laurent.monomial (Pi.single j (-2)) c ∈ st.algebra :=
      logFirstStage_monomial_mem st (by
        rw [logFirstStage_J_single hJ, logFirstStageExp_neg_two, pow_one]; exact hc)
    have he : Φ ⟨_, hm⟩ = algebraMap A _ ρ * firstStageChartV T z j := by
      apply Subtype.ext
      rw [logFirstStageChartMap_monomial, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        ← logFirstStage_monomial_zero_eq, ← hρ]
      simp only [firstStageChartV, Laurent.monomial, AddMonoidAlgebra.single_mul_single, zero_add]
    have h1 : (⟨_, hm⟩ : st.algebra) ∈ q := by
      rw [← hQc]
      show Φ ⟨_, hm⟩ ∈ Q
      rw [he]
      exact Q.mul_mem_left _ hvQ
    exact hcq (logFirstStage_mem_neg.2 ⟨_, h1, rfl⟩)
  obtain ⟨hreg, hind⟩ := firstStageChart_regular T z hzm
    (fun a ha j hj => hzind a ha j ((hτT j).1 hj)) Q hQA hv
  have hmax : Ideal.map (e : Localization.AtPrime q →+* Localization.AtPrime Q)
      (maximalIdeal (Localization.AtPrime q)) = maximalIdeal (Localization.AtPrime Q) :=
    IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv
  have hmax' : ∀ y, y ∈ maximalIdeal (Localization.AtPrime q) ↔
      e y ∈ maximalIdeal (Localization.AtPrime Q) := by
    intro y
    constructor
    · intro hy
      rw [← hmax]
      exact Ideal.mem_map_of_mem _ hy
    · intro hy
      by_contra hy'
      have hu : IsUnit y := (IsLocalRing.mem_maximalIdeal y).not.1 hy' |> not_not.1
      exact (IsLocalRing.mem_maximalIdeal _).1 hy (hu.map e)
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv, fun a ha j hj => ?_⟩
  rw [hmax']
  have hsq : e (∑ j ∈ Finset.univ.filter (fun j => st.tauElem j ∈ q),
      a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ∈
        maximalIdeal (Localization.AtPrime Q) ^ 2 := by
    rw [← hmax, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  rw [map_sum] at hsq
  refine hind (fun j => e (a j)) ?_ j ((hτT j).2 hj)
  convert hsq using 2 with i _
  rw [map_mul, AlgEquiv.commutes, IsScalarTower.algebraMap_apply st.algebra
    (firstStageChart T z) (Localization.AtPrime Q)]
  congr 2
  exact (logFirstStageChartMap_tau hJ T z hI i).symm

end Transfer4

theorem logFirstStage_V3 {p₀ d : ℕ} {U₀ : X.Opens} {m : ℕ} {H : Fin m → X.IdealSheafData}
    {U₁ : X.Opens} (hD : LogFirstStageData p₀ d X U₀ H U₁) (st : Stage X) (h : st.r = m + 2)
    (hJ : ∀ l : Fin st.r → ℤ, st.J l =
      logFirstStageIdeal (goodSetBad U₁) H (logComponentsIdeal X) (fun i => l (Fin.cast h.symm i)))
    (hlam : ∀ i, st.lam i = -2) (U : X.affineOpens) :
    logV3 (st.affine U) {Fin.cast h.symm 0} := by
  classical
  have hJ' := logFirstStage_affine_J st h hJ U
  have hlam' : ∀ i, (st.affine U).lam i = -2 := hlam
  set I' : Fin st.r → Ideal Γ(X, U) := fun i =>
    logFirstStageIdeals (goodSetBad U₁) H (logComponentsIdeal X) U (Fin.cast h i) with hI'
  intro q _ hq hτ
  have hτv : (st.affine U).tauElem (Fin.cast h.symm 0) ∉ q := hτ _ (Finset.mem_singleton_self _)
  let p : PrimeSpectrum Γ(X, U) :=
    ⟨q.comap (algebraMap Γ(X, U) (st.affine U).algebra), Ideal.comap_isPrime _ _⟩
  have hmemT : ∀ i, (st.affine U).tauElem i ∈ q ↔ I' i ≤ p.asIdeal :=
    logFirstStage_tau_mem_iff hJ' hlam' q hq.2.2
  have hidx : ∀ i : Fin (m + 2), I' (Fin.cast h.symm i) =
      logFirstStageIdeals (goodSetBad U₁) H (logComponentsIdeal X) U i := fun i => by simp [hI']
  have hxU := logFirstStage_fromSpec_mem U p
  have hx1 : U.2.fromSpec p ∈ U₁ := by
    have h0 : ¬ I' (Fin.cast h.symm 0) ≤ p.asIdeal := fun hle => hτv ((hmemT _).2 hle)
    rwa [hidx, logFirstStageIdeals_zero, logFirstStage_le_iff_mem_support,
      logFirstStage_mem_support_goodSetBad, not_not] at h0
  obtain ⟨hreg, ⟨z, hzgen, hzind⟩, -⟩ := (hD.good_iff _).1 hx1
  have : IsDomain (X.presheaf.stalk (U.2.fromSpec p)) := IsRegularLocalRing.isDomain _
  have hp : U.2.primeIdealOf ⟨U.2.fromSpec p, hxU⟩ = p := by
    have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    apply U.2.fromSpec.isOpenEmbedding.injective
    exact U.2.fromSpec_primeIdealOf ⟨_, hxU⟩
  letI : Algebra Γ(X, U) (X.presheaf.stalk (U.2.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨U.2.fromSpec p, hxU⟩ : (U.1 : X.Opens))
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (U.2.fromSpec p)) p.asIdeal :=
    U.2.isLocalization_stalk' p hxU
  let emb : Fin m → Fin st.r := fun j => Fin.cast h.symm j.succ.castSucc
  have hemb : Function.Injective emb := by
    intro j₁ j₂ he
    have := congrArg (Fin.cast h) he
    simp only [emb, Fin.cast_cast, Fin.cast_eq_self] at this
    exact Fin.succ_injective _ (Fin.castSucc_injective _ this)
  let z' : Fin st.r → X.presheaf.stalk (U.2.fromSpec p) := Function.extend emb z 0
  have hz' : ∀ j, z' (emb j) = z j := fun j => hemb.extend_apply z 0 j
  have hIemb : ∀ j, I' (emb j) = (H j).ideal U := fun j => by
    rw [hidx, logFirstStageIdeals_mid]
  have hT : ∀ i, (st.affine U).tauElem i ∈ q ↔ ∃ j, emb j = i ∧ U.2.fromSpec p ∈ (H j).support := by
    intro i
    rw [hmemT]
    constructor
    · intro hle
      have key : ∀ k : Fin (m + 2), I' (Fin.cast h.symm k) ≤ p.asIdeal →
          ∃ j, emb j = Fin.cast h.symm k ∧ U.2.fromSpec p ∈ (H j).support := by
        refine logFirstStage_fin_cases ?_ (fun j => ?_) ?_
        · intro hk
          exact absurd ((hmemT _).2 hk) hτv
        · intro hk
          refine ⟨j, rfl, ?_⟩
          have hk' : I' (emb j) ≤ p.asIdeal := hk
          rwa [hIemb, logFirstStage_le_iff_mem_support] at hk'
        · intro hk
          rw [hidx, logFirstStageIdeals_last] at hk
          have hne := logFirstStage_Ic_not_le hD.excellent U (U.2.fromSpec p) hxU
          rw [hp] at hne
          exact absurd hk hne
      have := key (Fin.cast h i) (by simpa using hle)
      simpa using this
    · rintro ⟨j, rfl, hj⟩
      rw [hIemb, logFirstStage_le_iff_mem_support]
      exact hj
  refine logFirstStage_S6_of_chart hJ' hlam' q hq z' ?_ ?_
  · intro i hi
    obtain ⟨j, rfl, hjs⟩ := (hT i).1 hi
    show Ideal.map (algebraMap Γ(X, U) _) (I' (emb j)) = Ideal.span {z' (emb j)}
    rw [hz', hIemb]
    exact hzgen j hjs U hxU
  · intro a ha i hi
    obtain ⟨j, rfl, hjs⟩ := (hT i).1 hi
    refine hzind (fun j => a (emb j)) ?_ j hjs
    have hset : Finset.univ.filter (fun i => (st.affine U).tauElem i ∈ q) =
        (Finset.univ.filter (fun j => U.2.fromSpec p ∈ (H j).support)).map ⟨emb, hemb⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rw [hT i]
      constructor
      · rintro ⟨j, hj, hjs⟩
        exact ⟨j, hjs, hj⟩
      · rintro ⟨j, hjs, hj⟩
        exact ⟨j, hj, hjs⟩
    rw [hset, Finset.sum_map] at ha
    convert ha using 2 with j _
    simp only [Function.Embedding.coeFn_mk, hz']

theorem logFirstStage_vertical {p₀ d : ℕ} {U₀ : X.Opens} {m : ℕ} {H : Fin m → X.IdealSheafData}
    {U₁ : X.Opens} (hD : LogFirstStageData p₀ d X U₀ H U₁) (st : Stage X) (h : st.r = m + 2)
    (hJ : ∀ l : Fin st.r → ℤ, st.J l =
      logFirstStageIdeal (goodSetBad U₁) H (logComponentsIdeal X) (fun i => l (Fin.cast h.symm i)))
    (hlam : ∀ i, st.lam i = -2) (U : X.affineOpens) :
    logV12 p₀ d (st.affine U) {Fin.cast h.symm 0} ∧ logV3 (st.affine U) {Fin.cast h.symm 0} := by
  exact ⟨logFirstStage_V12 hD st h hJ hlam U, logFirstStage_V3 hD st h hJ hlam U⟩

theorem logFirstStage_exists {p₀ d : ℕ} {U₀ : X.Opens} {m : ℕ} {H : Fin m → X.IdealSheafData}
    {U₁ : X.Opens} (hD : LogFirstStageData p₀ d X U₀ H U₁) :
    ∃ (st : Stage X) (vert : Finset (Fin st.r)),
      IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀) := by
  obtain ⟨st, h, hJ, hlam⟩ :=
    logFirstStage_exists_stage (goodSetBad U₁) H (logComponentsIdeal X)
  refine ⟨st, {Fin.cast h.symm 0}, fun U => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h7⟩ := logFirstStage_axioms hD st h hJ hlam U
  obtain ⟨v12, v3⟩ := logFirstStage_vertical hD st h hJ hlam U
  exact ⟨h1, h2, h3, h4, h5, v12, v3, h7⟩

end LargeCharacteristic.Mixed

end
