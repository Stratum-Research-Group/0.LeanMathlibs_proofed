import LargeCharacteristic.Stage.Basic

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

namespace AffineStage

variable (st : AffineStage R r)

theorem monomial_mem_algebra {l : Fin r → ℤ} {a : R} (h : a ∈ st.J l) :
    Laurent.monomial l a ∈ st.algebra := by
  classical
  intro m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hm
  · subst hm
    exact h
  · exact Ideal.zero_mem _

def idealImage (F : Ideal st.algebra) : Submodule R (Laurent R r) :=
  (F.restrictScalars R).map st.algebra.val.toLinearMap

structure StageFiltration where

  N : ℕ

  nu : ℕ

  eps : Fin r → ℕ

  FF : ℤ → Ideal st.algebra

  m : ℕ

  gen : Fin m → st.algebra

  lvl : Fin m → ℕ
  one_le_N : 1 ≤ N
  one_le_nu : 1 ≤ nu
  FF_of_nonpos : ∀ i, i ≤ 0 → FF i = ⊤
  FF_antitone : Antitone FF
  FF_mul : ∀ i j, FF i * FF j ≤ FF (i + j)
  FF_homogeneous : ∀ i, IsHomogeneousIdealOf (FF i)
  gen_homogeneous : ∀ t, (gen t : Laurent R r).IsHomogeneous
  one_le_lvl : ∀ t, 1 ≤ lvl t
  lvl_le : ∀ t, lvl t ≤ N
  FF_eq_span : ∀ i, FF i =
    Ideal.span {g | ∃ b : Fin m →₀ ℕ, i ≤ ∑ t, (b t : ℤ) * lvl t ∧ ∏ t, gen t ^ b t = g}
  tau_mem : ∀ j, st.tauElem j ∈ FF (eps j)

namespace StageFiltration

variable {st} (D : st.StageFiltration)

def baseDegree : (Fin r → ℤ) →+ (Fin (r + 1) → ℤ) where
  toFun l := Fin.snoc l 0
  map_zero' := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_add' a b := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

def plusIdeal (v : Fin (r + 1) → ℤ) : Ideal R :=
  st.J (Fin.init v) ⊓ Submodule.comap (AddMonoidAlgebra.lsingle (R := R) (S := R) (Fin.init v))
    (st.idealImage (D.FF (-v (Fin.last r))))

private theorem mem_plusIdeal_of (v : Fin (r + 1) → ℤ) {a : R} (ha : a ∈ st.J (Fin.init v))
    (y : st.algebra) (hy : y ∈ D.FF (-v (Fin.last r)))
    (hya : (y : Laurent R r) = Laurent.monomial (Fin.init v) a) : a ∈ D.plusIdeal v :=
  Ideal.mem_inf.2 ⟨ha, Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨y, hy, hya⟩)⟩

private theorem exists_of_mem_plusIdeal {v : Fin (r + 1) → ℤ} {a : R} (h : a ∈ D.plusIdeal v) :
    a ∈ st.J (Fin.init v) ∧ ∃ y ∈ D.FF (-v (Fin.last r)),
      (y : Laurent R r) = Laurent.monomial (Fin.init v) a := by
  obtain ⟨haJ, haF⟩ := Ideal.mem_inf.1 h
  obtain ⟨y, hy, hya⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 haF)
  exact ⟨haJ, y, hy, hya⟩

theorem plusIdeal_eq_top (v : Fin (r + 1) → ℤ) (hv : 0 ≤ v) : D.plusIdeal v = ⊤ := by
  have hJ : st.J (Fin.init v) = ⊤ := st.J_eq_top _ (fun i => hv _)
  have hF : D.FF (-v (Fin.last r)) = ⊤ :=
    D.FF_of_nonpos _ (by have := hv (Fin.last r); simp only [Pi.zero_apply] at this; omega)
  rw [eq_top_iff]
  intro a _
  have ha : a ∈ st.J (Fin.init v) := hJ ▸ Submodule.mem_top
  exact D.mem_plusIdeal_of v ha ⟨_, st.monomial_mem_algebra ha⟩ (hF ▸ Submodule.mem_top) rfl

theorem plusIdeal_mul (v w : Fin (r + 1) → ℤ) :
    D.plusIdeal v * D.plusIdeal w ≤ D.plusIdeal (v + w) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  obtain ⟨haJ, x, hx, hxa⟩ := D.exists_of_mem_plusIdeal ha
  obtain ⟨hbJ, y, hy, hyb⟩ := D.exists_of_mem_plusIdeal hb
  have hinit : Fin.init (v + w) = Fin.init v + Fin.init w := rfl
  have hlast : -(v + w) (Fin.last r) = -v (Fin.last r) + -w (Fin.last r) := by
    simp only [Pi.add_apply]; ring
  refine D.mem_plusIdeal_of (v + w) ?_ (x * y) ?_ ?_
  · rw [hinit]
    exact st.J_mul _ _ (Ideal.mul_mem_mul haJ hbJ)
  · rw [hlast]
    exact D.FF_mul _ _ (Ideal.mul_mem_mul hx hy)
  · rw [Subalgebra.coe_mul, hxa, hyb, hinit]
    simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single]

def plusStage (M j : ℕ) (hM : 1 ≤ M) : AffineStage R (r + 1) where
  J := D.plusIdeal
  J_eq_top := D.plusIdeal_eq_top
  J_mul := D.plusIdeal_mul
  lam := Fin.snoc ((M : ℤ) • st.lam) (-(j : ℤ))
  lam_ne := by
    intro h
    have h' := congrArg Fin.init h
    rw [Fin.init_snoc] at h'
    exact smul_ne_zero (by exact_mod_cast (show M ≠ 0 by omega)) st.lam_ne h'

def plus : Subalgebra R (Laurent R (r + 1)) :=
  (D.plusStage 1 0 le_rfl).algebra

theorem plusStage_algebra (M j : ℕ) (hM : 1 ≤ M) : (D.plusStage M j hM).algebra = D.plus :=
  rfl

def degreeMap : (Fin (r + 1) → ℤ) →+ (Fin (r + 1) → ℤ) where
  toFun v := Fin.snoc (Fin.init v) ((D.nu : ℤ) * v (Fin.last r) - ∑ i, (D.eps i : ℤ) * Fin.init v i)
  map_zero' := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
  map_add' a b := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last, Pi.add_apply, Fin.init, mul_add, Finset.sum_add_distrib]
      ring
    · simp [Fin.init]

def lattice : AddSubgroup (Fin (r + 1) → ℤ) :=
  D.degreeMap.range

def nextIdeal (v : Fin (r + 1) → ℤ) : Ideal R :=
  D.plusIdeal (D.degreeMap v)

private theorem tauElem_pow_mem (j : Fin r) (n : ℕ) :
    st.tauElem j ^ n ∈ D.FF ((D.eps j : ℤ) * n) := by
  induction n with
  | zero => simp [D.FF_of_nonpos 0 le_rfl]
  | succ n ih =>
    rw [pow_succ, show (D.eps j : ℤ) * ((n + 1 : ℕ) : ℤ) = (D.eps j : ℤ) * n + D.eps j by
      push_cast; ring]
    exact D.FF_mul _ _ (Ideal.mul_mem_mul ih (D.tau_mem j))

private theorem prod_tauElem_pow_mem (n : Fin r → ℕ) (s : Finset (Fin r)) :
    ∏ j ∈ s, st.tauElem j ^ n j ∈ D.FF (∑ j ∈ s, (D.eps j : ℤ) * n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.FF_of_nonpos 0 le_rfl]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact D.FF_mul _ _ (Ideal.mul_mem_mul (D.tauElem_pow_mem j (n j)) ih)

private theorem coe_prod_tauElem_pow (n : Fin r → ℕ) :
    ((∏ j, st.tauElem j ^ n j : st.algebra) : Laurent R r) =
      Laurent.monomial (fun j => (n j : ℤ)) 1 := by
  classical
  rw [Submonoid.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow, AffineStage.tauElem, Laurent.tau, Laurent.monomial,
    AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem nextIdeal_eq_top (v : Fin (r + 1) → ℤ) (hv : 0 ≤ v) : D.nextIdeal v = ⊤ := by
  classical
  have hinit : Fin.init (D.degreeMap v) = Fin.init v := by
    simp [degreeMap]
  have hlast : D.degreeMap v (Fin.last r) =
      (D.nu : ℤ) * v (Fin.last r) - ∑ i, (D.eps i : ℤ) * Fin.init v i := by
    simp [degreeMap]
  have hJ : st.J (Fin.init (D.degreeMap v)) = ⊤ := by
    rw [hinit]; exact st.J_eq_top _ (fun i => hv _)
  let n : Fin r → ℕ := fun i => (Fin.init v i).toNat
  have hn : (fun i => (n i : ℤ)) = Fin.init v := by
    funext i
    have := hv i.castSucc
    simp only [Pi.zero_apply] at this
    simp only [n, Fin.init]
    omega
  have h1 : (1 : R) ∈ D.nextIdeal v := by
    refine D.mem_plusIdeal_of (D.degreeMap v) (hJ ▸ Submodule.mem_top) (∏ j, st.tauElem j ^ n j)
      ?_ ?_
    · refine D.FF_antitone ?_ (D.prod_tauElem_pow_mem n Finset.univ)
      rw [hlast]
      have hsum : ∑ j, (D.eps j : ℤ) * (n j : ℤ) = ∑ i, (D.eps i : ℤ) * Fin.init v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← congrFun hn i]
      have hc : 0 ≤ v (Fin.last r) := hv _
      have hnu : (0 : ℤ) ≤ D.nu := by positivity
      rw [hsum]
      nlinarith
    · rw [coe_prod_tauElem_pow (st := st) n, hn, hinit]
  exact (Ideal.eq_top_iff_one _).2 h1

theorem nextIdeal_mul (v w : Fin (r + 1) → ℤ) :
    D.nextIdeal v * D.nextIdeal w ≤ D.nextIdeal (v + w) := by
  simpa only [nextIdeal, map_add] using D.plusIdeal_mul (D.degreeMap v) (D.degreeMap w)

def next (M j : ℕ) (hM : 1 ≤ M) : AffineStage R (r + 1) where
  J := D.nextIdeal
  J_eq_top := D.nextIdeal_eq_top
  J_mul := D.nextIdeal_mul
  lam := Fin.snoc (((D.nu * M : ℕ) : ℤ) • st.lam)
    ((M : ℤ) * ∑ i, (D.eps i : ℤ) * st.lam i - j)
  lam_ne := by
    intro h
    have h' := congrArg Fin.init h
    rw [Fin.init_snoc] at h'
    have hnu := D.one_le_nu
    exact smul_ne_zero (by exact_mod_cast (show D.nu * M ≠ 0 by positivity)) st.lam_ne h'

theorem next_algebra (M j : ℕ) (hM : 1 ≤ M) :
    (D.next M j hM).algebra = (D.next 1 0 le_rfl).algebra :=
  rfl

def prime : Subalgebra R (Laurent R (r + 1)) :=
  (D.next 1 0 le_rfl).algebra.map (AddMonoidAlgebra.mapDomainAlgHom R R D.degreeMap)

private theorem degreeMap_injective : Function.Injective D.degreeMap := by
  intro v w h
  have h1 : Fin.init v = Fin.init w := by
    have := congrArg Fin.init h
    simpa [degreeMap] using this
  have h2 := congrArg (fun u => u (Fin.last r)) h
  simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last] at h2
  rw [h1] at h2
  have hnu : (D.nu : ℤ) ≠ 0 := by have := D.one_le_nu; omega
  have h3 : v (Fin.last r) = w (Fin.last r) := by
    have : (D.nu : ℤ) * v (Fin.last r) = D.nu * w (Fin.last r) := by linarith
    exact mul_left_cancel₀ hnu this
  rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, h1, h3]

theorem mapDomain_degreeMap_mem_plus (x : (D.next 1 0 le_rfl).algebra) :
    AddMonoidAlgebra.mapDomainAlgHom R R D.degreeMap (x : Laurent R (r + 1)) ∈ D.plus := by
  classical
  intro w
  change (AddMonoidAlgebra.mapDomain D.degreeMap (x : Laurent R (r + 1))).coeff w ∈ D.plusIdeal w
  by_cases hw : w ∈ Set.range D.degreeMap
  · obtain ⟨v, rfl⟩ := hw
    rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective D.degreeMap_injective]
    exact x.2 v
  · rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range _ _ hw]
    exact Ideal.zero_mem _

def toPlus (M j : ℕ) (hM : 1 ≤ M) : (D.next M j hM).algebra →ₐ[R] D.plus :=
  ((AddMonoidAlgebra.mapDomainAlgHom R R D.degreeMap).comp (D.next M j hM).algebra.val).codRestrict
    D.plus (fun x => D.mapDomain_degreeMap_mem_plus x)

private theorem baseDegree_injective :
    Function.Injective (baseDegree : (Fin r → ℤ) → (Fin (r + 1) → ℤ)) := by
  intro a b h
  simpa [baseDegree] using congrArg Fin.init h

theorem mapDomain_baseDegree_mem_plus (x : st.algebra) :
    AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (x : Laurent R r) ∈ D.plus := by
  classical
  intro w
  change (AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r)).coeff w ∈ D.plusIdeal w
  by_cases hw : w ∈ Set.range (baseDegree : (Fin r → ℤ) → (Fin (r + 1) → ℤ))
  · obtain ⟨l, rfl⟩ := hw
    rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective baseDegree_injective]
    have hinit : Fin.init (baseDegree l : Fin (r + 1) → ℤ) = l := by simp [baseDegree]
    have hlast : -(baseDegree l : Fin (r + 1) → ℤ) (Fin.last r) = 0 := by simp [baseDegree]
    have ha : (x : Laurent R r).coeff l ∈ st.J (Fin.init (baseDegree l : Fin (r + 1) → ℤ)) := by
      rw [hinit]; exact x.2 l
    refine D.mem_plusIdeal_of _ ha ⟨_, st.monomial_mem_algebra (x.2 l)⟩ ?_ ?_
    · rw [hlast, D.FF_of_nonpos 0 le_rfl]; exact Submodule.mem_top
    · rw [hinit]
  · rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range _ _ hw]
    exact Ideal.zero_mem _

def includeBase : st.algebra →ₐ[R] D.plus :=
  ((AddMonoidAlgebra.mapDomainAlgHom R R baseDegree).comp st.algebra.val).codRestrict D.plus
    (fun x => D.mapDomain_baseDegree_mem_plus x)

def plusT : D.plus :=
  (D.plusStage 1 0 le_rfl).tauElem (Fin.last r)

def genPlus (t : Fin D.m) : Laurent R (r + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (D.gen t : Laurent R r) *
    Laurent.monomial (Fin.snoc 0 (-(D.lvl t : ℤ))) 1

end StageFiltration

end AffineStage

end LargeCharacteristic

end
