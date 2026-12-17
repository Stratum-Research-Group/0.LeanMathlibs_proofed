import LargeCharacteristic.Stage.GeneralStep
import LargeCharacteristic.Stage.GradedLocal

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

namespace AffineStage

namespace StageFiltration

variable {st : AffineStage R r} (D : st.StageFiltration)

private theorem primePts_sum_component {m : ℕ} {S : Subalgebra R (Laurent R m)}
    (hS : IsGradedSubalgebra S) (x : S) :
    x = ∑ l ∈ (x : Laurent R m).coeff.support,
      (⟨Laurent.component (x : Laurent R m) l, hS x x.2 l⟩ : S) := by
  classical
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  apply AddMonoidAlgebra.coeff_injective
  ext n
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact Finsupp.notMem_support_iff.1 h

private theorem primePts_isHomogeneous_pow {m : ℕ} {x : Laurent R m} {v : Fin m → ℤ}
    (hx : x.IsHomogeneousOfDegree v) (k : ℕ) : (x ^ k).IsHomogeneousOfDegree ((k : ℤ) • v) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul, AddMonoidAlgebra.one_def]
    exact Laurent.monomial_isHomogeneousOfDegree 0 1
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact isHomogeneousOfDegree_mul ih hx

private theorem primePts_nsmul_mem {m : ℕ} {S : Subalgebra R (Laurent R m)} (Q : Ideal S) [Q.IsPrime]
    {v : Fin m → ℤ} (hv : v ∈ degreeSet Q) (n : ℕ) : (n : ℤ) • v ∈ degreeSet Q := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    exact (degreeSet_zero_mem_add_mem Q).1
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    exact (degreeSet_zero_mem_add_mem Q).2 _ _ ih hv

private theorem primePts_degreeMap_snoc (l : Fin r → ℤ) (c : ℤ) :
    D.degreeMap (Fin.snoc l c) = Fin.snoc l ((D.nu : ℤ) * c - ∑ i, (D.eps i : ℤ) * l i) := by
  simp [degreeMap]

private theorem primePts_degreeMap_injective : Function.Injective D.degreeMap := by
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
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact h3
  · exact congrFun h1 i

private theorem primePts_coeff_mapDomain (x : Laurent R (r + 1)) (v : Fin (r + 1) → ℤ) :
    (AddMonoidAlgebra.mapDomain D.degreeMap x).coeff (D.degreeMap v) = x.coeff v := by
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective D.primePts_degreeMap_injective]

private theorem primePts_coeff_mapDomain_of_notMem (x : Laurent R (r + 1)) {w : Fin (r + 1) → ℤ}
    (hw : w ∉ D.lattice) : (AddMonoidAlgebra.mapDomain D.degreeMap x).coeff w = 0 := by
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range]
  exact fun h => hw (AddMonoidHom.mem_range.2 (Set.mem_range.1 h))

theorem mem_prime_iff (x : Laurent R (r + 1)) :
    x ∈ D.prime ↔ x ∈ D.plus ∧ ∀ v, v ∉ D.lattice → x.coeff v = 0 := by
  constructor
  · rw [prime, Subalgebra.mem_map]
    rintro ⟨y, hy, rfl⟩
    refine ⟨(D.plusStage 1 0 le_rfl).mem_algebra.2 fun w => ?_, fun w hw => ?_⟩
    · show (AddMonoidAlgebra.mapDomain D.degreeMap (y : Laurent R (r + 1))).coeff w ∈ D.plusIdeal w
      by_cases hw : w ∈ D.lattice
      · obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.1 hw
        rw [primePts_coeff_mapDomain]
        exact (D.next 1 0 le_rfl).mem_algebra.1 hy v
      · rw [D.primePts_coeff_mapDomain_of_notMem _ hw]
        exact Ideal.zero_mem _
    · exact D.primePts_coeff_mapDomain_of_notMem _ hw
  · rintro ⟨hx, hL⟩
    have hsupp : ↑x.coeff.support ⊆ Set.range D.degreeMap := by
      intro w hw
      by_contra h
      exact (Finsupp.mem_support_iff.1 hw) (hL w fun h' => h (Set.mem_range.2
        (AddMonoidHom.mem_range.1 h')))
    rw [prime, Subalgebra.mem_map]
    refine ⟨AddMonoidAlgebra.comapDomain D.degreeMap D.primePts_degreeMap_injective x,
      (D.next 1 0 le_rfl).mem_algebra.2 fun v => ?_, ?_⟩
    · show (AddMonoidAlgebra.comapDomain _ _ x).coeff v ∈ D.plusIdeal (D.degreeMap v)
      rw [AddMonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply]
      exact (D.plusStage 1 0 le_rfl).mem_algebra.1 hx (D.degreeMap v)
    · exact AddMonoidAlgebra.mapDomain_comapDomain hsupp _

private def primePts_classHom : (Fin (r + 1) → ℤ) →+ ZMod D.nu :=
  (Int.castAddHom (ZMod D.nu)).comp
    { toFun := fun v => v (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init v i
      map_zero' := by simp [Fin.init]
      map_add' := fun a b => by
        simp only [Pi.add_apply, Fin.init, mul_add, Finset.sum_add_distrib]
        ring }

private theorem primePts_classHom_apply (v : Fin (r + 1) → ℤ) :
    D.primePts_classHom v = ((v (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init v i : ℤ) : ZMod D.nu) :=
  rfl

private theorem primePts_ker_classHom : D.primePts_classHom.ker = D.lattice := by
  ext w
  rw [AddMonoidHom.mem_ker, primePts_classHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    refine AddMonoidHom.mem_range.2 ⟨Fin.snoc (Fin.init w) c, ?_⟩
    rw [primePts_degreeMap_snoc]
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      linarith
    · simp [Fin.init]
  · rintro ⟨v, rfl⟩
    refine ⟨v (Fin.last r), ?_⟩
    simp [degreeMap, Fin.init]

private theorem primePts_classHom_surjective : Function.Surjective D.primePts_classHom := by
  intro k
  refine ⟨Pi.single (Fin.last r) (k.cast : ℤ), ?_⟩
  have : NeZero D.nu := ⟨by have := D.one_le_nu; omega⟩
  rw [primePts_classHom_apply]
  simp [Fin.init, (Fin.castSucc_lt_last _).ne]

theorem lattice_index : D.lattice.index = D.nu := by
  rw [← D.primePts_ker_classHom, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.2 D.primePts_classHom_surjective, AddSubgroup.card_top, Nat.card_zmod]

theorem toPlus_injective (M j : ℕ) (hM : 1 ≤ M) :
    Function.Injective (D.toPlus M j hM) ∧
      (D.nu = 1 → Function.Bijective (D.toPlus M j hM)) := by
  have hinj : Function.Injective (D.toPlus M j hM) := by
    intro x y hxy
    apply Subtype.ext
    exact AddMonoidAlgebra.mapDomain_injective D.primePts_degreeMap_injective
      (congrArg Subtype.val hxy)
  refine ⟨hinj, fun hnu => ⟨hinj, fun y => ?_⟩⟩
  have hL : ∀ v, v ∈ D.lattice := by
    intro v
    refine AddMonoidHom.mem_range.2 ⟨Fin.snoc (Fin.init v) (v (Fin.last r) +
      ∑ i, (D.eps i : ℤ) * Fin.init v i), ?_⟩
    rw [primePts_degreeMap_snoc, hnu]
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.init]
  obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1
    ((D.mem_prime_iff (y : Laurent R (r + 1))).2 ⟨y.2, fun v hv => absurd (hL v) hv⟩)
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

private theorem fgPts_sum_component {k : ℕ} (x : Laurent R k) :
    x = ∑ l ∈ x.coeff.support, Laurent.component x l := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single x.coeff).symm

private theorem fgPts_component_add {k : ℕ} (x y : Laurent R k) (l : Fin k → ℤ) :
    Laurent.component (x + y) l = Laurent.component x l + Laurent.component y l := by
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.single_add]

private theorem fgPts_component_smul {k : ℕ} (c : R) (x : Laurent R k) (l : Fin k → ℤ) :
    Laurent.component (c • x) l = c • Laurent.component x l := by
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    AddMonoidAlgebra.smul_single]

private theorem fgPts_component_zero {k : ℕ} (l : Fin k → ℤ) :
    Laurent.component (0 : Laurent R k) l = 0 := by
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    AddMonoidAlgebra.single_zero]

private theorem fgPts_component_self {k : ℕ} {x : Laurent R k} {l : Fin k → ℤ}
    (hx : x.IsHomogeneousOfDegree l) : Laurent.component x l = x :=
  (eq_monomial_of_isHomogeneousOfDegree hx).symm

private theorem fgPts_component_ne {k : ℕ} {x : Laurent R k} {l m : Fin k → ℤ}
    (hx : x.IsHomogeneousOfDegree m) (hlm : m ≠ l) : Laurent.component x l = 0 := by
  simp only [Laurent.component, Laurent.monomial]
  rw [hx l (Ne.symm hlm), AddMonoidAlgebra.single_zero]

private theorem fgPts_homogeneous_gens {k : ℕ} (S : Subalgebra R (Laurent R k))
    (hS : IsGradedSubalgebra S) (hfg : S.FG) :
    ∃ (n : ℕ) (g : Fin n → Laurent R k) (d : Fin n → (Fin k → ℤ)),
      (∀ i, (g i).IsHomogeneousOfDegree (d i)) ∧ Algebra.adjoin R (Set.range g) = S := by
  classical
  obtain ⟨t, ht⟩ := hfg
  let H : Finset (Laurent R k) := t.biUnion (fun x => x.coeff.support.image (Laurent.component x))
  have hH : ∀ y ∈ H, y ∈ S ∧ y.IsHomogeneous := by
    intro y hy
    simp only [H, Finset.mem_biUnion, Finset.mem_image] at hy
    obtain ⟨x, hx, l, -, rfl⟩ := hy
    refine ⟨hS x ?_ l, l, Laurent.monomial_isHomogeneousOfDegree _ _⟩
    rw [← ht]
    exact Algebra.subset_adjoin (Finset.mem_coe.2 hx)
  refine ⟨H.card, fun i => (H.equivFin.symm i : Laurent R k),
    fun i => Classical.choose (hH _ (H.equivFin.symm i).2).2,
    fun i => Classical.choose_spec (hH _ (H.equivFin.symm i).2).2, ?_⟩
  have hrange : Set.range (fun i => (H.equivFin.symm i : Laurent R k)) = (H : Set (Laurent R k)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (H.equivFin.symm i).2
    · intro hy
      exact ⟨H.equivFin ⟨y, hy⟩, by simp⟩
  rw [hrange]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    exact (hH y hy).1
  · rw [← ht, Algebra.adjoin_le_iff]
    intro x hx
    rw [fgPts_sum_component x]
    refine Subalgebra.sum_mem _ fun l hl => Algebra.subset_adjoin ?_
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x, Finset.mem_coe.1 hx, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)

private theorem fgPts_pow_homogeneous {k : ℕ} {x : Laurent R k} {l : Fin k → ℤ}
    (hx : x.IsHomogeneousOfDegree l) (a : ℕ) : (x ^ a).IsHomogeneousOfDegree (a • l) := by
  induction a with
  | zero =>
    rw [pow_zero, zero_smul, AddMonoidAlgebra.one_def]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  | succ a ih =>
    rw [pow_succ, succ_nsmul]
    exact isHomogeneousOfDegree_mul ih hx

private theorem fgPts_prod_homogeneous {k n : ℕ} (g : Fin n → Laurent R k) (d : Fin n → (Fin k → ℤ))
    (hg : ∀ i, (g i).IsHomogeneousOfDegree (d i)) (a : Fin n → ℕ) (s : Finset (Fin n)) :
    (∏ i ∈ s, g i ^ a i).IsHomogeneousOfDegree (∑ i ∈ s, a i • d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, AddMonoidAlgebra.one_def]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact isHomogeneousOfDegree_mul (fgPts_pow_homogeneous (hg i) _) ih

private theorem fgPts_degree_unique {k : ℕ} {x : Laurent R k} {l m : Fin k → ℤ}
    (hx : x.IsHomogeneousOfDegree l) (hm : x.IsHomogeneousOfDegree m) (h0 : x ≠ 0) : l = m := by
  by_contra hlm
  apply h0
  apply AddMonoidAlgebra.coeff_injective
  ext v
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hv : v = l
  · subst hv
    exact hm v hlm
  · exact hx v hv

private theorem fgPts_mem_degreeSet_iff {k n : ℕ} {S : Subalgebra R (Laurent R k)}
    (hS : IsGradedSubalgebra S) (g : Fin n → S) (d : Fin n → (Fin k → ℤ))
    (hg : ∀ i, ((g i : S) : Laurent R k).IsHomogeneousOfDegree (d i))
    (hgen : Algebra.adjoin R (Set.range g) = ⊤) (Q : Ideal S) [hQ : Q.IsPrime] (l : Fin k → ℤ) :
    l ∈ degreeSet Q ↔ ∃ a : Fin n → ℕ, (∀ i, a i ≠ 0 → g i ∉ Q) ∧ ∑ i, a i • d i = l := by
  have hcoe : ∀ a : Fin n → ℕ, ((∏ i, g i ^ a i : S) : Laurent R k) = ∏ i, ((g i : S) : Laurent R k) ^ a i := by
    intro a
    push_cast
    rfl
  constructor
  · rintro ⟨x, hx, hxQ⟩
    by_contra hno
    push Not at hno
    apply hxQ
    have hcomp : ∀ y : S, y ∈ Submodule.span R (Submonoid.closure (Set.range g) : Set S) →
        (⟨Laurent.component (y : Laurent R k) l, hS y y.2 l⟩ : S) ∈ Q := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hy
        have hh := fgPts_prod_homogeneous (fun i => ((g i : S) : Laurent R k)) d hg a Finset.univ
        rw [← hcoe a] at hh
        by_cases hdeg : ∑ i, a i • d i = l
        · have he : (⟨Laurent.component ((∏ i, g i ^ a i : S) : Laurent R k) l,
              hS _ (∏ i, g i ^ a i).2 l⟩ : S) = ∏ i, g i ^ a i := by
            apply Subtype.ext
            show Laurent.component _ l = _
            rw [← hdeg]
            exact fgPts_component_self hh
          rw [he]
          obtain ⟨i, hai, hiQ⟩ : ∃ i, a i ≠ 0 ∧ g i ∈ Q := by
            by_contra h
            push Not at h
            exact hno a h hdeg
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          exact Q.mul_mem_right _ (Q.pow_mem_of_mem hiQ _ (Nat.pos_of_ne_zero hai))
        · have he : (⟨Laurent.component ((∏ i, g i ^ a i : S) : Laurent R k) l,
              hS _ (∏ i, g i ^ a i).2 l⟩ : S) = 0 := by
            apply Subtype.ext
            show Laurent.component _ l = 0
            exact fgPts_component_ne hh hdeg
          rw [he]
          exact Q.zero_mem
      | zero =>
        have he : (⟨Laurent.component ((0 : S) : Laurent R k) l, hS _ (0 : S).2 l⟩ : S) = 0 := by
          apply Subtype.ext
          show Laurent.component (0 : Laurent R k) l = 0
          exact fgPts_component_zero l
        rw [he]
        exact Q.zero_mem
      | add y z _ _ hy hz =>
        have he : (⟨Laurent.component ((y + z : S) : Laurent R k) l, hS _ (y + z).2 l⟩ : S) =
            ⟨Laurent.component (y : Laurent R k) l, hS y y.2 l⟩ +
              ⟨Laurent.component (z : Laurent R k) l, hS z z.2 l⟩ := by
          apply Subtype.ext
          show Laurent.component ((y : Laurent R k) + (z : Laurent R k)) l = _
          rw [fgPts_component_add]
          rfl
        rw [he]
        exact Q.add_mem hy hz
      | smul c y _ hy =>
        have he : (⟨Laurent.component ((c • y : S) : Laurent R k) l, hS _ (c • y).2 l⟩ : S) =
            algebraMap R S c * ⟨Laurent.component (y : Laurent R k) l, hS y y.2 l⟩ := by
          apply Subtype.ext
          show Laurent.component (c • (y : Laurent R k)) l = _
          rw [fgPts_component_smul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
            Algebra.smul_def]
        rw [he]
        exact Q.mul_mem_left _ hy
    have hx' : x ∈ Submodule.span R (Submonoid.closure (Set.range g) : Set S) := by
      rw [← Algebra.adjoin_eq_span, hgen]
      exact (Subalgebra.mem_toSubmodule _).2 Algebra.mem_top
    have := hcomp x hx'
    have he : (⟨Laurent.component (x : Laurent R k) l, hS x x.2 l⟩ : S) = x :=
      Subtype.ext (fgPts_component_self hx)
    rwa [he] at this
  · rintro ⟨a, ha, rfl⟩
    refine ⟨∏ i, g i ^ a i, ?_, ?_⟩
    · rw [hcoe a]
      exact fgPts_prod_homogeneous _ d hg a Finset.univ
    · intro hmem
      obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ)).1 hmem
      by_cases hai : a i = 0
      · rw [hai, pow_zero] at hi
        exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 hi)
      · exact ha i hai (hQ.mem_of_pow_mem _ hi)

private theorem fgPts_degreeMap_injective : Function.Injective D.degreeMap := by
  intro v w h
  have h1 : Fin.init v = Fin.init w := by
    have := congrArg Fin.init h
    simpa [degreeMap] using this
  have h2 := congrArg (fun u => u (Fin.last r)) h
  simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last] at h2
  rw [h1] at h2
  have hnu : (D.nu : ℤ) ≠ 0 := by have := D.one_le_nu; omega
  have h3 : v (Fin.last r) = w (Fin.last r) := mul_left_cancel₀ hnu (by linarith)
  funext i
  refine Fin.lastCases h3 (fun i => ?_) i
  exact congrFun h1 i

private theorem fgPts_nsmul_mem_lattice (v : Fin (r + 1) → ℤ) : D.nu • v ∈ D.lattice := by
  refine AddMonoidHom.mem_range.2 ⟨Fin.snoc ((D.nu : ℤ) • Fin.init v)
    (v (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init v i), ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last, Fin.init_snoc,
      Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    have : ∑ i, (D.eps i : ℤ) * ((D.nu : ℤ) * Fin.init v i) =
        ∑ i, (D.nu : ℤ) * ((D.eps i : ℤ) * Fin.init v i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  · simp [degreeMap, Fin.init]

private theorem fgPts_mem_prime_iff (x : Laurent R (r + 1)) :
    x ∈ D.prime ↔ x ∈ D.plus ∧ ∀ v, v ∉ D.lattice → x.coeff v = 0 := by
  have hinj := D.fgPts_degreeMap_injective
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    have hc : ∀ w, (AddMonoidAlgebra.mapDomainAlgHom R R D.degreeMap y).coeff w =
        Finsupp.mapDomain D.degreeMap y.coeff w := fun w => rfl
    refine ⟨(D.plusStage 1 0 le_rfl).mem_algebra.2 fun w => ?_, fun w hw => ?_⟩
    · rw [hc]
      by_cases hw : w ∈ Set.range D.degreeMap
      · obtain ⟨v, rfl⟩ := hw
        rw [Finsupp.mapDomain_apply_of_injective hinj]
        exact (D.next 1 0 le_rfl).mem_algebra.1 hy v
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
        exact Ideal.zero_mem _
    · rw [hc, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨v, rfl⟩
      exact hw (AddMonoidHom.mem_range.2 ⟨v, rfl⟩)
  · rintro ⟨hx, hL⟩
    have hsupp : (x.coeff.support : Set (Fin (r + 1) → ℤ)) ⊆ Set.range D.degreeMap := by
      intro w hw
      by_contra h
      refine (Finsupp.mem_support_iff.1 hw) (hL w fun h' => h ?_)
      obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.1 h'
      exact ⟨v, hv⟩
    refine Subalgebra.mem_map.2 ⟨AddMonoidAlgebra.ofCoeff
      (Finsupp.comapDomain D.degreeMap x.coeff hinj.injOn), ?_, ?_⟩
    · refine (D.next 1 0 le_rfl).mem_algebra.2 fun v => ?_
      show (Finsupp.comapDomain D.degreeMap x.coeff hinj.injOn) v ∈ D.plusIdeal (D.degreeMap v)
      rw [Finsupp.comapDomain_apply]
      exact (D.plusStage 1 0 le_rfl).mem_algebra.1 hx (D.degreeMap v)
    · show AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain D.degreeMap
        (Finsupp.comapDomain D.degreeMap x.coeff hinj.injOn)) = x
      rw [Finsupp.mapDomain_comapDomain _ hinj _ hsupp]

private theorem fgPts_snoc_add (l m : Fin r → ℤ) (a b : ℤ) :
    (Fin.snoc l a : Fin (r + 1) → ℤ) + Fin.snoc m b = Fin.snoc (l + m) (a + b) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

private theorem fgPts_Tm_mul (a b : ℤ) :
    (Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) a) (1 : R) : Laurent R (r + 1)) *
      Laurent.monomial (Fin.snoc 0 b) 1 = Laurent.monomial (Fin.snoc 0 (a + b)) 1 := by
  simp only [Laurent.monomial]
  rw [AddMonoidAlgebra.single_mul_single, one_mul, fgPts_snoc_add, add_zero]

private theorem fgPts_Tm_zero :
    (Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) 0) (1 : R) : Laurent R (r + 1)) = 1 := by
  simp only [Laurent.monomial]
  rw [AddMonoidAlgebra.one_def]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

private theorem fgPts_Tm_pow (a : ℤ) (k : ℕ) :
    (Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) a) (1 : R) : Laurent R (r + 1)) ^ k =
      Laurent.monomial (Fin.snoc 0 (k * a)) 1 := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, fgPts_Tm_zero]
  | succ k ih =>
    rw [pow_succ, ih, fgPts_Tm_mul]
    congr 2
    push_cast
    ring

private theorem fgPts_Tm_prod {ι : Type*} (s : Finset ι) (a : ι → ℤ) (b : ι → ℕ) :
    ∏ t ∈ s, (Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) (a t)) (1 : R) : Laurent R (r + 1)) ^ b t =
      Laurent.monomial (Fin.snoc 0 (∑ t ∈ s, (b t : ℤ) * a t)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, fgPts_Tm_zero]
  | @insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht, ih, fgPts_Tm_pow, fgPts_Tm_mul]

private theorem fgPts_FF_mem_adjoin (Gs : Set (Laurent R (r + 1)))
    (hB : ∀ a ∈ st.algebra, AddMonoidAlgebra.mapDomainAlgHom R R baseDegree a ∈ Algebra.adjoin R Gs)
    (hT : Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) 1) (1 : R) ∈ Algebra.adjoin R Gs)
    (hG : ∀ t, D.genPlus t ∈ Algebra.adjoin R Gs) (i : ℤ) (y : st.algebra) (hy : y ∈ D.FF i) :
    AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (y : Laurent R r) *
      Laurent.monomial (Fin.snoc 0 (-i)) 1 ∈ Algebra.adjoin R Gs := by
  have hTe : ∀ e : ℕ, Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) (e : ℤ)) (1 : R) ∈
      Algebra.adjoin R Gs := by
    intro e
    have := Subalgebra.pow_mem _ hT e
    rwa [fgPts_Tm_pow, mul_one] at this
  rw [D.FF_eq_span i] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    have hcoe : ((∏ t, D.gen t ^ b t : st.algebra) : Laurent R r) =
        ∏ t, (D.gen t : Laurent R r) ^ b t := by
      push_cast
      rfl
    have e1 : ∏ t, D.genPlus t ^ b t =
        (∏ t, AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (D.gen t : Laurent R r) ^ b t) *
          Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) (∑ t, (b t : ℤ) * (-(D.lvl t : ℤ)))) (1 : R) := by
      rw [← fgPts_Tm_prod, ← Finset.prod_mul_distrib]
      simp only [genPlus, mul_pow]
    have e2 : (∑ t, (b t : ℤ) * (-(D.lvl t : ℤ))) +
        (((∑ t, (b t : ℤ) * D.lvl t - i).toNat : ℕ) : ℤ) = -i := by
      rw [Int.toNat_of_nonneg (by linarith)]
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    have key : AddMonoidAlgebra.mapDomainAlgHom R R baseDegree
        ((∏ t, D.gen t ^ b t : st.algebra) : Laurent R r) * Laurent.monomial (Fin.snoc 0 (-i)) 1 =
        (∏ t, D.genPlus t ^ b t) * Laurent.monomial (Fin.snoc (0 : Fin r → ℤ)
          (((∑ t, (b t : ℤ) * D.lvl t - i).toNat : ℕ) : ℤ)) (1 : R) := by
      rw [hcoe, map_prod, e1, mul_assoc, fgPts_Tm_mul, e2]
      simp only [map_pow]
    rw [key]
    exact Subalgebra.mul_mem _
      (Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (hG t) _) (hTe _)
  | zero =>
    rw [ZeroMemClass.coe_zero, map_zero, zero_mul]
    exact Subalgebra.zero_mem _
  | add y z _ _ hy hz =>
    rw [Subalgebra.coe_add, map_add, add_mul]
    exact Subalgebra.add_mem _ hy hz
  | smul a y _ hy =>
    rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (hB a a.2) hy

private theorem fgPts_genPlus_mem (t : Fin D.m) : D.genPlus t ∈ D.plus := by
  obtain ⟨δ, hδ⟩ := D.gen_homogeneous t
  have hgt := eq_monomial_of_isHomogeneousOfDegree hδ
  set a := (D.gen t : Laurent R r).coeff δ with ha
  have hFF : D.gen t ∈ D.FF (D.lvl t) := by
    rw [D.FF_eq_span]
    refine Ideal.subset_span ⟨Finsupp.single t 1, ?_, ?_⟩
    · simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply]
  have heq : D.genPlus t = Laurent.monomial (Fin.snoc δ (-(D.lvl t : ℤ))) a := by
    rw [genPlus, hgt]
    change AddMonoidAlgebra.mapDomain baseDegree (AddMonoidAlgebra.single δ a) *
      AddMonoidAlgebra.single _ 1 = AddMonoidAlgebra.single _ a
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    change (Fin.snoc δ 0 : Fin (r + 1) → ℤ) + Fin.snoc 0 _ = _
    rw [fgPts_snoc_add, add_zero, zero_add]
  rw [heq]
  apply (D.plusStage 1 0 le_rfl).monomial_mem_algebra
  show a ∈ D.plusIdeal _
  refine Ideal.mem_inf.2 ⟨?_, Submodule.mem_comap.2 ?_⟩
  · rw [Fin.init_snoc]
    exact (D.gen t).2 δ
  · rw [Fin.init_snoc, Fin.snoc_last, neg_neg]
    refine Submodule.mem_map.2 ⟨D.gen t, hFF, ?_⟩
    show (D.gen t : Laurent R r) = AddMonoidAlgebra.single δ a
    exact hgt

private theorem fgPts_plus_fg (h : st.S1) : D.plus.FG := by
  classical
  obtain ⟨n, g, d, hg, hgen⟩ := fgPts_homogeneous_gens st.algebra st.algebra_isGraded h
  have hgS : ∀ i, g i ∈ st.algebra := fun i => hgen ▸ Algebra.subset_adjoin ⟨i, rfl⟩
  let Gs : Set (Laurent R (r + 1)) :=
    AddMonoidAlgebra.mapDomainAlgHom R R (baseDegree (r := r)) '' Set.range g ∪
      {Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) 1) (1 : R)} ∪ Set.range D.genPlus
  have hT1 : Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) 1) (1 : R) ∈ D.plus := by
    have hsingle : (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) = Fin.snoc 0 1 := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [(Fin.castSucc_lt_last i).ne]
    have := (D.plusStage 1 0 le_rfl).tau_mem (Fin.last r)
    rwa [Laurent.tau, hsingle] at this
  refine Subalgebra.fg_def.2 ⟨Gs, ?_, le_antisymm ?_ ?_⟩
  · exact (((Set.finite_range g).image _).union (Set.finite_singleton _)).union (Set.finite_range _)
  · rw [Algebra.adjoin_le_iff]
    rintro x ((⟨_, ⟨i, rfl⟩, rfl⟩ | hx) | ⟨t, rfl⟩)
    · exact D.mapDomain_baseDegree_mem_plus ⟨g i, hgS i⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact hT1
    · exact D.fgPts_genPlus_mem t
  · have hB : ∀ a ∈ st.algebra, AddMonoidAlgebra.mapDomainAlgHom R R baseDegree a ∈
        Algebra.adjoin R Gs := by
      intro a ha
      rw [← hgen] at ha
      have := (Subalgebra.mem_map (f := AddMonoidAlgebra.mapDomainAlgHom R R
        (baseDegree (r := r)))).2 ⟨a, ha, rfl⟩
      rw [AlgHom.map_adjoin] at this
      exact Algebra.adjoin_mono (Set.subset_union_left.trans Set.subset_union_left) this
    have hT : Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) 1) (1 : R) ∈ Algebra.adjoin R Gs :=
      Algebra.subset_adjoin (Or.inl (Or.inr rfl))
    have hG : ∀ t, D.genPlus t ∈ Algebra.adjoin R Gs := fun t =>
      Algebra.subset_adjoin (Or.inr ⟨t, rfl⟩)
    intro x hx
    rw [fgPts_sum_component x]
    refine Subalgebra.sum_mem _ fun w _ => ?_
    have hxw : x.coeff w ∈ D.plusIdeal w := (D.plusStage 1 0 le_rfl).mem_algebra.1 hx w
    obtain ⟨-, hxw2⟩ := Ideal.mem_inf.1 hxw
    obtain ⟨y, hyF, hyx⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hxw2)
    have key := D.fgPts_FF_mem_adjoin Gs hB hT hG (-(w (Fin.last r))) y hyF
    rw [neg_neg] at key
    convert key using 1
    have hyx' : (y : Laurent R r) = AddMonoidAlgebra.single (Fin.init w) (x.coeff w) := hyx
    rw [hyx']
    change AddMonoidAlgebra.single w (x.coeff w) = AddMonoidAlgebra.mapDomain baseDegree
      (AddMonoidAlgebra.single (Fin.init w) (x.coeff w)) * AddMonoidAlgebra.single _ 1
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    change w = (Fin.snoc (Fin.init w) 0 : Fin (r + 1) → ℤ) + Fin.snoc 0 (w (Fin.last r))
    rw [fgPts_snoc_add, add_zero, zero_add, Fin.snoc_init_self]

private theorem fgPts_prime_fg (n : ℕ) (G : Fin n → Laurent R (r + 1))
    (e : Fin n → (Fin (r + 1) → ℤ)) (hG : ∀ i, (G i).IsHomogeneousOfDegree (e i))
    (hgen : Algebra.adjoin R (Set.range G) = D.plus) : D.prime.FG := by
  classical
  have hnu : 0 < D.nu := D.one_le_nu
  have hGp : ∀ i, G i ∈ D.plus := fun i => hgen ▸ Algebra.subset_adjoin ⟨i, rfl⟩
  let GenA : Set (Laurent R (r + 1)) :=
    (fun b : Fin n → Fin D.nu => ∏ i, G i ^ (b i : ℕ)) '' {b | ∑ i, (b i : ℕ) • e i ∈ D.lattice} ∪
      Set.range (fun i => G i ^ D.nu)
  have hhom : ∀ y u, y ∈ D.plus → y.IsHomogeneousOfDegree u → u ∈ D.lattice → y ∈ D.prime := by
    intro y u hy hu hL
    refine (D.fgPts_mem_prime_iff y).2 ⟨hy, fun v hv => hu v ?_⟩
    rintro rfl
    exact hv hL
  have hprodmem : ∀ a : Fin n → ℕ, ∏ i, G i ^ a i ∈ D.plus := fun a =>
    Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hGp i) _
  refine Subalgebra.fg_def.2 ⟨GenA, ?_, le_antisymm ?_ ?_⟩
  · exact ((Set.toFinite _).image _).union (Set.finite_range _)
  · rw [Algebra.adjoin_le_iff]
    rintro y (⟨b, hb, rfl⟩ | ⟨i, rfl⟩)
    · exact hhom _ _ (hprodmem _) (fgPts_prod_homogeneous G e hG _ Finset.univ) hb
    · exact hhom _ _ (Subalgebra.pow_mem _ (hGp i) _) (fgPts_pow_homogeneous (hG i) _)
        (D.fgPts_nsmul_mem_lattice _)
  · intro x hx
    obtain ⟨hxp, hxL⟩ := (D.fgPts_mem_prime_iff x).1 hx
    let P : Laurent R (r + 1) → Laurent R (r + 1) := fun y =>
      AddMonoidAlgebra.ofCoeff (y.coeff.filter (· ∈ D.lattice))
    have hPx : P x = x := by
      apply AddMonoidAlgebra.coeff_injective
      show x.coeff.filter _ = x.coeff
      rw [Finsupp.filter_eq_self_iff]
      intro v hv
      by_contra h
      exact hv (hxL v h)
    have hmono : ∀ a : Fin n → ℕ, P (∏ i, G i ^ a i) ∈ Algebra.adjoin R GenA := by
      intro a
      have hh := fgPts_prod_homogeneous G e hG a Finset.univ
      by_cases hL : ∑ i, a i • e i ∈ D.lattice
      · have hP : P (∏ i, G i ^ a i) = ∏ i, G i ^ a i := by
          apply AddMonoidAlgebra.coeff_injective
          show Finsupp.filter _ _ = _
          rw [Finsupp.filter_eq_self_iff]
          intro v hv
          by_contra h
          exact hv (hh v (fun hve => h (hve ▸ hL)))
        rw [hP]
        have hdecomp : ∏ i, G i ^ a i =
            (∏ i, (G i ^ D.nu) ^ (a i / D.nu)) * ∏ i, G i ^ (a i % D.nu) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        have he : ∑ i, (a i % D.nu) • e i =
            ∑ i, a i • e i - ∑ i, D.nu • ((a i / D.nu) • e i) := by
          rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, ← add_smul, Nat.mod_add_div]
        have hrem : ∑ i, (a i % D.nu) • e i ∈ D.lattice := by
          rw [he]
          exact D.lattice.sub_mem hL (D.lattice.sum_mem fun i _ => D.fgPts_nsmul_mem_lattice _)
        have hfirst : ∏ i, (G i ^ D.nu) ^ (a i / D.nu) ∈ Algebra.adjoin R GenA :=
          Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
            (Algebra.subset_adjoin (show G i ^ D.nu ∈ GenA from Or.inr ⟨i, rfl⟩)) _
        have hrest : ∏ i, G i ^ (a i % D.nu) ∈ Algebra.adjoin R GenA :=
          Algebra.subset_adjoin (Set.mem_union_left _
            ⟨fun i => ⟨a i % D.nu, Nat.mod_lt _ hnu⟩, hrem, rfl⟩)
        rw [hdecomp]
        exact Subalgebra.mul_mem _ hfirst hrest
      · have hP : P (∏ i, G i ^ a i) = 0 := by
          apply AddMonoidAlgebra.coeff_injective
          show Finsupp.filter _ _ = (0 : Laurent R (r + 1)).coeff
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.filter_eq_zero_iff]
          intro v hv
          exact hh v (fun hve => hL (hve ▸ hv))
        rw [hP]
        exact Subalgebra.zero_mem _
    have hspan : ∀ y ∈ Submodule.span R (Submonoid.closure (Set.range G) : Set (Laurent R (r + 1))),
        P y ∈ Algebra.adjoin R GenA := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hy
        exact hmono a
      | zero =>
        have : P 0 = 0 := by
          apply AddMonoidAlgebra.coeff_injective
          show Finsupp.filter _ (0 : Laurent R (r + 1)).coeff = (0 : Laurent R (r + 1)).coeff
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.filter_zero]
        rw [this]
        exact Subalgebra.zero_mem _
      | add y z _ _ hy hz =>
        have : P (y + z) = P y + P z := by
          apply AddMonoidAlgebra.coeff_injective
          show Finsupp.filter _ (y + z).coeff = (P y + P z).coeff
          rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.filter_add]
        rw [this]
        exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy =>
        have : P (c • y) = c • P y := by
          apply AddMonoidAlgebra.coeff_injective
          show Finsupp.filter _ (c • y).coeff = (c • P y).coeff
          rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.filter_smul]
        rw [this]
        exact Subalgebra.smul_mem _ hy c
    have hxs : x ∈ Submodule.span R (Submonoid.closure (Set.range G) : Set (Laurent R (r + 1))) := by
      rw [← Algebra.adjoin_eq_span, hgen]
      exact hxp
    rw [← hPx]
    exact hspan x hxs

theorem next_S1 (h : st.S1) (M j : ℕ) (hM : 1 ≤ M) : (D.next M j hM).S1 := by
  obtain ⟨n, G, e, hG, hgen⟩ := fgPts_homogeneous_gens D.plus
    (D.plusStage 1 0 le_rfl).algebra_isGraded (D.fgPts_plus_fg h)
  have hprime := D.fgPts_prime_fg n G e hG hgen
  unfold AffineStage.S1
  rw [next_algebra]
  exact Subalgebra.fg_of_fg_map (D.next 1 0 le_rfl).algebra
    (AddMonoidAlgebra.mapDomainAlgHom R R D.degreeMap)
    (fun x y hxy => AddMonoidAlgebra.mapDomain_injective D.fgPts_degreeMap_injective hxy) hprime

def LambdaChoice (M j : ℕ) : Prop :=
  ∃ (c₀ M₀ : ℕ) (Φ : Finset ((Fin r → ℤ) →+ ℤ)), 1 ≤ c₀ ∧ j = c₀ * D.N.factorial ∧ j * M₀ < M ∧
    (∀ Q : Ideal st.algebra, Q.IsPrime → IsGoodPrime st.lam Q → ∀ δ : Fin r → ℤ,
      ((∃ i, δ = Pi.single i 1) ∨
        ∃ t, (D.gen t : Laurent R r) ≠ 0 ∧ (D.gen t : Laurent R r).IsHomogeneousOfDegree δ) →
      (M₀ : ℤ) • st.lam + (c₀ : ℤ) • δ ∈ degreeSet Q ∧ (M₀ : ℤ) • st.lam - (c₀ : ℤ) • δ ∈ degreeSet Q) ∧
    (∀ Q : Ideal st.algebra, Q.IsPrime → ¬ IsGoodPrime st.lam Q →
      ∃ φ ∈ Φ, (∀ n ∈ degreeSet Q, 0 ≤ φ n) ∧ φ st.lam < 0) ∧
    ∀ φ ∈ Φ, ∀ t δ, (D.gen t : Laurent R r) ≠ 0 → (D.gen t : Laurent R r).IsHomogeneousOfDegree δ →
      |φ δ| * (j : ℤ) < M

private theorem fgPts_nsmul_mem {k : ℕ} {N : Set (Fin k → ℤ)} (hzero : (0 : Fin k → ℤ) ∈ N)
    (hadd : ∀ x y, x ∈ N → y ∈ N → x + y ∈ N) {x : Fin k → ℤ} (hx : x ∈ N) (m : ℕ) :
    (m : ℤ) • x ∈ N := by
  induction m with
  | zero => simpa using hzero
  | succ m ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    exact hadd _ _ ih hx

private theorem fgPts_common {k : ℕ} {ι : Type*} (s : Finset ι) (Nf : ι → Set (Fin k → ℤ))
    (w : ι → (Fin k → ℤ)) (lam : Fin k → ℤ)
    (hzero : ∀ p, (0 : Fin k → ℤ) ∈ Nf p) (hadd : ∀ p x y, x ∈ Nf p → y ∈ Nf p → x + y ∈ Nf p)
    (hlam : ∀ p, lam ∈ Nf p)
    (h : ∀ p ∈ s, ∃ c M : ℕ, 1 ≤ c ∧ (M : ℤ) • lam + (c : ℤ) • w p ∈ Nf p) :
    ∃ c₀ M₀ : ℕ, 1 ≤ c₀ ∧ ∀ p ∈ s, (M₀ : ℤ) • lam + (c₀ : ℤ) • w p ∈ Nf p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, le_rfl, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | @insert q s hq ih =>
    obtain ⟨c₀, M₀, hc₀, hs⟩ := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    obtain ⟨c, M, hc, hqc⟩ := h q (Finset.mem_insert_self q s)
    refine ⟨c₀ * c, c * M₀ + c₀ * M, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · have e : ((c * M₀ + c₀ * M : ℕ) : ℤ) • lam + ((c₀ * c : ℕ) : ℤ) • w p =
          ((c₀ : ℕ) : ℤ) • ((M : ℤ) • lam + (c : ℤ) • w p) + ((c * M₀ : ℕ) : ℤ) • lam := by
        push_cast
        module
      rw [e]
      exact hadd _ _ _ (fgPts_nsmul_mem (hzero _) (hadd _) hqc _)
        (fgPts_nsmul_mem (hzero _) (hadd _) (hlam _) _)
    · have e : ((c * M₀ + c₀ * M : ℕ) : ℤ) • lam + ((c₀ * c : ℕ) : ℤ) • w p =
          ((c : ℕ) : ℤ) • ((M₀ : ℤ) • lam + (c₀ : ℤ) • w p) + ((c₀ * M : ℕ) : ℤ) • lam := by
        push_cast
        module
      rw [e]
      exact hadd _ _ _ (fgPts_nsmul_mem (hzero _) (hadd _) (hs p hp) _)
        (fgPts_nsmul_mem (hzero _) (hadd _) (hlam _) _)

theorem exists_lambdaChoice (h1 : st.S1) (h2 : st.S2) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ c : ℕ, 1 ≤ c → ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → D.LambdaChoice M (c * j₀) := by
  classical
  obtain ⟨n, g, d, hg, hgen⟩ := fgPts_homogeneous_gens st.algebra st.algebra_isGraded h1
  have hgS : ∀ i, g i ∈ st.algebra := fun i => hgen ▸ Algebra.subset_adjoin ⟨i, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : Fin n → st.algebra, ∀ i, (g' i : Laurent R r) = g i :=
    ⟨fun i => ⟨g i, hgS i⟩, fun i => rfl⟩
  have hgen' : Algebra.adjoin R (Set.range g') = ⊤ := by
    apply Subalgebra.map_injective (f := st.algebra.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    have : (st.algebra.val ∘ g') = g := funext fun i => hg' i
    rw [this, hgen]
  have hgd : ∀ i, ((g' i : st.algebra) : Laurent R r).IsHomogeneousOfDegree (d i) := fun i => by
    rw [hg']
    exact hg i
  obtain ⟨AQ, hAQ⟩ : ∃ AQ : Ideal st.algebra → Finset (Fin n), ∀ Q i, i ∈ AQ Q ↔ g' i ∉ Q :=
    ⟨fun Q => Finset.univ.filter (fun i => g' i ∉ Q), fun Q i => by simp⟩
  have hNA : ∀ Q Q' : Ideal st.algebra, Q.IsPrime → Q'.IsPrime → AQ Q = AQ Q' →
      degreeSet Q = degreeSet Q' := by
    intro Q Q' hQ hQ' h
    ext l
    rw [fgPts_mem_degreeSet_iff st.algebra_isGraded g' d hgd hgen' Q l,
      fgPts_mem_degreeSet_iff st.algebra_isGraded g' d hgd hgen' Q' l]
    have hi : ∀ i, g' i ∉ Q ↔ g' i ∉ Q' := fun i => by
      rw [← hAQ Q i, ← hAQ Q' i, h]
    simp only [hi]

  obtain ⟨dg, hdg⟩ : ∃ dg : Fin D.m → (Fin r → ℤ), ∀ t,
      (D.gen t : Laurent R r).IsHomogeneousOfDegree (dg t) :=
    ⟨fun t => Classical.choose (D.gen_homogeneous t), fun t => Classical.choose_spec (D.gen_homogeneous t)⟩
  let W : Finset (Fin r → ℤ) :=
    Finset.univ.image (fun i : Fin r => (Pi.single i 1 : Fin r → ℤ)) ∪ Finset.univ.image dg
  let W' : Finset (Fin r → ℤ) := W ∪ W.image Neg.neg
  let s : Finset (Finset (Fin n) × (Fin r → ℤ)) := Finset.univ ×ˢ W'
  let Nf : Finset (Fin n) × (Fin r → ℤ) → Set (Fin r → ℤ) := fun p =>
    {v | ∀ Q : Ideal st.algebra, Q.IsPrime → IsGoodPrime st.lam Q → AQ Q = p.1 → v ∈ degreeSet Q}
  have hgoodc : ∀ p : Finset (Fin n) × (Fin r → ℤ), ∃ c M : ℕ, 1 ≤ c ∧
      (M : ℤ) • st.lam + (c : ℤ) • p.2 ∈ Nf p := by
    intro p
    by_cases h : ∃ Q : Ideal st.algebra, Q.IsPrime ∧ IsGoodPrime st.lam Q ∧ AQ Q = p.1
    · obtain ⟨Q₀, hQ₀, hg₀, hA₀⟩ := h
      obtain ⟨c, M, hc, hmem⟩ := (h2 Q₀ hQ₀).1 hg₀ p.2
      refine ⟨c, M, hc, fun Q hQ _ hA => ?_⟩
      rw [hNA Q Q₀ hQ hQ₀ (hA.trans hA₀.symm)]
      exact hmem
    · exact ⟨1, 0, le_rfl, fun Q hQ hgQ hA => absurd ⟨Q, hQ, hgQ, hA⟩ h⟩
  obtain ⟨c₁, M₁, hc₁, hc₁M⟩ := fgPts_common s Nf (fun p => p.2) st.lam
    (fun p Q hQ _ _ => (@degreeSet_zero_mem_add_mem _ _ _ _ Q hQ).1)
    (fun p x y hx hy Q hQ hgQ hA => (@degreeSet_zero_mem_add_mem _ _ _ _ Q hQ).2 x y
      (hx Q hQ hgQ hA) (hy Q hQ hgQ hA))
    (fun p Q _ hgQ _ => hgQ) (fun p _ => hgoodc p)
  have hbadφ : ∀ A : Finset (Fin n), ∃ φ : (Fin r → ℤ) →+ ℤ, ∀ Q : Ideal st.algebra, Q.IsPrime →
      ¬ IsGoodPrime st.lam Q → AQ Q = A → (∀ v ∈ degreeSet Q, 0 ≤ φ v) ∧ φ st.lam < 0 := by
    intro A
    by_cases h : ∃ Q : Ideal st.algebra, Q.IsPrime ∧ ¬ IsGoodPrime st.lam Q ∧ AQ Q = A
    · obtain ⟨Q₀, hQ₀, hb₀, hA₀⟩ := h
      obtain ⟨φ, hφ, hφl⟩ := (h2 Q₀ hQ₀).2 hb₀
      refine ⟨φ, fun Q hQ _ hA => ?_⟩
      rw [hNA Q Q₀ hQ hQ₀ (hA.trans hA₀.symm)]
      exact ⟨hφ, hφl⟩
    · exact ⟨0, fun Q hQ hb hA => absurd ⟨Q, hQ, hb, hA⟩ h⟩
  choose φf hφf using hbadφ
  let Φ : Finset ((Fin r → ℤ) →+ ℤ) := Finset.univ.image φf
  refine ⟨c₁ * D.N.factorial, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
    (Nat.factorial_pos _).ne'), fun c hc => ?_⟩
  set j := c * (c₁ * D.N.factorial) with hj
  let S : ℕ := ∑ φ ∈ Φ, ∑ t, (|φ (dg t)| * (j : ℤ)).toNat
  refine ⟨j * (c * M₁) + 1 + S, fun M hM => ?_⟩
  refine ⟨c * c₁, c * M₁, Φ, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
    by rw [hj, mul_assoc], by omega, ?_, ?_, ?_⟩
  · intro Q hQ hgQ δ hδ
    have hδW : δ ∈ W := by
      rcases hδ with ⟨i, rfl⟩ | ⟨t, ht0, htδ⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      · rw [fgPts_degree_unique htδ (hdg t) ht0]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
    have hp : (AQ Q, δ) ∈ s := Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_union_left _ hδW⟩
    have hm : (AQ Q, -δ) ∈ s := Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨δ, hδW, rfl⟩)⟩
    have h1' := hc₁M _ hp Q hQ hgQ rfl
    have h2' := hc₁M _ hm Q hQ hgQ rfl
    have := hQ
    constructor
    · have e : ((c * M₁ : ℕ) : ℤ) • st.lam + ((c * c₁ : ℕ) : ℤ) • δ =
          (c : ℤ) • ((M₁ : ℤ) • st.lam + (c₁ : ℤ) • δ) := by
        push_cast
        module
      rw [e]
      exact fgPts_nsmul_mem (degreeSet_zero_mem_add_mem Q).1 (degreeSet_zero_mem_add_mem Q).2 h1' c
    · have e : ((c * M₁ : ℕ) : ℤ) • st.lam - ((c * c₁ : ℕ) : ℤ) • δ =
          (c : ℤ) • ((M₁ : ℤ) • st.lam + (c₁ : ℤ) • -δ) := by
        push_cast
        module
      rw [e]
      exact fgPts_nsmul_mem (degreeSet_zero_mem_add_mem Q).1 (degreeSet_zero_mem_add_mem Q).2 h2' c
  · intro Q hQ hbad
    exact ⟨φf (AQ Q), Finset.mem_image.2 ⟨AQ Q, Finset.mem_univ _, rfl⟩, hφf (AQ Q) Q hQ hbad rfl⟩
  · intro φ hφ t δ ht0 htδ
    rw [fgPts_degree_unique htδ (hdg t) ht0]
    have hterm : (|φ (dg t)| * (j : ℤ)).toNat ≤ S := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun φ : (Fin r → ℤ) →+ ℤ =>
        ∑ t, (|φ (dg t)| * (j : ℤ)).toNat) (fun _ _ => Nat.zero_le _) hφ)
      exact Finset.single_le_sum (f := fun t => (|φ (dg t)| * (j : ℤ)).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have h3 : ((|φ (dg t)| * (j : ℤ)).toNat : ℤ) ≤ (S : ℤ) := by exact_mod_cast hterm
    have h4 := Int.self_le_toNat (|φ (dg t)| * (j : ℤ))
    have h5 : ((j * (c * M₁) + 1 + S : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    push_cast at h5
    have h6 : (0 : ℤ) ≤ (j : ℤ) * ((c : ℤ) * (M₁ : ℤ)) := by positivity
    linarith

def Link (M j : ℕ) (hM : 1 ≤ M) : Prop :=
  (D.plusStage M j hM).S2 ∧ ∀ Q : Ideal D.plus, Q.IsPrime →
    (IsGoodPrime (D.plusStage M j hM).lam Q ↔
      IsGoodPrime st.lam (Q.comap D.includeBase) ∧
        ∃ (y : D.plus) (v : Fin (r + 1) → ℤ), (y : Laurent R (r + 1)).IsHomogeneousOfDegree v ∧
          v (Fin.last r) < 0 ∧ y ∉ Q)

private def plusLink_U (A : Type*) [CommRing A] (n : ℕ) (k : ℤ) : Laurent A (n + 1) :=
  Laurent.monomial (Fin.snoc 0 k) 1

private theorem plusLink_baseDegree_apply (u : Fin r → ℤ) :
    (baseDegree u : Fin (r + 1) → ℤ) = Fin.snoc u 0 := rfl

private theorem plusLink_snoc_add (a b : Fin r → ℤ) (c d : ℤ) :
    (Fin.snoc a c : Fin (r + 1) → ℤ) + Fin.snoc b d = Fin.snoc (a + b) (c + d) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

private theorem plusLink_U_add (a b : ℤ) :
    plusLink_U R r a * plusLink_U R r b = plusLink_U R r (a + b) := by
  simp only [plusLink_U, Laurent.monomial, AddMonoidAlgebra.single_mul_single, mul_one,
    plusLink_snoc_add, add_zero]

private theorem plusLink_U_zero : plusLink_U R r 0 = 1 := by
  rw [plusLink_U, Laurent.monomial, AddMonoidAlgebra.one_def]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

private theorem plusLink_U_pow (k : ℤ) (n : ℕ) :
    plusLink_U R r k ^ n = plusLink_U R r (n * k) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, plusLink_U_zero]
  | succ n ih =>
    rw [pow_succ, ih, plusLink_U_add]
    congr 1
    push_cast
    ring

private theorem plusLink_U_prod {ι : Type*} (s : Finset ι) (k : ι → ℤ) (b : ι → ℕ) :
    ∏ t ∈ s, plusLink_U R r (k t) ^ b t = plusLink_U R r (∑ t ∈ s, (b t : ℤ) * k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, plusLink_U_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, plusLink_U_pow, plusLink_U_add]

private theorem plusLink_coe_plusT : ((D.plusT : D.plus) : Laurent R (r + 1)) = plusLink_U R r 1 := by
  show Laurent.monomial (Pi.single (Fin.last r) 1) 1 = Laurent.monomial (Fin.snoc 0 1) 1
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [(Fin.castSucc_lt_last i).ne]

private theorem plusLink_inc_monomial (δ : Fin r → ℤ) (a : R) :
    AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (Laurent.monomial δ a) =
      Laurent.monomial (Fin.snoc δ 0 : Fin (r + 1) → ℤ) a := by
  show AddMonoidAlgebra.mapDomain _ _ = _
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem plusLink_inc_isHomogeneous {x : Laurent R r} {δ : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree δ) :
    Laurent.IsHomogeneousOfDegree (AddMonoidAlgebra.mapDomainAlgHom R R baseDegree x)
      (baseDegree δ) := by
  rw [eq_monomial_of_isHomogeneousOfDegree hx, plusLink_inc_monomial]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

private theorem plusLink_genPlus_eq (t : Fin D.m) :
    D.genPlus t = AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (D.gen t : Laurent R r) *
      plusLink_U R r (-(D.lvl t : ℤ)) := rfl

private theorem plusLink_genPlus_eq_monomial (t : Fin D.m) {δ : Fin r → ℤ}
    (hδ : (D.gen t : Laurent R r).IsHomogeneousOfDegree δ) :
    D.genPlus t = Laurent.monomial (Fin.snoc δ (-(D.lvl t : ℤ)))
      ((D.gen t : Laurent R r).coeff δ) := by
  rw [plusLink_genPlus_eq]
  conv_lhs => rw [eq_monomial_of_isHomogeneousOfDegree hδ, plusLink_inc_monomial]
  simp only [plusLink_U, Laurent.monomial, AddMonoidAlgebra.single_mul_single, mul_one,
    plusLink_snoc_add, add_zero, zero_add]

private theorem plusLink_genPlus_isHomogeneous (t : Fin D.m) {δ : Fin r → ℤ}
    (hδ : (D.gen t : Laurent R r).IsHomogeneousOfDegree δ) :
    (D.genPlus t).IsHomogeneousOfDegree (Fin.snoc δ (-(D.lvl t : ℤ))) := by
  rw [D.plusLink_genPlus_eq_monomial t hδ]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

private theorem plusLink_gen_mem_FF (t : Fin D.m) : D.gen t ∈ D.FF (D.lvl t) := by
  rw [D.FF_eq_span]
  refine Ideal.subset_span ⟨Finsupp.single t 1, ?_, ?_⟩
  · rw [Fintype.sum_eq_single t (fun s hs => by simp [hs])]
    simp
  · rw [Fintype.prod_eq_single t (fun s hs => by simp [hs])]
    simp

private theorem plusLink_genPlus_mem (t : Fin D.m) : D.genPlus t ∈ D.plus := by
  obtain ⟨δ, hδ⟩ := D.gen_homogeneous t
  rw [D.plusLink_genPlus_eq_monomial t hδ]
  apply (D.plusStage 1 0 le_rfl).monomial_mem_algebra
  show _ ∈ D.plusIdeal _
  refine Ideal.mem_inf.2 ⟨?_, Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨D.gen t, ?_, ?_⟩)⟩
  · rw [Fin.init_snoc]
    exact st.mem_algebra.1 (D.gen t).2 δ
  · show D.gen t ∈ D.FF _
    rw [Fin.snoc_last, neg_neg]
    exact D.plusLink_gen_mem_FF t
  · rw [Fin.init_snoc]
    exact eq_monomial_of_isHomogeneousOfDegree hδ

private def plusLink_h (t : Fin D.m) : D.plus := ⟨D.genPlus t, D.plusLink_genPlus_mem t⟩

private theorem plusLink_includeBase_gen (t : Fin D.m) :
    D.includeBase (D.gen t) = D.plusLink_h t * D.plusT ^ D.lvl t := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, plusLink_coe_plusT, plusLink_U_pow]
  show AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (D.gen t : Laurent R r) = D.genPlus t * _
  rw [plusLink_genPlus_eq, mul_assoc, plusLink_U_add,
    show -(D.lvl t : ℤ) + (D.lvl t : ℤ) * 1 = 0 by ring, plusLink_U_zero, mul_one]

private theorem plusLink_degree_unique {m : ℕ} {x : Laurent R m} {u w : Fin m → ℤ} (hx : x ≠ 0)
    (hu : x.IsHomogeneousOfDegree u) (hw : x.IsHomogeneousOfDegree w) : u = w := by
  by_contra h
  apply hx
  rw [eq_monomial_of_isHomogeneousOfDegree hu, hw u h]
  simp [Laurent.monomial]

private theorem plusLink_gen_ne_zero (Q : Ideal D.plus) (t : Fin D.m) (ht : D.plusLink_h t ∉ Q) :
    (D.gen t : Laurent R r) ≠ 0 := by
  intro h0
  apply ht
  have : D.plusLink_h t = 0 := Subtype.ext (by
    show D.genPlus t = 0
    rw [plusLink_genPlus_eq, h0, map_zero, zero_mul])
  rw [this]
  exact Q.zero_mem

private theorem plusLink_base_mem (Q : Ideal D.plus) {u : Fin r → ℤ}
    (hu : u ∈ degreeSet (Q.comap D.includeBase)) : baseDegree u ∈ degreeSet Q := by
  obtain ⟨x, hx, hxQ⟩ := hu
  exact ⟨D.includeBase x, plusLink_inc_isHomogeneous hx, hxQ⟩

private def plusLink_gens : Set (Laurent R (r + 1)) :=
  {z | (∃ x : st.algebra, (x : Laurent R r).IsHomogeneous ∧
      z = AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (x : Laurent R r)) ∨
    z = plusLink_U R r 1 ∨ ∃ t, z = D.genPlus t}

private theorem plusLink_inc_mem_adjoin (x : st.algebra) :
    AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (x : Laurent R r) ∈
      Algebra.adjoin R D.plusLink_gens := by
  rw [primePts_sum_component st.algebra_isGraded x, AddSubmonoidClass.coe_finsetSum, map_sum]
  exact Subalgebra.sum_mem _ fun l _ => Algebra.subset_adjoin (Or.inl
    ⟨⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩,
      ⟨l, Laurent.monomial_isHomogeneousOfDegree l _⟩, rfl⟩)

private theorem plusLink_FF_mem_adjoin (i : ℤ) (x : st.algebra) (hx : x ∈ D.FF i) :
    AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (x : Laurent R r) * plusLink_U R r (-i) ∈
      Algebra.adjoin R D.plusLink_gens := by
  rw [D.FF_eq_span i] at hx
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, hb, rfl⟩ := hg
    have key : AddMonoidAlgebra.mapDomainAlgHom R R baseDegree
        ((∏ t, D.gen t ^ b t : st.algebra) : Laurent R r) * plusLink_U R r (-i) =
        (∏ t, D.genPlus t ^ b t) * plusLink_U R r (∑ t, (b t : ℤ) * D.lvl t - i) := by
      simp only [plusLink_genPlus_eq, mul_pow, Finset.prod_mul_distrib,
        SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, map_prod, map_pow]
      rw [plusLink_U_prod, mul_assoc, plusLink_U_add]
      congr 1
      congr 1
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    rw [key]
    refine mul_mem (prod_mem fun t _ => pow_mem
      (Algebra.subset_adjoin (show D.genPlus t ∈ D.plusLink_gens from Or.inr (Or.inr ⟨t, rfl⟩))) _) ?_
    have hn : 0 ≤ ∑ t, (b t : ℤ) * D.lvl t - i := by linarith
    rw [show ∑ t, (b t : ℤ) * D.lvl t - i =
      (((∑ t, (b t : ℤ) * D.lvl t - i).toNat : ℕ) : ℤ) * 1 by
        rw [mul_one, Int.toNat_of_nonneg hn], ← plusLink_U_pow]
    exact pow_mem (Algebra.subset_adjoin
      (show plusLink_U R r 1 ∈ D.plusLink_gens from Or.inr (Or.inl rfl))) _
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Subalgebra.coe_add, map_add, add_mul]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, mul_assoc]
    exact mul_mem (D.plusLink_inc_mem_adjoin a) hx

private theorem plusLink_mem_adjoin (y : D.plus) :
    (y : Laurent R (r + 1)) ∈ Algebra.adjoin R D.plusLink_gens := by
  have hS : IsGradedSubalgebra D.plus := (D.plusStage 1 0 le_rfl).algebra_isGraded
  rw [primePts_sum_component hS y, AddSubmonoidClass.coe_finsetSum]
  refine Subalgebra.sum_mem _ fun v _ => ?_
  show Laurent.monomial v ((y : Laurent R (r + 1)).coeff v) ∈ _
  have ha : (y : Laurent R (r + 1)).coeff v ∈ D.plusIdeal v :=
    (D.plusStage 1 0 le_rfl).mem_algebra.1 y.2 v
  obtain ⟨x, hx, hxa⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 (Ideal.mem_inf.1 ha).2)
  have hx' : (x : Laurent R r) = Laurent.monomial (Fin.init v) ((y : Laurent R (r + 1)).coeff v) :=
    hxa
  have e : Laurent.monomial v ((y : Laurent R (r + 1)).coeff v) =
      AddMonoidAlgebra.mapDomainAlgHom R R baseDegree (x : Laurent R r) *
        plusLink_U R r (-(-v (Fin.last r))) := by
    rw [hx', neg_neg, plusLink_inc_monomial]
    simp only [plusLink_U, Laurent.monomial, AddMonoidAlgebra.single_mul_single, mul_one,
      plusLink_snoc_add, add_zero, zero_add, Fin.snoc_init_self]
  rw [e]
  exact D.plusLink_FF_mem_adjoin _ x hx

private theorem plusLink_mem_of_neg (Q : Ideal D.plus) (ψ : (Fin (r + 1) → ℤ) →+ ℤ)
    (h1 : ∀ (x : st.algebra) (δ : Fin r → ℤ), (x : Laurent R r).IsHomogeneousOfDegree δ →
      ψ (baseDegree δ) < 0 → D.includeBase x ∈ Q)
    (h2 : ψ (Fin.snoc 0 1) < 0 → D.plusT ∈ Q)
    (h3 : ∀ (t : Fin D.m) (w : Fin (r + 1) → ℤ), (D.genPlus t).IsHomogeneousOfDegree w →
      ψ w < 0 → D.plusLink_h t ∈ Q)
    (y : D.plus) (w : Fin (r + 1) → ℤ) (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree w)
    (hw : ψ w < 0) : y ∈ Q := by
  have hS : IsGradedSubalgebra D.plus := (D.plusStage 1 0 le_rfl).algebra_isGraded
  have hT : plusLink_U R r 1 ∈ D.plus := by
    rw [← D.plusLink_coe_plusT]
    exact D.plusT.2
  have hmon : ∀ z ∈ Submonoid.closure D.plusLink_gens, ∃ hz : z ∈ D.plus, ∃ u,
      z.IsHomogeneousOfDegree u ∧ (ψ u < 0 → (⟨z, hz⟩ : D.plus) ∈ Q) := by
    intro z hz
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      rcases hz with ⟨x, ⟨δ, hδ⟩, rfl⟩ | rfl | ⟨t, rfl⟩
      · exact ⟨(D.includeBase x).2, baseDegree δ, plusLink_inc_isHomogeneous hδ,
          fun h => h1 x δ hδ h⟩
      · refine ⟨hT, Fin.snoc 0 1, Laurent.monomial_isHomogeneousOfDegree _ _, fun h => ?_⟩
        have : (⟨plusLink_U R r 1, hT⟩ : D.plus) = D.plusT := Subtype.ext D.plusLink_coe_plusT.symm
        rw [this]
        exact h2 h
      · obtain ⟨δ, hδ⟩ := D.gen_homogeneous t
        exact ⟨D.plusLink_genPlus_mem t, _, D.plusLink_genPlus_isHomogeneous t hδ,
          fun h => h3 t _ (D.plusLink_genPlus_isHomogeneous t hδ) h⟩
    | one =>
      refine ⟨one_mem _, 0, ?_, fun h => absurd h (by rw [map_zero]; exact lt_irrefl 0)⟩
      rw [AddMonoidAlgebra.one_def]
      exact Laurent.monomial_isHomogeneousOfDegree 0 1
    | mul a b _ _ ha hb =>
      obtain ⟨ha', u, hu, hua⟩ := ha
      obtain ⟨hb', u', hu', hub⟩ := hb
      refine ⟨mul_mem ha' hb', u + u', isHomogeneousOfDegree_mul hu hu', fun h => ?_⟩
      rw [map_add] at h
      have : (⟨a * b, mul_mem ha' hb'⟩ : D.plus) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
      rw [this]
      rcases lt_or_ge (ψ u) 0 with h' | h'
      · exact Q.mul_mem_right _ (hua h')
      · exact Q.mul_mem_left _ (hub (by linarith))
  have hspan : ∀ z ∈ Submodule.span R (Submonoid.closure D.plusLink_gens : Set (Laurent R (r + 1))),
      ∃ hz : z ∈ D.plus, ∀ u, ψ u < 0 →
        (⟨Laurent.component z u, hS z hz u⟩ : D.plus) ∈ Q := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨hz', u, hu, hQ⟩ := hmon z hz
      refine ⟨hz', fun u' hu' => ?_⟩
      by_cases huu : u' = u
      · subst huu
        have : (⟨Laurent.component z u', hS z hz' u'⟩ : D.plus) = ⟨z, hz'⟩ :=
          Subtype.ext (eq_monomial_of_isHomogeneousOfDegree hu).symm
        rw [this]
        exact hQ hu'
      · have : (⟨Laurent.component z u', hS z hz' u'⟩ : D.plus) = 0 :=
          Subtype.ext (by simp [Laurent.component, Laurent.monomial, hu u' huu])
        rw [this]
        exact Q.zero_mem
    | zero =>
      refine ⟨zero_mem _, fun u _ => ?_⟩
      convert Q.zero_mem using 1
      apply Subtype.ext
      simp [Laurent.component, Laurent.monomial]
    | add a b _ _ ha hb =>
      obtain ⟨ha', hua⟩ := ha
      obtain ⟨hb', hub⟩ := hb
      refine ⟨add_mem ha' hb', fun u hu => ?_⟩
      have : (⟨Laurent.component (a + b) u, hS _ (add_mem ha' hb') u⟩ : D.plus) =
          ⟨Laurent.component a u, hS a ha' u⟩ + ⟨Laurent.component b u, hS b hb' u⟩ :=
        Subtype.ext (by simp [Laurent.component, Laurent.monomial, AddMonoidAlgebra.single_add])
      rw [this]
      exact Q.add_mem (hua u hu) (hub u hu)
    | smul c a _ ha =>
      obtain ⟨ha', hua⟩ := ha
      refine ⟨Subalgebra.smul_mem _ ha' c, fun u hu => ?_⟩
      have : (⟨Laurent.component (c • a) u, hS _ (Subalgebra.smul_mem _ ha' c) u⟩ : D.plus) =
          c • ⟨Laurent.component a u, hS a ha' u⟩ :=
        Subtype.ext (by simp [Laurent.component, Laurent.monomial, AddMonoidAlgebra.smul_single])
      rw [this, Algebra.smul_def]
      exact Q.mul_mem_left _ (hua u hu)
  have hy' := D.plusLink_mem_adjoin y
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hy'
  obtain ⟨hz, hcomp⟩ := hspan _ hy'
  have := hcomp w hw
  convert this using 1
  exact Subtype.ext (eq_monomial_of_isHomogeneousOfDegree hy)

private theorem plusLink_exists_h (Q : Ideal D.plus) (y : D.plus) (v : Fin (r + 1) → ℤ)
    (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree v) (hv : v (Fin.last r) < 0)
    (hyQ : y ∉ Q) : ∃ t, D.plusLink_h t ∉ Q := by
  by_contra hall
  push Not at hall
  apply hyQ
  refine D.plusLink_mem_of_neg Q (Pi.evalAddMonoidHom (fun _ : Fin (r + 1) => ℤ) (Fin.last r))
    (fun x δ _ h => absurd h ?_) (fun h => absurd h ?_) (fun t _ _ _ => hall t) y v hy hv
  · show ¬ (Fin.snoc δ 0 : Fin (r + 1) → ℤ) (Fin.last r) < 0
    simp
  · show ¬ (Fin.snoc 0 1 : Fin (r + 1) → ℤ) (Fin.last r) < 0
    simp

private def plusLink_initHom : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) where
  toFun := Fin.init
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem plusLink_bad {M j : ℕ} (hM : 1 ≤ M) (hj1 : 1 ≤ j) (Q : Ideal D.plus) [Q.IsPrime]
    (φ : (Fin r → ℤ) →+ ℤ) (hφ : ∀ n ∈ degreeSet (Q.comap D.includeBase), 0 ≤ φ n)
    (hφl : φ st.lam < 0)
    (hφb : ∀ t δ, (D.gen t : Laurent R r) ≠ 0 → (D.gen t : Laurent R r).IsHomogeneousOfDegree δ →
      |φ δ| * (j : ℤ) < M) :
    ∃ ψ : (Fin (r + 1) → ℤ) →+ ℤ, (∀ n ∈ degreeSet Q, 0 ≤ ψ n) ∧ ψ (D.plusStage M j hM).lam < 0 := by
  have hbase : ∀ (x : st.algebra) (δ : Fin r → ℤ), (x : Laurent R r).IsHomogeneousOfDegree δ →
      φ δ < 0 → D.includeBase x ∈ Q := by
    intro x δ hx hδ
    by_contra hxQ
    exact absurd (hφ δ ⟨x, hx, hxQ⟩) (not_le.2 hδ)
  have hgenfacts : ∀ t w, (D.genPlus t).IsHomogeneousOfDegree w → D.plusLink_h t ∉ Q →
      ∃ δ, (D.gen t : Laurent R r) ≠ 0 ∧ (D.gen t : Laurent R r).IsHomogeneousOfDegree δ ∧
        w = Fin.snoc δ (-(D.lvl t : ℤ)) := by
    intro t w hw hn
    obtain ⟨δ, hδ⟩ := D.gen_homogeneous t
    refine ⟨δ, D.plusLink_gen_ne_zero Q t hn, hδ, ?_⟩
    have hne : D.genPlus t ≠ 0 := fun h0 => hn (by
      have : D.plusLink_h t = 0 := Subtype.ext h0
      rw [this]
      exact Q.zero_mem)
    exact plusLink_degree_unique hne hw (D.plusLink_genPlus_isHomogeneous t hδ)
  have hlp : (D.plusStage M j hM).lam = Fin.snoc ((M : ℤ) • st.lam) (-(j : ℤ)) := rfl
  have hMφ : (M : ℤ) * φ st.lam ≤ -M := by
    have : (1 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  by_cases hT : D.plusT ∈ Q
  · have hjpos : (0 : ℤ) < j := by exact_mod_cast hj1
    set K : ℤ := ((M : ℤ) - 1) / j with hK
    have hK0 : 0 ≤ K := Int.ediv_nonneg (by omega) hjpos.le
    have hKj : K * j ≤ M - 1 := Int.ediv_mul_le _ hjpos.ne'
    have hKb : ∀ t δ, (D.gen t : Laurent R r) ≠ 0 →
        (D.gen t : Laurent R r).IsHomogeneousOfDegree δ → |φ δ| ≤ K := by
      intro t δ h1 h2
      rw [hK, Int.le_ediv_iff_mul_le hjpos]
      have := hφb t δ h1 h2
      omega
    let ψ : (Fin (r + 1) → ℤ) →+ ℤ := φ.comp plusLink_initHom -
      K • Pi.evalAddMonoidHom (fun _ : Fin (r + 1) => ℤ) (Fin.last r)
    have hψ : ∀ v, ψ v = φ (Fin.init v) - K * v (Fin.last r) := fun v => rfl
    refine ⟨ψ, fun n hn => ?_, ?_⟩
    · obtain ⟨y, hy, hyQ⟩ := hn
      by_contra hneg
      apply hyQ
      refine D.plusLink_mem_of_neg Q ψ (fun x δ hx h => hbase x δ hx ?_) (fun _ => hT)
        (fun t w hw h => ?_) y n hy (not_le.1 hneg)
      · rw [hψ, plusLink_baseDegree_apply, Fin.init_snoc, Fin.snoc_last] at h
        linarith
      · by_contra hn'
        obtain ⟨δ, hne, hδ, rfl⟩ := hgenfacts t w hw hn'
        rw [hψ, Fin.init_snoc, Fin.snoc_last] at h
        have h1 := hKb t δ hne hδ
        have hl : (1 : ℤ) ≤ D.lvl t := by exact_mod_cast D.one_le_lvl t
        have habs := neg_abs_le (φ δ)
        nlinarith
    · rw [hψ, hlp, Fin.init_snoc, Fin.snoc_last, map_zsmul, smul_eq_mul]
      nlinarith
  · refine ⟨φ.comp plusLink_initHom, fun n hn => ?_, ?_⟩
    · obtain ⟨y, hy, hyQ⟩ := hn
      by_contra hneg
      apply hyQ
      refine D.plusLink_mem_of_neg Q (φ.comp plusLink_initHom) (fun x δ hx h => hbase x δ hx ?_)
        (fun h => absurd h ?_) (fun t w hw h => ?_) y n hy (not_le.1 hneg)
      · change φ (Fin.init (Fin.snoc δ 0 : Fin (r + 1) → ℤ)) < 0 at h
        rwa [Fin.init_snoc] at h
      · show ¬ φ (Fin.init (Fin.snoc 0 1 : Fin (r + 1) → ℤ)) < 0
        rw [Fin.init_snoc, map_zero]
        exact lt_irrefl 0
      · by_contra hn'
        obtain ⟨δ, hne, hδ, rfl⟩ := hgenfacts t w hw hn'
        change φ (Fin.init (Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ)) < 0 at h
        rw [Fin.init_snoc] at h
        have hxQ : D.gen t ∉ Q.comap D.includeBase := by
          intro hm
          rw [Ideal.mem_comap, plusLink_includeBase_gen] at hm
          rcases Ideal.IsPrime.mem_or_mem ‹_› hm with h' | h'
          · exact hn' h'
          · exact hT (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h')
        exact absurd (hφ δ ⟨D.gen t, hδ, hxQ⟩) (not_le.2 h)
    · show φ (Fin.init ((D.plusStage M j hM).lam)) < 0
      rw [hlp, Fin.init_snoc, map_zsmul, smul_eq_mul]
      nlinarith

private theorem plusLink_pos {M j : ℕ} (hM : 1 ≤ M) (hc : D.LambdaChoice M j) (Q : Ideal D.plus)
    (hQp : Q.IsPrime) (hq : IsGoodPrime st.lam (Q.comap D.includeBase)) (t : Fin D.m)
    (ht : D.plusLink_h t ∉ Q) :
    ∃ δ : Fin r → ℤ, (Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ) ∈ degreeSet Q ∧
      (D.plusStage M j hM).lam ∈ degreeSet Q ∧
      (D.plusStage M j hM).lam - baseDegree st.lam ∈ degreeSet Q ∧
      (D.plusStage M j hM).lam - Fin.snoc δ (-(D.lvl t : ℤ)) ∈ degreeSet Q := by
  have := hQp
  obtain ⟨c₀, M₀, Φ, hc₀, hj, hjM, hgood, -, -⟩ := hc
  obtain ⟨δ, hδ⟩ := D.gen_homogeneous t
  have hne := D.plusLink_gen_ne_zero Q t ht
  have hA : (Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ) ∈ degreeSet Q :=
    ⟨D.plusLink_h t, D.plusLink_genPlus_isHomogeneous t hδ, ht⟩
  have hB := D.plusLink_base_mem Q
    (hgood _ (Ideal.comap_isPrime _ _) hq δ (Or.inr ⟨t, hne, hδ⟩)).2
  have hC := D.plusLink_base_mem Q hq
  obtain ⟨K₁, hK⟩ := Nat.dvd_factorial (D.one_le_lvl t) (D.lvl_le t)
  have hK1 : 1 ≤ K₁ := by
    rcases Nat.eq_zero_or_pos K₁ with h | h
    · rw [h, mul_zero] at hK
      exact absurd hK (Nat.factorial_ne_zero _)
    · exact h
  have hKj : K₁ ≤ j := by
    rw [hj, hK]
    calc K₁ = 1 * (1 * K₁) := by ring
      _ ≤ c₀ * (D.lvl t * K₁) := Nat.mul_le_mul hc₀ (Nat.mul_le_mul (D.one_le_lvl t) le_rfl)
  obtain ⟨e, he⟩ : ∃ e, M = K₁ * M₀ + e + 1 :=
    ⟨M - K₁ * M₀ - 1, by have := Nat.mul_le_mul_right M₀ hKj; omega⟩
  obtain ⟨m', hm⟩ : ∃ m', c₀ * K₁ = m' + 1 :=
    ⟨c₀ * K₁ - 1, by have := Nat.mul_le_mul hc₀ hK1; omega⟩
  have hM' : (M : ℤ) = K₁ * M₀ + e + 1 := by exact_mod_cast he
  have hm' : (c₀ : ℤ) * K₁ = m' + 1 := by exact_mod_cast hm
  have hj' : (j : ℤ) = c₀ * D.N.factorial := by exact_mod_cast hj
  have hK' : (D.N.factorial : ℤ) = D.lvl t * K₁ := by exact_mod_cast hK
  have hid : (D.plusStage M j hM).lam =
      ((m' + 1 : ℕ) : ℤ) • (Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ) +
        (K₁ : ℤ) • baseDegree ((M₀ : ℤ) • st.lam - (c₀ : ℤ) • δ) +
        ((e + 1 : ℕ) : ℤ) • baseDegree st.lam := by
    show (Fin.snoc ((M : ℤ) • st.lam) (-(j : ℤ)) : Fin (r + 1) → ℤ) = _
    rw [plusLink_baseDegree_apply, plusLink_baseDegree_apply]
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (-1 : ℤ) * hj' + (-(c₀ : ℤ)) * hK' + (-(D.lvl t : ℤ)) * hm'
    · simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      linear_combination (st.lam i) * hM' + (δ i) * hm'
  have hadd := (degreeSet_zero_mem_add_mem Q).2
  refine ⟨δ, hA, ?_, ?_, ?_⟩
  · rw [hid]
    exact hadd _ _ (hadd _ _ (primePts_nsmul_mem Q hA _) (primePts_nsmul_mem Q hB _))
      (primePts_nsmul_mem Q hC _)
  · have : (D.plusStage M j hM).lam - baseDegree st.lam =
        ((m' + 1 : ℕ) : ℤ) • (Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ) +
          (K₁ : ℤ) • baseDegree ((M₀ : ℤ) • st.lam - (c₀ : ℤ) • δ) +
          ((e : ℕ) : ℤ) • baseDegree st.lam := by
      rw [hid]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    rw [this]
    exact hadd _ _ (hadd _ _ (primePts_nsmul_mem Q hA _) (primePts_nsmul_mem Q hB _))
      (primePts_nsmul_mem Q hC _)
  · have : (D.plusStage M j hM).lam - Fin.snoc δ (-(D.lvl t : ℤ)) =
        ((m' : ℕ) : ℤ) • (Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ) +
          (K₁ : ℤ) • baseDegree ((M₀ : ℤ) • st.lam - (c₀ : ℤ) • δ) +
          ((e + 1 : ℕ) : ℤ) • baseDegree st.lam := by
      rw [hid]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    rw [this]
    exact hadd _ _ (hadd _ _ (primePts_nsmul_mem Q hA _) (primePts_nsmul_mem Q hB _))
      (primePts_nsmul_mem Q hC _)

theorem link_of_lambdaChoice (h2 : st.S2) {M j : ℕ} (hM : 1 ≤ M) (hc : D.LambdaChoice M j) :
    D.Link M j hM := by
  have hj1 : 1 ≤ j := by
    obtain ⟨c₀, -, -, hc₀, hj, -⟩ := hc
    rw [hj]
    exact Nat.mul_pos hc₀ (Nat.factorial_pos _)
  have hlp : (D.plusStage M j hM).lam = Fin.snoc ((M : ℤ) • st.lam) (-(j : ℤ)) := rfl
  have hbadq : ∀ Q : Ideal D.plus, Q.IsPrime → ¬ IsGoodPrime st.lam (Q.comap D.includeBase) →
      ∃ ψ : (Fin (r + 1) → ℤ) →+ ℤ, (∀ n ∈ degreeSet Q, 0 ≤ ψ n) ∧
        ψ (D.plusStage M j hM).lam < 0 := by
    intro Q hQ hq
    obtain ⟨c₀, M₀, Φ, -, -, -, -, hbad, hΦ⟩ := hc
    obtain ⟨φ, hφΦ, hφ, hφl⟩ := hbad _ (Ideal.comap_isPrime _ _) hq
    exact D.plusLink_bad hM hj1 Q φ hφ hφl (fun t δ h1 h2 => hΦ φ hφΦ t δ h1 h2)
  have hallneg : ∀ Q : Ideal D.plus, ¬ (∃ (y : D.plus) (v : Fin (r + 1) → ℤ),
      (y : Laurent R (r + 1)).IsHomogeneousOfDegree v ∧ v (Fin.last r) < 0 ∧ y ∉ Q) →
      ∃ ψ : (Fin (r + 1) → ℤ) →+ ℤ, (∀ n ∈ degreeSet Q, 0 ≤ ψ n) ∧
        ψ (D.plusStage M j hM).lam < 0 := by
    intro Q hn
    refine ⟨Pi.evalAddMonoidHom (fun _ : Fin (r + 1) => ℤ) (Fin.last r), fun n hn' => ?_, ?_⟩
    · obtain ⟨y, hy, hyQ⟩ := hn'
      by_contra h
      exact hn ⟨y, n, hy, not_le.1 h, hyQ⟩
    · show (D.plusStage M j hM).lam (Fin.last r) < 0
      rw [hlp, Fin.snoc_last]
      omega
  have hiff : ∀ Q : Ideal D.plus, Q.IsPrime →
      (IsGoodPrime (D.plusStage M j hM).lam Q ↔
        IsGoodPrime st.lam (Q.comap D.includeBase) ∧
          ∃ (y : D.plus) (v : Fin (r + 1) → ℤ), (y : Laurent R (r + 1)).IsHomogeneousOfDegree v ∧
            v (Fin.last r) < 0 ∧ y ∉ Q) := by
    intro Q hQ
    have := hQ
    constructor
    · intro hg
      obtain ⟨y, hy, hyQ⟩ := hg
      refine ⟨?_, y, _, hy, by rw [hlp, Fin.snoc_last]; omega, hyQ⟩
      by_contra hq
      obtain ⟨ψ, hψ, hψl⟩ := hbadq Q hQ hq
      exact absurd (hψ _ ⟨y, hy, hyQ⟩) (not_le.2 hψl)
    · rintro ⟨hq, y, v, hy, hv, hyQ⟩
      obtain ⟨t, ht⟩ := D.plusLink_exists_h Q y v hy hv hyQ
      exact (D.plusLink_pos hM hc Q hQ hq t ht).choose_spec.2.1
  refine ⟨fun Q hQ => ⟨fun hg δ' => ?_, fun hng => ?_⟩, hiff⟩
  · have hQ' : @Ideal.IsPrime D.plus _ Q := hQ
    obtain ⟨hq, y, v, hy, hv, hyQ⟩ := (hiff Q hQ).1 hg
    obtain ⟨t, ht⟩ := D.plusLink_exists_h Q y v hy hv hyQ
    obtain ⟨δ, hA, -, hC, hAl⟩ := D.plusLink_pos hM hc Q hQ' hq t ht
    have hadd := (degreeSet_zero_mem_add_mem Q).2
    set lp := (D.plusStage M j hM).lam with hlpdef
    let Fine : (Fin (r + 1) → ℤ) → Prop := fun z =>
      ∃ c M' : ℕ, 1 ≤ c ∧ (M' : ℤ) • lp + (c : ℤ) • z ∈ degreeSet Q
    have fmem : ∀ z ∈ degreeSet Q, Fine z := fun z hz => ⟨1, 0, le_rfl, by simpa using hz⟩
    have fadd : ∀ a b, Fine a → Fine b → Fine (a + b) := by
      rintro a b ⟨c1, M1, hc1, h1⟩ ⟨c2, M2, hc2, h2'⟩
      refine ⟨c1 * c2, c2 * M1 + c1 * M2, Nat.mul_pos hc1 hc2, ?_⟩
      have : ((c2 * M1 + c1 * M2 : ℕ) : ℤ) • lp + ((c1 * c2 : ℕ) : ℤ) • (a + b) =
          (c2 : ℤ) • ((M1 : ℤ) • lp + (c1 : ℤ) • a) + (c1 : ℤ) • ((M2 : ℤ) • lp + (c2 : ℤ) • b) := by
        push_cast
        module
      rw [this]
      exact hadd _ _ (primePts_nsmul_mem Q h1 c2) (primePts_nsmul_mem Q h2' c1)
    have fdiv : ∀ z (n : ℕ), 1 ≤ n → Fine ((n : ℤ) • z) → Fine z := by
      rintro z n hn ⟨c, M', hc, h⟩
      refine ⟨c * n, M', Nat.mul_pos hc hn, ?_⟩
      rw [show ((c * n : ℕ) : ℤ) • z = (c : ℤ) • ((n : ℤ) • z) by push_cast; rw [mul_smul]]
      exact h
    have fnsmul : ∀ z (n : ℕ), Fine z → Fine ((n : ℤ) • z) := by
      intro z n hz
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_smul]
        exact fmem 0 (degreeSet_zero_mem_add_mem Q).1
      | succ n ih =>
        rw [Nat.cast_succ, add_smul, one_smul]
        exact fadd _ _ ih hz
    have fbase : ∀ u, Fine (baseDegree u) := by
      intro u
      obtain ⟨c, M', hc, hmem⟩ :=
        (h2 (Q.comap D.includeBase) (Ideal.comap_isPrime D.includeBase Q)).1 hq u
      refine ⟨c, M', hc, ?_⟩
      have := hadd _ _ (D.plusLink_base_mem Q hmem) (primePts_nsmul_mem Q hC M')
      convert this using 1
      rw [map_add, map_zsmul, map_zsmul]
      module
    have fA := fmem _ hA
    have fnegA : Fine (-(Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ)) := by
      refine ⟨1, 1, le_rfl, ?_⟩
      have e : ((1 : ℕ) : ℤ) • lp + ((1 : ℕ) : ℤ) • (-(Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ)) =
          lp - Fin.snoc δ (-(D.lvl t : ℤ)) := by
        simp [sub_eq_add_neg]
      rw [e]
      exact hAl
    have hl : 1 ≤ D.lvl t := D.one_le_lvl t
    have fdown : Fine (Fin.snoc 0 (-1)) := by
      refine fdiv _ (D.lvl t) hl ?_
      have : ((D.lvl t : ℕ) : ℤ) • (Fin.snoc 0 (-1) : Fin (r + 1) → ℤ) =
          Fin.snoc δ (-(D.lvl t : ℤ)) + baseDegree (-δ) := by
        rw [plusLink_baseDegree_apply, plusLink_snoc_add]
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [this]
      exact fadd _ _ fA (fbase _)
    have fup : Fine (Fin.snoc 0 1) := by
      refine fdiv _ (D.lvl t) hl ?_
      have : ((D.lvl t : ℕ) : ℤ) • (Fin.snoc 0 1 : Fin (r + 1) → ℤ) =
          -(Fin.snoc δ (-(D.lvl t : ℤ)) : Fin (r + 1) → ℤ) + baseDegree δ := by
        rw [plusLink_baseDegree_apply]
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [this]
      exact fadd _ _ fnegA (fbase _)
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (δ' (Fin.last r))
    · have : δ' = baseDegree (Fin.init δ') + (n : ℤ) • (Fin.snoc 0 1 : Fin (r + 1) → ℤ) := by
        rw [plusLink_baseDegree_apply]
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [hn]
        · simp [Fin.init]
      rw [this]
      exact fadd _ _ (fbase _) (fnsmul _ n fup)
    · have : δ' = baseDegree (Fin.init δ') + (n : ℤ) • (Fin.snoc 0 (-1) : Fin (r + 1) → ℤ) := by
        rw [plusLink_baseDegree_apply]
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [hn]
        · simp [Fin.init]
      rw [this]
      exact fadd _ _ (fbase _) (fnsmul _ n fdown)
  · rcases not_and_or.1 ((hiff Q hQ).not.1 hng) with hq | hn
    · exact hbadq Q hQ hq
    · exact hallneg Q hn

private theorem primePts_isHomogeneous_mapDomain {x : Laurent R (r + 1)} {v : Fin (r + 1) → ℤ}
    (hx : x.IsHomogeneousOfDegree v) :
    Laurent.IsHomogeneousOfDegree (AddMonoidAlgebra.mapDomain D.degreeMap x) (D.degreeMap v) := by
  intro w hw
  by_cases hL : w ∈ D.lattice
  · obtain ⟨u, rfl⟩ := AddMonoidHom.mem_range.1 hL
    rw [primePts_coeff_mapDomain]
    exact hx u fun h => hw (by rw [h])
  · exact D.primePts_coeff_mapDomain_of_notMem _ hL

private theorem primePts_isHomogeneous_of_mapDomain {x : Laurent R (r + 1)} {v : Fin (r + 1) → ℤ}
    (hx : Laurent.IsHomogeneousOfDegree (AddMonoidAlgebra.mapDomain D.degreeMap x) (D.degreeMap v)) :
    x.IsHomogeneousOfDegree v := by
  intro u hu
  rw [← D.primePts_coeff_mapDomain x u]
  exact hx _ fun h => hu (D.primePts_degreeMap_injective h)

private theorem primePts_nsmul_mem_lattice (v : Fin (r + 1) → ℤ) : (D.nu : ℤ) • v ∈ D.lattice := by
  refine AddMonoidHom.mem_range.2 ⟨Fin.snoc ((D.nu : ℤ) • Fin.init v)
    (v (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init v i), ?_⟩
  rw [primePts_degreeMap_snoc]
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
    have : ∑ i, (D.eps i : ℤ) * ((D.nu : ℤ) * Fin.init v i) =
        (D.nu : ℤ) * ∑ i, (D.eps i : ℤ) * Fin.init v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  · simp [Fin.init]

private theorem primePts_exists_pow_eq {M j : ℕ} (hM : 1 ≤ M) (z : D.plus) {v : Fin (r + 1) → ℤ}
    (hz : (z : Laurent R (r + 1)).IsHomogeneousOfDegree v) :
    ∃ w : (D.next M j hM).algebra, D.toPlus M j hM w = z ^ D.nu := by
  have hmem : ((z ^ D.nu : D.plus) : Laurent R (r + 1)) ∈ D.prime := by
    refine (D.mem_prime_iff _).2 ⟨(z ^ D.nu).2, fun u hu => ?_⟩
    rw [SubmonoidClass.coe_pow]
    refine primePts_isHomogeneous_pow hz D.nu u fun h => hu ?_
    rw [h]
    exact D.primePts_nsmul_mem_lattice v
  obtain ⟨x, hx, hxz⟩ := Subalgebra.mem_map.1 hmem
  exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩

private theorem primePts_isIntegralElem {M j : ℕ} (hM : 1 ≤ M) (y : D.plus) :
    (D.toPlus M j hM).toRingHom.IsIntegralElem y := by
  let _ : Algebra (D.next M j hM).algebra D.plus := (D.toPlus M j hM).toRingHom.toAlgebra
  have hS : IsGradedSubalgebra D.plus := (D.plusStage 1 0 le_rfl).algebra_isGraded
  show IsIntegral (D.next M j hM).algebra y
  rw [primePts_sum_component hS y]
  refine IsIntegral.sum _ fun l _ => ?_
  obtain ⟨w, hw⟩ := D.primePts_exists_pow_eq (M := M) (j := j) hM ⟨_, hS y y.2 l⟩
    (Laurent.monomial_isHomogeneousOfDegree l _)
  refine IsIntegral.of_pow D.one_le_nu ?_
  rw [← hw]
  exact isIntegral_algebraMap

private theorem primePts_degreeSet_eq {M j : ℕ} (hM : 1 ≤ M) (Q' : Ideal (D.next M j hM).algebra)
    (Q : Ideal D.plus) (hQ : Q.comap (D.toPlus M j hM) = Q') :
    degreeSet Q' = D.degreeMap ⁻¹' degreeSet Q := by
  ext v
  simp only [Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, hxQ⟩
    refine ⟨D.toPlus M j hM x, D.primePts_isHomogeneous_mapDomain hx, fun h => hxQ ?_⟩
    rw [← hQ]
    exact h
  · rintro ⟨y, hy, hyQ⟩
    have hmem : (y : Laurent R (r + 1)) ∈ D.prime := by
      refine (D.mem_prime_iff _).2 ⟨y.2, fun u hu => hy u fun h => hu ?_⟩
      rw [h]
      exact AddMonoidHom.mem_range.2 ⟨v, rfl⟩
    obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 hmem
    have hxy' : D.toPlus M j hM ⟨x, hx⟩ = y := Subtype.ext hxy
    refine ⟨⟨x, hx⟩, D.primePts_isHomogeneous_of_mapDomain ?_, fun h => hyQ ?_⟩
    · have : AddMonoidAlgebra.mapDomain D.degreeMap x = (y : Laurent R (r + 1)) := hxy
      rw [this]
      exact hy
    · rw [← hQ] at h
      rw [← hxy']
      exact h

theorem exists_plus_prime {M j : ℕ} (hM : 1 ≤ M) (Q' : Ideal (D.next M j hM).algebra)
    [Q'.IsPrime] (hQ' : IsHomogeneousIdealOf Q') :
    ∃ Q : Ideal D.plus, Q.IsPrime ∧ Q.comap (D.toPlus M j hM) = Q' ∧ IsHomogeneousIdealOf Q ∧
      degreeSet Q' = D.degreeMap ⁻¹' degreeSet Q ∧
      ∀ Q₂ : Ideal D.plus, Q₂.IsPrime → Q₂.comap (D.toPlus M j hM) = Q' → Q₂ = Q := by
  let _ : Algebra (D.next M j hM).algebra D.plus := (D.toPlus M j hM).toRingHom.toAlgebra
  have : Algebra.IsIntegral (D.next M j hM).algebra D.plus :=
    ⟨fun y => D.primePts_isIntegralElem hM y⟩
  have hS : IsGradedSubalgebra D.plus := (D.plusStage 1 0 le_rfl).algebra_isGraded
  have hcomap : ∀ I : Ideal D.plus,
      I.comap (algebraMap (D.next M j hM).algebra D.plus) = I.comap (D.toPlus M j hM) :=
    fun I => rfl
  obtain ⟨Q₂, -, hQ₂, hQ₂c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q' (⊥ : Ideal D.plus) (by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    have hx0 : x = 0 := (D.toPlus_injective M j hM).1 (hx.trans (map_zero _).symm)
    rw [hx0]
    exact Q'.zero_mem)
  change Ideal.comap (algebraMap (D.next M j hM).algebra D.plus) Q₂ = Q' at hQ₂c
  rw [hcomap] at hQ₂c
  have hcore_over : ∀ Q₃ : Ideal D.plus, Q₃.comap (D.toPlus M j hM) = Q' →
      (homogeneousCore Q₃).comap (D.toPlus M j hM) = Q' := by
    intro Q₃ h3
    apply le_antisymm
    · rw [← h3]
      exact Ideal.comap_mono (homogeneousCore_le Q₃)
    · intro x hx
      rw [Ideal.mem_comap, primePts_sum_component (D.next M j hM).algebra_isGraded x, map_sum]
      refine Ideal.sum_mem _ fun l _ => Ideal.subset_span ⟨?_, ?_⟩
      · have := hQ' x hx l ((D.next M j hM).algebra_isGraded x x.2 l)
        rw [← h3, Ideal.mem_comap] at this
        exact this
      · exact ⟨D.degreeMap l,
          D.primePts_isHomogeneous_mapDomain (Laurent.monomial_isHomogeneousOfDegree l _)⟩
  have hnu : 0 < D.nu := D.one_le_nu
  have hhom : ∀ Q₃ : Ideal D.plus, Q₃.IsPrime → Q₃.comap (D.toPlus M j hM) = Q' →
      ∀ z : D.plus, (z : Laurent R (r + 1)).IsHomogeneous → (z ∈ Q₃ ↔ z ∈ Q₂) := by
    intro Q₃ hQ₃ h3 z ⟨v, hz⟩
    obtain ⟨w, hw⟩ := D.primePts_exists_pow_eq hM z hz
    have e3 : z ^ D.nu ∈ Q₃ ↔ w ∈ Q' := by
      rw [← hw, ← h3]
      exact Ideal.mem_comap.symm
    have e2 : z ^ D.nu ∈ Q₂ ↔ w ∈ Q' := by
      rw [← hw, ← hQ₂c]
      exact Ideal.mem_comap.symm
    rw [← hQ₃.pow_mem_iff_mem D.nu hnu, ← hQ₂.pow_mem_iff_mem D.nu hnu, e3, e2]
  have hcore_eq : ∀ Q₃ : Ideal D.plus, Q₃.IsPrime → Q₃.comap (D.toPlus M j hM) = Q' →
      homogeneousCore Q₃ = homogeneousCore Q₂ := by
    intro Q₃ hQ₃ h3
    unfold homogeneousCore
    congr 1
    ext z
    exact ⟨fun h => ⟨(hhom Q₃ hQ₃ h3 z h.2).1 h.1, h.2⟩,
      fun h => ⟨(hhom Q₃ hQ₃ h3 z h.2).2 h.1, h.2⟩⟩
  have hcore_self : ∀ Q₃ : Ideal D.plus, Q₃.IsPrime → Q₃.comap (D.toPlus M j hM) = Q' →
      homogeneousCore Q₃ = Q₃ := by
    intro Q₃ hQ₃ h3
    have := hQ₃
    obtain ⟨hc, -, -⟩ := homogeneousCore_isPrime hS Q₃
    have := hc
    refine le_antisymm (homogeneousCore_le Q₃) fun x hx => ?_
    by_contra hxc
    have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := (D.next M j hM).algebra)
      (homogeneousCore_le Q₃) ⟨hx, hxc⟩ (Algebra.IsIntegral.isIntegral x)
    change Ideal.comap (algebraMap (D.next M j hM).algebra D.plus) (homogeneousCore Q₃) <
      Ideal.comap (algebraMap (D.next M j hM).algebra D.plus) Q₃ at hlt
    rw [hcomap, hcomap, hcore_over Q₃ h3, h3] at hlt
    exact lt_irrefl _ hlt
  have := hQ₂
  obtain ⟨hQp, hQh, -⟩ := homogeneousCore_isPrime hS Q₂
  refine ⟨homogeneousCore Q₂, hQp, hcore_over Q₂ hQ₂c, hQh,
    D.primePts_degreeSet_eq hM Q' _ (hcore_over Q₂ hQ₂c), fun Q₃ hQ₃ h3 => ?_⟩
  rw [← hcore_self Q₃ hQ₃ h3, hcore_eq Q₃ hQ₃ h3]

private theorem primePts_degreeMap_lam {M j : ℕ} (hM : 1 ≤ M) :
    D.degreeMap (D.next M j hM).lam = (D.nu : ℤ) • (D.plusStage M j hM).lam := by
  show D.degreeMap (Fin.snoc _ _) = (D.nu : ℤ) • Fin.snoc _ _
  rw [primePts_degreeMap_snoc]
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
    have : ∑ x : Fin r, (D.eps x : ℤ) * (((D.nu * M : ℕ) : ℤ) * st.lam x) =
        (D.nu : ℤ) * ((M : ℤ) * ∑ x : Fin r, (D.eps x : ℤ) * st.lam x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    rw [this]
    ring
  · simp [Fin.snoc_castSucc, mul_smul]

private theorem primePts_toPlus_component {M j : ℕ} (hM : 1 ≤ M) (x : (D.next M j hM).algebra)
    (l : Fin (r + 1) → ℤ) (h : Laurent.component (x : Laurent R (r + 1)) l ∈ (D.next M j hM).algebra) :
    ((D.toPlus M j hM ⟨_, h⟩ : D.plus) : Laurent R (r + 1)) =
      Laurent.component ((D.toPlus M j hM x : D.plus) : Laurent R (r + 1)) (D.degreeMap l) := by
  show AddMonoidAlgebra.mapDomain D.degreeMap (Laurent.component (x : Laurent R (r + 1)) l) =
    Laurent.component (AddMonoidAlgebra.mapDomain D.degreeMap (x : Laurent R (r + 1))) (D.degreeMap l)
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.mapDomain_single,
    primePts_coeff_mapDomain]

theorem isPoint_next_iff {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM)
    (Q' : Ideal (D.next M j hM).algebra) [Q'.IsPrime]
    (Q : Ideal D.plus) [Q.IsPrime] (hQ : Q.comap (D.toPlus M j hM) = Q') :
    (D.next M j hM).IsPoint Q' ↔ (D.plusStage M j hM).IsPoint Q := by
  have hdeg := D.primePts_degreeSet_eq hM Q' Q hQ
  have hgood : IsGoodPrime (D.next M j hM).lam Q' ↔ IsGoodPrime (D.plusStage M j hM).lam Q := by
    unfold IsGoodPrime
    rw [hdeg, Set.mem_preimage, primePts_degreeMap_lam]
    constructor
    · intro h
      by_contra hbad
      obtain ⟨φ, hφ, hφl⟩ := (hl.1 Q ‹_›).2 hbad
      have h1 := hφ _ h
      rw [map_zsmul, smul_eq_mul] at h1
      have hnu : (0 : ℤ) < D.nu := by have := D.one_le_nu; omega
      nlinarith
    · intro h
      exact primePts_nsmul_mem Q h D.nu
  have hhom : IsHomogeneousIdealOf Q' ↔ IsHomogeneousIdealOf Q := by
    constructor
    · intro hQ'h
      obtain ⟨Q₀, -, -, hQ₀h, -, huniq⟩ := D.exists_plus_prime hM Q' hQ'h
      rw [huniq Q ‹_› hQ]
      exact hQ₀h
    · intro hQh x hx l h
      have hx' : D.toPlus M j hM x ∈ Q := by
        rw [← hQ] at hx
        exact hx
      rw [← hQ]
      show D.toPlus M j hM _ ∈ Q
      have := hQh _ hx' (D.degreeMap l)
        ((D.plusStage 1 0 le_rfl).algebra_isGraded _ (D.toPlus M j hM x).2 _)
      convert this using 1
      exact Subtype.ext (D.primePts_toPlus_component hM x l h)
  exact ⟨fun h => ⟨‹_›, hhom.1 h.2.1, hgood.1 h.2.2⟩, fun h => ⟨‹_›, hhom.2 h.2.1, hgood.2 h.2.2⟩⟩

open Polynomial in

private def plusPointsPoly : Polynomial st.algebra →+* D.plus :=
  Polynomial.eval₂RingHom (D.includeBase : st.algebra →+* D.plus) D.plusT

private theorem plusPoints_snoc_add (l : Fin r → ℤ) (a b : ℤ) :
    (Fin.snoc l a : Fin (r + 1) → ℤ) + Fin.snoc 0 b = Fin.snoc l (a + b) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

private theorem plusPoints_single_last : (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) = Fin.snoc 0 1 := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [(Fin.castSucc_lt_last i).ne]

private theorem plusPoints_coe_includeBase (x : st.algebra) :
    ((D.includeBase x : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r) := rfl

private theorem plusPoints_coe_plusT :
    ((D.plusT : D.plus) : Laurent R (r + 1)) = Laurent.monomial (Fin.snoc 0 1) 1 := by
  show Laurent.monomial _ 1 = _
  rw [plusPoints_single_last]

private theorem plusPoints_coe_poly_monomial (x : st.algebra) (n : ℕ) :
    ((D.plusPointsPoly (Polynomial.C x * Polynomial.X ^ n) : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain (fun l => (Fin.snoc l (n : ℤ) : Fin (r + 1) → ℤ))
        (x : Laurent R r) := by
  simp only [plusPointsPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Subalgebra.coe_mul,
    SubmonoidClass.coe_pow]
  rw [plusPoints_coe_plusT]
  change AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r) * _ = _
  generalize (x : Laurent R r) = y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [AddMonoidAlgebra.mapDomain_add, add_mul, ha, hb, AddMonoidAlgebra.mapDomain_add]
  | single l c =>
    simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
    congr 1
    change (Fin.snoc l 0 : Fin (r + 1) → ℤ) + n • Fin.snoc 0 1 = _
    rw [show (n • Fin.snoc 0 1 : Fin (r + 1) → ℤ) = Fin.snoc 0 (n : ℤ) by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp, plusPoints_snoc_add, zero_add]

private theorem plusPoints_sum_component {n : ℕ} (x : Laurent R n) :
    x = ∑ l ∈ x.coeff.support, Laurent.component x l := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext m
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : m ∈ x.coeff.support
  · rw [Finset.sum_eq_single m]
    · simp [Laurent.component, Laurent.monomial]
    · intro b _ hb
      simp [Laurent.component, Laurent.monomial, hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · simpa using hm
    · intro b hb
      have : b ≠ m := fun h => hm (h ▸ hb)
      simp [Laurent.component, Laurent.monomial, this]

private theorem plusPoints_coeff_poly (f : Polynomial st.algebra) (l : Fin r → ℤ) (i : ℕ) :
    ((D.plusPointsPoly f : D.plus) : Laurent R (r + 1)).coeff (Fin.snoc l (i : ℤ)) =
      ((f.coeff i : st.algebra) : Laurent R r).coeff l := by
  classical
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [plusPoints_coe_poly_monomial]
  have hinj : ∀ n : ℕ, Function.Injective (fun l : Fin r → ℤ => (Fin.snoc l (n : ℤ) : Fin (r + 1) → ℤ)) :=
    fun n a b h => by simpa using congrArg Fin.init h
  rw [Finset.sum_eq_single i]
  · rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective (hinj i)]
  · intro n _ hn
    rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨l', hl'⟩
    have := congrArg (fun v : Fin (r + 1) → ℤ => v (Fin.last r)) hl'
    simp only [Fin.snoc_last, Nat.cast_inj] at this
    exact hn this
  · intro hi
    rw [Polynomial.notMem_support_iff.1 hi]
    simp

private theorem plusPoints_poly_injective : Function.Injective D.plusPointsPoly := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Polynomial.ext
  intro i
  apply Subtype.ext
  apply AddMonoidAlgebra.coeff_injective
  ext l
  have := D.plusPoints_coeff_poly f l i
  rw [hf] at this
  simpa using this.symm

private theorem plusPoints_poly_X : D.plusPointsPoly Polynomial.X = D.plusT := by
  simp [plusPointsPoly]

private theorem plusPoints_poly_C_mul_X_pow (x : st.algebra) (n : ℕ) :
    D.plusPointsPoly (Polynomial.C x * Polynomial.X ^ n) = D.includeBase x * D.plusT ^ n := by
  simp [plusPointsPoly]

private theorem plusPoints_exists_mul_pow (y : D.plus) :
    ∃ (k : ℕ) (f : Polynomial st.algebra), y * D.plusT ^ k = D.plusPointsPoly f := by
  classical
  let Pr : Laurent R (r + 1) → Prop := fun z => ∃ (k : ℕ) (f : Polynomial st.algebra),
    z * ((D.plusT : D.plus) : Laurent R (r + 1)) ^ k = (D.plusPointsPoly f : Laurent R (r + 1))
  suffices h : Pr (y : Laurent R (r + 1)) by
    obtain ⟨k, f, hf⟩ := h
    exact ⟨k, f, Subtype.ext (by simpa using hf)⟩
  rw [plusPoints_sum_component (y : Laurent R (r + 1))]
  refine Finset.sum_induction _ Pr ?_ ⟨0, 0, by simp⟩ ?_
  · rintro a b ⟨k₁, f₁, h₁⟩ ⟨k₂, f₂, h₂⟩
    refine ⟨k₁ + k₂, f₁ * Polynomial.X ^ k₂ + f₂ * Polynomial.X ^ k₁, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, plusPoints_poly_X,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, ← h₁, ← h₂]
    simp only [SubmonoidClass.coe_pow]
    change (a + b) * _ = a * _ ^ k₁ * _ ^ k₂ + b * _ ^ k₂ * _ ^ k₁
    ring
  · intro v _
    have hc : (y : Laurent R (r + 1)).coeff v ∈ st.J (Fin.init v) :=
      (Ideal.mem_inf.1 (y.2 v)).1
    set k : ℕ := (-(v (Fin.last r))).toNat with hk
    set n : ℕ := (v (Fin.last r) + k).toNat with hn
    have hn' : ((n : ℕ) : ℤ) = v (Fin.last r) + k := by
      rw [hn, Int.toNat_of_nonneg]; rw [hk]; omega
    refine ⟨k, Polynomial.C ⟨Laurent.monomial (Fin.init v) _, st.monomial_mem_algebra hc⟩ *
      Polynomial.X ^ n, ?_⟩
    rw [plusPoints_coe_poly_monomial, plusPoints_coe_plusT]
    simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, mul_one, AddMonoidAlgebra.mapDomain_single]
    congr 1
    conv_lhs => rw [← Fin.snoc_init_self v]
    rw [show (k • Fin.snoc 0 1 : Fin (r + 1) → ℤ) = Fin.snoc 0 (k : ℤ) by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp, plusPoints_snoc_add, hn']

private theorem plusPoints_mem_of_component_mem (q : Ideal st.algebra) (x : st.algebra)
    (h : ∀ l, (⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩ :
      st.algebra) ∈ q) : x ∈ q := by
  classical
  have hx : x = ∑ l ∈ (x : Laurent R r).coeff.support,
      (⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩ : st.algebra) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact plusPoints_sum_component _
  rw [hx]
  exact Ideal.sum_mem _ fun l _ => h l

private theorem plusPoints_coeff_mem_of_mem (Q : Ideal D.plus) [Q.IsPrime] (hQh : IsHomogeneousIdealOf Q)
    (hT : D.plusT ∉ Q) (f : Polynomial st.algebra) (hf : D.plusPointsPoly f ∈ Q) (i : ℕ) :
    f.coeff i ∈ Q.comap D.includeBase := by
  classical
  refine plusPoints_mem_of_component_mem _ _ fun l => ?_
  have hcomp := hQh _ hf (Fin.snoc l (i : ℤ))
    ((D.plusStage 1 0 le_rfl).algebra_isGraded _ (D.plusPointsPoly f).2 _)
  have heq : (⟨Laurent.component ((D.plusPointsPoly f : D.plus) : Laurent R (r + 1))
      (Fin.snoc l (i : ℤ)), (D.plusStage 1 0 le_rfl).algebra_isGraded _ (D.plusPointsPoly f).2 _⟩ :
        D.plus) = D.includeBase ⟨Laurent.component ((f.coeff i : st.algebra) : Laurent R r) l,
          st.algebra_isGraded _ (f.coeff i).2 l⟩ * D.plusT ^ i := by
    rw [← plusPoints_poly_C_mul_X_pow]
    apply Subtype.ext
    rw [plusPoints_coe_poly_monomial]
    simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
    rw [D.plusPoints_coeff_poly]
  rw [heq] at hcomp
  rcases Ideal.IsPrime.mem_or_mem ‹_› hcomp with h | h
  · exact h
  · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h) hT

private theorem plusPoints_mem_of_coeff_mem (Q : Ideal D.plus) (f : Polynomial st.algebra)
    (hf : ∀ i, f.coeff i ∈ Q.comap D.includeBase) : D.plusPointsPoly f ∈ Q := by
  rw [plusPointsPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hf i)

private theorem plusPoints_comap_poly (Q : Ideal D.plus) [Q.IsPrime] (hQh : IsHomogeneousIdealOf Q)
    (hT : D.plusT ∉ Q) :
    Q.comap D.plusPointsPoly = (Q.comap D.includeBase).map Polynomial.C := by
  ext f
  rw [Ideal.mem_comap, Ideal.mem_map_C_iff]
  exact ⟨fun hf i => D.plusPoints_coeff_mem_of_mem Q hQh hT f hf i,
    fun hf => D.plusPoints_mem_of_coeff_mem Q f hf⟩

private theorem plusPoints_comap_homogeneous (Q : Ideal D.plus) (hQh : IsHomogeneousIdealOf Q) :
    IsHomogeneousIdealOf (Q.comap D.includeBase) := by
  classical
  intro x hx l hl
  have h := hQh _ hx (Fin.snoc l 0)
    ((D.plusStage 1 0 le_rfl).algebra_isGraded _ (D.includeBase x).2 _)
  rw [Ideal.mem_comap]
  convert h using 1
  apply Subtype.ext
  have hinj : Function.Injective (baseDegree : (Fin r → ℤ) → (Fin (r + 1) → ℤ)) :=
    fun a b h => by simpa [baseDegree] using congrArg Fin.init h
  rw [plusPoints_coe_includeBase]
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
  rw [plusPoints_coe_includeBase, AddMonoidAlgebra.coeff_mapDomain]
  have : (Fin.snoc l 0 : Fin (r + 1) → ℤ) = baseDegree l := rfl
  rw [this, Finsupp.mapDomain_apply_of_injective hinj]

private theorem plusPoints_isPoint_comap {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM)
    (Q : Ideal D.plus) (hQ : (D.plusStage M j hM).IsPoint Q) :
    st.IsPoint (Q.comap D.includeBase) := by
  have hQp : Q.IsPrime := hQ.1
  exact ⟨Ideal.comap_isPrime D.includeBase Q, D.plusPoints_comap_homogeneous Q hQ.2.1, ((hl.2 Q hQ.1).1 hQ.2.2).1⟩

private theorem plusPoints_exists_FF_of_homogeneous (y : D.plus) (v : Fin (r + 1) → ℤ)
    (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree v) (hv : v (Fin.last r) ≤ 0) :
    ∃ x ∈ D.FF (-v (Fin.last r)), D.includeBase x = y * D.plusT ^ (-v (Fin.last r)).toNat := by
  classical
  obtain ⟨x, hxF, hx⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 (Ideal.mem_inf.1 (y.2 v)).2)
  refine ⟨x, hxF, Subtype.ext ?_⟩
  rw [plusPoints_coe_includeBase, Subalgebra.coe_mul, SubmonoidClass.coe_pow, plusPoints_coe_plusT,
    eq_monomial_of_isHomogeneousOfDegree hy]
  change AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r) = _
  have hx' : (x : Laurent R r) = AddMonoidAlgebra.single (Fin.init v) ((y : Laurent R (r + 1)).coeff v) := hx
  rw [hx']
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [baseDegree]
    omega
  · simp [baseDegree, Fin.init]

open Polynomial in
private theorem plusPoints_isLocalization_poly (p : Ideal st.algebra) [p.IsPrime]
    [((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map C).IsPrime] :
    letI := Polynomial.algebra st.algebra (Localization.AtPrime p)
    IsLocalization (p.map C).primeCompl
      (Localization.AtPrime ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map C)) := by
  let iS : Algebra (Polynomial st.algebra) (Polynomial (Localization.AtPrime p)) :=
    Polynomial.algebra _ _
  have : IsLocalization (p.primeCompl.map Polynomial.C) (Polynomial (Localization.AtPrime p)) :=
    Polynomial.isLocalization _ _
  have : IsScalarTower (Polynomial st.algebra) (Polynomial (Localization.AtPrime p))
      (Localization.AtPrime ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map C)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hP0 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (p.primeCompl.map Polynomial.C)
    (Localization.AtPrime ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map C))
    ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map C)
  have hcomap : ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map C).comap
      (algebraMap (Polynomial st.algebra) (Polynomial (Localization.AtPrime p))) = p.map C := by
    ext f
    rw [Ideal.mem_comap, Ideal.mem_map_C_iff, Ideal.mem_map_C_iff]
    have : algebraMap (Polynomial st.algebra) (Polynomial (Localization.AtPrime p)) f =
        f.map (algebraMap st.algebra (Localization.AtPrime p)) := rfl
    simp only [this, Polynomial.coeff_map]
    exact forall_congr' fun n => IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _
  have hsub : (((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map C).comap
      (algebraMap (Polynomial st.algebra) (Polynomial (Localization.AtPrime p)))).primeCompl =
      (p.map C).primeCompl := by
    ext f
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  rw [← hsub]
  exact hP0

private abbrev plusPointsAlgebra (Q : Ideal D.plus) [Q.IsPrime] :
    Algebra (Polynomial st.algebra) (Localization.AtPrime Q) :=
  ((algebraMap D.plus (Localization.AtPrime Q)).comp D.plusPointsPoly).toAlgebra

open Polynomial in
private theorem plusPoints_isLocalization_plus (Q : Ideal D.plus) [Q.IsPrime] (hQh : IsHomogeneousIdealOf Q)
    (hT : D.plusT ∉ Q) :
    letI := D.plusPointsAlgebra Q
    IsLocalization ((Q.comap D.includeBase).map C).primeCompl (Localization.AtPrime Q) := by
  let iQ := D.plusPointsAlgebra Q
  have hιalg : ∀ f, algebraMap (Polynomial st.algebra) (Localization.AtPrime Q) f =
      algebraMap D.plus (Localization.AtPrime Q) (D.plusPointsPoly f) := fun f => rfl
  have hmemQ : ∀ f, f ∈ (Q.comap D.includeBase).map C ↔ D.plusPointsPoly f ∈ Q := by
    intro f
    rw [← D.plusPoints_comap_poly Q hQh hT, Ideal.mem_comap]
  have hTk : ∀ k : ℕ, D.plusT ^ k ∉ Q := fun k h => hT (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    rw [hιalg]
    exact IsLocalization.map_units (Localization.AtPrime Q)
      (⟨D.plusPointsPoly f, (hmemQ f).not.1 hf⟩ : Q.primeCompl)
  · intro z
    obtain ⟨⟨y, u⟩, hz⟩ := IsLocalization.surj Q.primeCompl z
    obtain ⟨k₁, f₁, h₁⟩ := D.plusPoints_exists_mul_pow y
    obtain ⟨k₂, f₂, h₂⟩ := D.plusPoints_exists_mul_pow (u : D.plus)
    have hu : D.plusPointsPoly (f₂ * X ^ k₁) ∉ Q := by
      rw [map_mul, map_pow, plusPoints_poly_X, ← h₂]
      intro h
      rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
        · exact u.2 h
        · exact hTk _ h
      · exact hTk _ h
    refine ⟨⟨f₁ * X ^ k₂, ⟨f₂ * X ^ k₁, (hmemQ _).not.2 hu⟩⟩, ?_⟩
    dsimp only at hz
    show z * algebraMap D.plus _ (D.plusPointsPoly (f₂ * X ^ k₁)) =
      algebraMap D.plus _ (D.plusPointsPoly (f₁ * X ^ k₂))
    rw [map_mul D.plusPointsPoly, map_mul D.plusPointsPoly, map_pow, map_pow, plusPoints_poly_X,
      ← h₁, ← h₂]
    simp only [map_mul, map_pow]
    rw [← hz]
    ring
  · intro f g hfg
    rw [hιalg, hιalg] at hfg
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hfg
    obtain ⟨k, h, hh⟩ := D.plusPoints_exists_mul_pow (c : D.plus)
    have hhQ : D.plusPointsPoly h ∉ Q := by
      rw [← hh]
      intro h'
      rcases Ideal.IsPrime.mem_or_mem ‹_› h' with h' | h'
      · exact c.2 h'
      · exact hTk _ h'
    refine ⟨⟨h, (hmemQ h).not.2 hhQ⟩, D.plusPoints_poly_injective ?_⟩
    simp only [map_mul]
    rw [← hh, mul_right_comm, hc, mul_right_comm]

private theorem plusPoints_algebraMap_poly_loc (p : Ideal st.algebra) [p.IsPrime]
    (P : Ideal (Polynomial (Localization.AtPrime p))) [P.IsPrime] (c : R) :
    algebraMap R (Localization.AtPrime P) c =
      algebraMap (Polynomial (Localization.AtPrime p)) (Localization.AtPrime P)
        (Polynomial.C (algebraMap st.algebra (Localization.AtPrime p) (algebraMap R st.algebra c))) := by
  rw [IsScalarTower.algebraMap_apply R (Polynomial (Localization.AtPrime p)) (Localization.AtPrime P),
    Polynomial.algebraMap_apply, IsScalarTower.algebraMap_apply R st.algebra (Localization.AtPrime p)]

theorem plus_point_of_T_notMem {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM)
    (Q : Ideal D.plus) [Q.IsPrime] (hQ : (D.plusStage M j hM).IsPoint Q) (hT : D.plusT ∉ Q) :
    st.IsPoint (Q.comap D.includeBase) ∧ ¬ D.FF 1 ≤ Q.comap D.includeBase ∧
      ∀ (P : Ideal (Polynomial (Localization.AtPrime (Q.comap D.includeBase)))) [P.IsPrime],
        P = (IsLocalRing.maximalIdeal _).map Polynomial.C →
        ∃ e : Localization.AtPrime Q ≃ₐ[R] Localization.AtPrime P,
          (∀ x : st.algebra, e (algebraMap D.plus _ (D.includeBase x)) =
            algebraMap _ (Localization.AtPrime P)
              (Polynomial.C (algebraMap st.algebra (Localization.AtPrime (Q.comap D.includeBase)) x))) ∧
          e (algebraMap D.plus _ D.plusT) =
            algebraMap (Polynomial (Localization.AtPrime (Q.comap D.includeBase)))
              (Localization.AtPrime P) Polynomial.X := by
  classical
  refine ⟨D.plusPoints_isPoint_comap hM hl Q hQ, ?_, ?_⟩
  · intro hle
    obtain ⟨y, v, hy, hv, hyQ⟩ := ((hl.2 Q hQ.1).1 hQ.2.2).2
    obtain ⟨x, hxF, hx⟩ := D.plusPoints_exists_FF_of_homogeneous y v hy hv.le
    have hx1 : x ∈ D.FF 1 := D.FF_antitone (by omega) hxF
    have := hle hx1
    rw [Ideal.mem_comap, hx] at this
    rcases Ideal.IsPrime.mem_or_mem ‹_› this with h | h
    · exact hyQ h
    · exact hT (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)

  · intro P _ hP
    subst hP
    let iS := Polynomial.algebra st.algebra (Localization.AtPrime (Q.comap D.includeBase))
    let iQ := D.plusPointsAlgebra Q
    have hP1 := plusPoints_isLocalization_poly (Q.comap D.includeBase)
    have hQ1 := D.plusPoints_isLocalization_plus Q hQ.2.1 hT
    have e₀ := @IsLocalization.algEquiv _ _ _ _ _ _ hQ1 _ _ _ hP1
    have he₀ : ∀ f, e₀ (algebraMap D.plus (Localization.AtPrime Q) (D.plusPointsPoly f)) =
        algebraMap (Polynomial (Localization.AtPrime (Q.comap D.includeBase))) _
          (f.map (algebraMap st.algebra (Localization.AtPrime (Q.comap D.includeBase)))) := by
      intro f
      exact (e₀.commutes f).trans (IsScalarTower.algebraMap_apply _ _ _ f)
    have hbase : ∀ x : st.algebra, D.includeBase x = D.plusPointsPoly (Polynomial.C x) := by
      intro x; simp [plusPointsPoly]
    have hxe : ∀ x : st.algebra, e₀ (algebraMap D.plus (Localization.AtPrime Q) (D.includeBase x)) =
        algebraMap (Polynomial (Localization.AtPrime (Q.comap D.includeBase))) _
          (Polynomial.C (algebraMap st.algebra (Localization.AtPrime (Q.comap D.includeBase)) x)) := by
      intro x
      calc e₀ (algebraMap D.plus (Localization.AtPrime Q) (D.includeBase x))
          = e₀ (algebraMap D.plus (Localization.AtPrime Q) (D.plusPointsPoly (Polynomial.C x))) :=
            congrArg (fun y => e₀ (algebraMap D.plus (Localization.AtPrime Q) y)) (hbase x)
        _ = _ := (he₀ (Polynomial.C x)).trans (congrArg _ (Polynomial.map_C _))
    have hTe : e₀ (algebraMap D.plus (Localization.AtPrime Q) D.plusT) =
        algebraMap (Polynomial (Localization.AtPrime (Q.comap D.includeBase))) _ Polynomial.X := by
      calc e₀ (algebraMap D.plus (Localization.AtPrime Q) D.plusT)
          = e₀ (algebraMap D.plus (Localization.AtPrime Q) (D.plusPointsPoly Polynomial.X)) :=
            congrArg (fun y => e₀ (algebraMap D.plus (Localization.AtPrime Q) y)) D.plusPoints_poly_X.symm
        _ = _ := (he₀ Polynomial.X).trans (congrArg _ (Polynomial.map_X _))
    have h1 : ∀ c : R, algebraMap R (Localization.AtPrime Q) c =
        algebraMap D.plus (Localization.AtPrime Q) (D.includeBase (algebraMap R st.algebra c)) := by
      intro c
      exact (IsScalarTower.algebraMap_apply R D.plus (Localization.AtPrime Q) c).trans
        (congrArg _ (D.includeBase.commutes c).symm)
    have h2 : ∀ c : R, algebraMap R (Localization.AtPrime
          ((IsLocalRing.maximalIdeal (Localization.AtPrime (Q.comap D.includeBase))).map Polynomial.C)) c =
        algebraMap (Polynomial (Localization.AtPrime (Q.comap D.includeBase))) _
          (Polynomial.C (algebraMap st.algebra (Localization.AtPrime (Q.comap D.includeBase))
            (algebraMap R st.algebra c))) := by
      intro c
      exact plusPoints_algebraMap_poly_loc _ _ c
    have hcomm : ∀ c : R, e₀.toRingEquiv (algebraMap R (Localization.AtPrime Q) c) =
        algebraMap R (Localization.AtPrime
          ((IsLocalRing.maximalIdeal (Localization.AtPrime (Q.comap D.includeBase))).map Polynomial.C)) c := by
      intro c
      exact (congrArg e₀ (h1 c)).trans ((hxe _).trans (h2 c).symm)
    exact ⟨AlgEquiv.ofRingEquiv hcomm, hxe, hTe⟩

theorem plus_point_of_T_mem {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM)
    (Q : Ideal D.plus) [Q.IsPrime] (hQ : (D.plusStage M j hM).IsPoint Q) (hT : D.plusT ∈ Q) :
    st.IsPoint (Q.comap D.includeBase) ∧ D.FF 1 ≤ Q.comap D.includeBase ∧
      ∃ (y : D.plus) (v : Fin (r + 1) → ℤ), (y : Laurent R (r + 1)).IsHomogeneousOfDegree v ∧
        v (Fin.last r) < 0 ∧ y ∉ Q := by
  classical
  refine ⟨D.plusPoints_isPoint_comap hM hl Q hQ, ?_, ((hl.2 Q hQ.1).1 hQ.2.2).2⟩
  intro x hx
  refine plusPoints_mem_of_component_mem _ _ fun l => ?_
  have hc := D.FF_homogeneous 1 x hx l (st.algebra_isGraded x x.2 l)
  have hmem : ((x : Laurent R r).coeff l) ∈ D.plusIdeal (Fin.snoc l (-1)) := by
    refine Ideal.mem_inf.2 ⟨by simpa using x.2 l, Submodule.mem_comap.2 ?_⟩
    refine Submodule.mem_map.2 ⟨⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩,
      by simpa using hc, ?_⟩
    simp [Laurent.component, Laurent.monomial]
  have hy := (D.plusStage 1 0 le_rfl).monomial_mem_algebra hmem
  have heq : D.includeBase ⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩ =
      ⟨_, hy⟩ * D.plusT := by
    apply Subtype.ext
    rw [plusPoints_coe_includeBase, Subalgebra.coe_mul, plusPoints_coe_plusT]
    simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    rw [plusPoints_snoc_add]
    norm_num
    rfl
  rw [Ideal.mem_comap, heq]
  exact Ideal.mul_mem_left _ _ hT

private theorem nextAxioms_coe_toPlus {M j : ℕ} (hM : 1 ≤ M) (x : (D.next M j hM).algebra) :
    ((D.toPlus M j hM x : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain D.degreeMap (x : Laurent R (r + 1)) := rfl

private theorem nextAxioms_degreeMap_snoc (L : Fin r → ℤ) (c : ℤ) :
    D.degreeMap (Fin.snoc L c) = Fin.snoc L ((D.nu : ℤ) * c - ∑ i, (D.eps i : ℤ) * L i) := by
  simp [degreeMap]

private def nextAxiomsDeg (l : Fin r → ℤ) : Fin (r + 1) → ℤ :=
  Fin.snoc ((D.nu : ℤ) • l) (∑ i, (D.eps i : ℤ) * l i)

private theorem nextAxioms_degreeMap_deg (l : Fin r → ℤ) :
    D.degreeMap (D.nextAxiomsDeg l) = Fin.snoc ((D.nu : ℤ) • l) 0 := by
  rw [nextAxiomsDeg, nextAxioms_degreeMap_snoc]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

private theorem nextAxioms_pow_mem_J {l : Fin r → ℤ} {a : R} (ha : a ∈ st.J l) (n : ℕ) :
    a ^ n ∈ st.J ((n : ℤ) • l) := by
  induction n with
  | zero => simp [st.J_eq_top 0 le_rfl]
  | succ n ih =>
    rw [pow_succ, show ((n + 1 : ℕ) : ℤ) • l = (n : ℤ) • l + l by push_cast; rw [add_smul, one_smul]]
    exact st.J_mul _ _ (Ideal.mul_mem_mul ih ha)

private theorem nextAxioms_monomial_mem {M j : ℕ} (hM : 1 ≤ M) (l : Fin r → ℤ) {b : R}
    (hb : b ∈ st.J ((D.nu : ℤ) • l)) :
    Laurent.monomial (D.nextAxiomsDeg l) b ∈ (D.next M j hM).algebra := by
  apply (D.next M j hM).monomial_mem_algebra
  show b ∈ D.plusIdeal (D.degreeMap (D.nextAxiomsDeg l))
  rw [nextAxioms_degreeMap_deg]
  refine Ideal.mem_inf.2 ⟨by simpa using hb, Submodule.mem_comap.2 ?_⟩
  refine Submodule.mem_map.2 ⟨⟨Laurent.monomial _ b, st.monomial_mem_algebra hb⟩, ?_, ?_⟩
  · simp [D.FF_of_nonpos 0 le_rfl]
  · simp [Laurent.monomial]

private theorem nextAxioms_toPlus_monomial {M j : ℕ} (hM : 1 ≤ M) (l : Fin r → ℤ) {b : R}
    (hb : b ∈ st.J ((D.nu : ℤ) • l)) :
    D.toPlus M j hM ⟨_, D.nextAxioms_monomial_mem hM l hb⟩ =
      D.includeBase ⟨Laurent.monomial _ b, st.monomial_mem_algebra hb⟩ := by
  apply Subtype.ext
  rw [nextAxioms_coe_toPlus]
  change AddMonoidAlgebra.mapDomain D.degreeMap (Laurent.monomial _ b) =
    AddMonoidAlgebra.mapDomain baseDegree (Laurent.monomial _ b)
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, nextAxioms_degreeMap_deg]
  rfl

private theorem nextAxioms_degreeMap_lam {M j : ℕ} (hM : 1 ≤ M) :
    D.degreeMap (D.next M j hM).lam = (D.nu : ℤ) • (D.plusStage M j hM).lam := by
  show D.degreeMap (Fin.snoc _ _) = _
  rw [nextAxioms_degreeMap_snoc]
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, plusStage]
    have : ∑ x : Fin r, (D.eps x : ℤ) * (((D.nu * M : ℕ) : ℤ) * st.lam x) =
        (D.nu : ℤ) * ((M : ℤ) * ∑ x : Fin r, (D.eps x : ℤ) * st.lam x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    rw [this]
    ring
  · simp [plusStage, Fin.snoc_castSucc, mul_smul]

private theorem nextAxioms_nsmul_mem {S : Subalgebra R (Laurent R (r + 1))} (Q : Ideal S) [Q.IsPrime]
    {v : Fin (r + 1) → ℤ} (hv : v ∈ degreeSet Q) (n : ℕ) : (n : ℤ) • v ∈ degreeSet Q := by
  induction n with
  | zero => simpa using (degreeSet_zero_mem_add_mem Q).1
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) • v = (n : ℤ) • v + v by push_cast; rw [add_smul, one_smul]]
    exact (degreeSet_zero_mem_add_mem Q).2 _ _ ih hv

private theorem nextAxioms_good_of_nsmul {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM) (Q : Ideal D.plus)
    [Q.IsPrime] (h : (D.nu : ℤ) • (D.plusStage M j hM).lam ∈ degreeSet Q) :
    IsGoodPrime (D.plusStage M j hM).lam Q := by
  by_contra hbad
  obtain ⟨φ, hφ, hφl⟩ := (hl.1 Q ‹_›).2 hbad
  have h1 := hφ _ h
  rw [map_zsmul, smul_eq_mul] at h1
  have hnu : (0 : ℤ) < D.nu := by have := D.one_le_nu; omega
  nlinarith

theorem next_S2 {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM) :
    (D.next M j hM).S2 := by
  intro Q' hQ'
  obtain ⟨hCp, hCh, hCdeg⟩ := homogeneousCore_isPrime (D.next M j hM).algebra_isGraded Q'
  obtain ⟨Qp, hQp, -, -, hdeg, -⟩ := D.exists_plus_prime hM (homogeneousCore Q') hCh
  have hmem : ∀ v, v ∈ degreeSet Q' ↔ D.degreeMap v ∈ degreeSet Qp := by
    intro v; rw [← hCdeg, hdeg]; rfl
  have hnu : (1 : ℤ) ≤ D.nu := by exact_mod_cast D.one_le_nu
  refine ⟨fun hgood δ => ?_, fun hbad => ?_⟩
  · have hg : IsGoodPrime (D.plusStage M j hM).lam Qp := by
      refine D.nextAxioms_good_of_nsmul hM hl Qp ?_
      rw [← nextAxioms_degreeMap_lam]
      exact (hmem _).1 hgood
    obtain ⟨c, M', hc, hcM⟩ := (hl.1 Qp hQp).1 hg (D.degreeMap δ)
    refine ⟨D.nu * c, M', Nat.one_le_iff_ne_zero.2 (by have := D.one_le_nu; positivity), ?_⟩
    rw [hmem, map_add, map_zsmul, map_zsmul, nextAxioms_degreeMap_lam]
    have := nextAxioms_nsmul_mem Qp hcM D.nu
    convert this using 1
    rw [smul_add, smul_comm (D.nu : ℤ) (M' : ℤ), smul_smul]
    push_cast
    ring_nf
  · have hb : ¬ IsGoodPrime (D.plusStage M j hM).lam Qp := by
      intro hg
      apply hbad
      show _ ∈ degreeSet Q'
      rw [hmem, nextAxioms_degreeMap_lam]
      exact nextAxioms_nsmul_mem Qp hg D.nu
    obtain ⟨φ, hφ, hφl⟩ := (hl.1 Qp hQp).2 hb
    refine ⟨φ.comp D.degreeMap, fun n hn => hφ _ ((hmem n).1 hn), ?_⟩
    rw [AddMonoidHom.comp_apply, nextAxioms_degreeMap_lam, map_zsmul, smul_eq_mul]
    nlinarith

theorem next_S3 (h3 : st.S3) {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM) :
    (D.next M j hM).S3 := by
  classical
  intro Q' hQ' hgood
  obtain ⟨hCp, hCh, hCdeg⟩ := homogeneousCore_isPrime (D.next M j hM).algebra_isGraded Q'
  obtain ⟨Qp, hQp, hcomap, -, hdeg, -⟩ := D.exists_plus_prime hM (homogeneousCore Q') hCh
  have hg : IsGoodPrime (D.plusStage M j hM).lam Qp := by
    refine D.nextAxioms_good_of_nsmul hM hl Qp ?_
    rw [← nextAxioms_degreeMap_lam]
    have : (D.next M j hM).lam ∈ degreeSet (homogeneousCore Q') := hCdeg ▸ hgood
    rw [hdeg] at this
    exact this
  have hq := ((hl.2 Qp hQp).1 hg).1
  obtain ⟨l, g, hgl, hgq, P, hP, hPann⟩ := h3 _ (Ideal.comap_isPrime D.includeBase Qp) hq
  have hb := nextAxioms_pow_mem_J (g.2 l) D.nu
  refine ⟨D.nextAxiomsDeg l, ⟨_, D.nextAxioms_monomial_mem hM l hb⟩,
    Laurent.monomial_isHomogeneousOfDegree _ _, ?_, P, hP, ?_⟩
  · intro hmemQ'
    have hcore : (⟨_, D.nextAxioms_monomial_mem hM l hb⟩ : (D.next M j hM).algebra) ∈
        homogeneousCore Q' :=
      Ideal.subset_span ⟨hmemQ', _, Laurent.monomial_isHomogeneousOfDegree _ _⟩
    rw [← hcomap, Ideal.mem_comap, D.nextAxioms_toPlus_monomial hM l hb] at hcore
    have hpow : (⟨Laurent.monomial _ _, st.monomial_mem_algebra hb⟩ : st.algebra) = g ^ D.nu := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      show Laurent.monomial _ _ = _
      conv_rhs => rw [eq_monomial_of_isHomogeneousOfDegree hgl]
      simp [Laurent.monomial, AddMonoidAlgebra.single_pow]
    rw [hpow, map_pow] at hcore
    exact hgq (Ideal.IsPrime.mem_of_pow_mem hQp _ hcore)
  · intro y hy
    have hnu := D.one_le_nu
    simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    obtain ⟨k, hk⟩ : ∃ k, D.nu = k + 1 := ⟨D.nu - 1, by omega⟩
    rw [hk, pow_succ, mul_assoc, hPann y hy, mul_zero]

theorem next_S4 (Z : Set (Ideal R)) (hZ : ∀ x ∈ Z, x.IsPrime) (h4 : st.S4 Z)
    (htriv : ∀ x ∈ Z, ∀ i, ∃ s : R, s ∉ x ∧ algebraMap R st.algebra s ∈ D.FF i)
    (M j : ℕ) (hM : 1 ≤ M) : (D.next M j hM).S4 Z := by
  classical
  intro x hx v hle
  have := hZ x hx
  obtain ⟨a, haJ, hax⟩ := SetLike.not_le_iff_exists.1 (h4 x hx (Fin.init (D.degreeMap v)))
  obtain ⟨s, hsx, hsF⟩ := htriv x hx (-(D.degreeMap v) (Fin.last r))
  have hmem : a * s ∈ D.nextIdeal v := by
    refine Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ haJ, ?_⟩
    refine Submodule.mem_comap.2 ?_
    refine Submodule.mem_map.2 ⟨⟨Laurent.monomial _ a, st.monomial_mem_algebra haJ⟩ *
      algebraMap R st.algebra s, Ideal.mul_mem_left _ _ hsF, ?_⟩
    simp [Laurent.monomial, AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.single_mul_single]
  exact ((Ideal.IsPrime.mem_or_mem ‹_› (hle hmem)).elim hax hsx)

private theorem nextAxioms_toPlus_tau_last {M j : ℕ} (hM : 1 ≤ M) :
    D.toPlus M j hM ((D.next M j hM).tauElem (Fin.last r)) = D.plusT ^ D.nu := by
  apply Subtype.ext
  rw [nextAxioms_coe_toPlus, SubmonoidClass.coe_pow, plusPoints_coe_plusT]
  show AddMonoidAlgebra.mapDomain D.degreeMap (Laurent.monomial _ 1) = _
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
    one_pow]
  congr 1
  ext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [degreeMap, Fin.init, (Fin.castSucc_lt_last _).ne]
  · simp [degreeMap, Fin.init, (Fin.castSucc_lt_last _).ne]

private theorem nextAxioms_includeBase_tau {M j : ℕ} (hM : 1 ≤ M) (i : Fin r) :
    D.includeBase (st.tauElem i) =
      D.toPlus M j hM ((D.next M j hM).tauElem i.castSucc) * D.plusT ^ D.eps i := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, nextAxioms_coe_toPlus, SubmonoidClass.coe_pow, plusPoints_coe_plusT,
    plusPoints_coe_includeBase]
  show AddMonoidAlgebra.mapDomain baseDegree (Laurent.monomial _ 1) =
    AddMonoidAlgebra.mapDomain D.degreeMap (Laurent.monomial _ 1) * _
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
    one_pow, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  ext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [degreeMap, baseDegree, Fin.init, Pi.single_apply, (Fin.castSucc_lt_last _).ne]
  · simp [degreeMap, baseDegree, Fin.init, Pi.single_apply]

private theorem nextAxioms_exists_point {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM)
    (q' : Ideal (D.next M j hM).algebra) (hq' : (D.next M j hM).IsPoint q') :
    ∃ Qp : Ideal D.plus, Qp.IsPrime ∧ Qp.comap (D.toPlus M j hM) = q' ∧
      (D.plusStage M j hM).IsPoint Qp ∧ st.IsPoint (Qp.comap D.includeBase) := by
  have := hq'.1
  obtain ⟨Qp, hQp, hcomap, hQph, hdeg, -⟩ := D.exists_plus_prime hM q' hq'.2.1
  have hg : IsGoodPrime (D.plusStage M j hM).lam Qp := by
    refine D.nextAxioms_good_of_nsmul hM hl Qp ?_
    rw [← nextAxioms_degreeMap_lam]
    have h := hq'.2.2
    unfold IsGoodPrime at h
    rw [hdeg] at h
    exact h
  have hpt : (D.plusStage M j hM).IsPoint Qp := ⟨hQp, hQph, hg⟩
  exact ⟨Qp, hQp, hcomap, hpt, D.plusPoints_isPoint_comap hM hl Qp hpt⟩

theorem next_S7 (II : Ideal R) (h7 : st.S7 II) {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM) :
    (D.next M j hM).S7 II := by
  classical
  intro q' hq' hτ
  obtain ⟨Qp, hQp, hcomap, -, hqpt⟩ := D.nextAxioms_exists_point hM hl q' hq'
  have hT : D.plusT ∉ Qp := by
    intro hT
    apply hτ (Fin.last r)
    rw [← hcomap, Ideal.mem_comap, nextAxioms_toPlus_tau_last]
    exact Ideal.pow_mem_of_mem _ hT _ (by have := D.one_le_nu; omega)
  have hτq : ∀ i, st.tauElem i ∉ Qp.comap D.includeBase := by
    intro i hi
    rw [Ideal.mem_comap, D.nextAxioms_includeBase_tau hM] at hi
    rcases Ideal.IsPrime.mem_or_mem hQp hi with h | h
    · apply hτ i.castSucc
      rw [← hcomap, Ideal.mem_comap]
      exact h
    · exact hT (Ideal.IsPrime.mem_of_pow_mem hQp _ h)
  intro hle
  apply h7 _ hqpt hτq
  intro x hx
  have h1 := hle hx
  rw [Ideal.mem_comap, ← hcomap, Ideal.mem_comap, AlgHom.commutes] at h1
  rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
  exact h1

theorem next_S8 (II : Ideal R) (h8 : st.S8 II) {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM) :
    (D.next M j hM).S8 II := by
  classical
  intro q' hq'
  obtain ⟨Qp, hQp, hcomap, -, hqpt⟩ := D.nextAxioms_exists_point hM hl q' hq'
  obtain ⟨g₀, hg₀, hall⟩ := h8 _ hqpt
  refine ⟨g₀, hg₀, fun a ha => ?_⟩
  obtain ⟨l, s, h, hs, hh, hsq, heq⟩ := hall a ha
  have hnu := D.one_le_nu
  have hsJ := nextAxioms_pow_mem_J (s.2 l) D.nu
  have hhJ : (s : Laurent R r).coeff l ^ (D.nu - 1) * (h : Laurent R r).coeff l ∈
      st.J ((D.nu : ℤ) • l) := by
    have h1 := st.J_mul _ _ (Ideal.mul_mem_mul (nextAxioms_pow_mem_J (s.2 l) (D.nu - 1)) (h.2 l))
    convert h1 using 2
    rw [Nat.cast_sub hnu, sub_smul, Nat.cast_one, one_smul, sub_add_cancel]
  refine ⟨D.nextAxiomsDeg l, ⟨_, D.nextAxioms_monomial_mem hM l hsJ⟩,
    ⟨_, D.nextAxioms_monomial_mem hM l hhJ⟩, Laurent.monomial_isHomogeneousOfDegree _ _,
    Laurent.monomial_isHomogeneousOfDegree _ _, ?_, ?_⟩
  · intro hmem
    rw [← hcomap, Ideal.mem_comap, D.nextAxioms_toPlus_monomial hM l hsJ] at hmem
    have hpow : (⟨Laurent.monomial _ _, st.monomial_mem_algebra hsJ⟩ : st.algebra) = s ^ D.nu := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      show Laurent.monomial _ _ = _
      conv_rhs => rw [eq_monomial_of_isHomogeneousOfDegree hs]
      simp [Laurent.monomial, AddMonoidAlgebra.single_pow]
    rw [hpow, map_pow] at hmem
    exact hsq (Ideal.IsPrime.mem_of_pow_mem hQp _ hmem)
  · have hc : (s : Laurent R r).coeff l * a = (h : Laurent R r).coeff l * g₀ := by
      have h1 := congrArg (fun x : st.algebra => (x : Laurent R r)) heq
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at h1
      rw [eq_monomial_of_isHomogeneousOfDegree hs, eq_monomial_of_isHomogeneousOfDegree hh] at h1
      have h2 := congrArg (fun x : Laurent R r => x.coeff l) h1
      simpa [Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.single_mul_single]
        using h2
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Laurent.monomial,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
      add_zero, Algebra.algebraMap_self, RingHom.id_apply]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, D.nu = k + 1 := ⟨D.nu - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ, mul_assoc, hc, mul_assoc]

end StageFiltration

end AffineStage

end LargeCharacteristic

end
