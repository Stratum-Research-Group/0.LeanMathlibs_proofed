import Foliation.AllRanks.Global.KummerCharts.KummerChartFinite
import Foliation.Curves.GaloisCharts.AdjoinRootAndUnityEtale

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section Core

theorem etale_adjoin_roots_of_isUnit {R L : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field L] [Algebra R L]
    (hinj : Function.Injective (algebraMap R L)) (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (S : Finset L) (hS : ∀ x ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ u : R, IsUnit u ∧ x ^ n = algebraMap R L u) :
    Algebra.Etale R (Algebra.adjoin R (S : Set L)) ∧ IsIntegrallyClosed (Algebra.adjoin R (S : Set L)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : Algebra.adjoin R ((∅ : Finset L) : Set L) = ⊥ := by simp
    let e : R ≃ₐ[R] Algebra.adjoin R ((∅ : Finset L) : Set L) :=
      (Algebra.botEquivOfInjective hinj).symm.trans (Subalgebra.equivOfEq _ _ heq.symm)
    exact ⟨Algebra.Etale.of_equiv e, IsIntegrallyClosed.of_equiv e.toRingEquiv⟩
  | insert x S hxS ih =>
    obtain ⟨het1, hic1⟩ := ih (fun y hy => hS y (Finset.mem_insert_of_mem hy))
    obtain ⟨n, hn, u, hu, hxu⟩ := hS x (Finset.mem_insert_self x S)
    let R1 := Algebra.adjoin R (S : Set L)
    let R2 : Subalgebra R1 L := Algebra.adjoin R1 {x}
    have hn1 : IsUnit (n : R1) := by simpa using (hunit n hn).map (algebraMap R R1)
    have hu1 : IsUnit (algebraMap R R1 u) := hu.map _
    have hst : Algebra.IsStandardEtale R1 R2 :=
      Curves.GaloisCharts.adjoinRootOfUnitStandardEtale R1 L Subtype.val_injective n hn1 (algebraMap R R1 u) hu1 x
        (by rw [hxu, ← IsScalarTower.algebraMap_apply])
    have het2 : Algebra.Etale R R2 := Algebra.Etale.comp R R1 R2
    have hinj2 : Function.Injective (algebraMap R1 R2) := fun a b hab =>
      Subtype.ext (congrArg (fun y : R2 => (y : L)) hab)
    have hic2 : IsIntegrallyClosed R2 := Curves.GaloisCharts.isIntegrallyClosed_of_etale_of_normal hinj2
    have heq : Algebra.adjoin R ((insert x S : Finset L) : Set L) = R2.restrictScalars R := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin]
    have het' : Algebra.Etale R (R2.restrictScalars R) := het2
    have hic' : IsIntegrallyClosed (R2.restrictScalars R) := hic2
    exact ⟨Algebra.Etale.of_equiv (Subalgebra.equivOfEq _ _ heq.symm),
      IsIntegrallyClosed.of_equiv (Subalgebra.equivOfEq _ _ heq.symm).toRingEquiv⟩

end Core

section Glob

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_mono_subalgebra {A R : Subalgebra k E} (hAR : A ≤ R) {x : E} (hx : IsIntegral A x) : IsIntegral R x := by
  let ι : A →+* R := (Subalgebra.inclusion hAR).toRingHom
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p.map ι, hpm.map ι, ?_⟩
  rw [eval₂_map]
  exact hp

theorem kummerRoots_finite (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) (hm : 0 < m) (he : ∀ a, 0 < e a) :
    (kummerRoots G m h e).Finite := by
  rw [kummerRoots_eq_rootSet_kummerPolynomial K G m h e hG hh hm he]
  exact rootSet_finite _ E

theorem kummerRoots_subset_kummerField (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) : kummerRoots G m h e ⊆ (kummerField K G m h e : Set E) :=
  fun _ hx => IntermediateField.subset_adjoin K _ hx

theorem kummerField_mono (K : IntermediateField k E) {r' t t2 : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) (h2 : Fin t2 → E) (e2 : Fin t2 → ℕ) (hs : kummerRoots G m h e ⊆ kummerRoots G m h2 e2) :
    ∀ x ∈ kummerField K G m h e, x ∈ kummerField K G m h2 e2 := by
  intro x hx
  exact IntermediateField.adjoin.mono K _ _ hs hx

theorem kummerRoots_append {r' t1 t2 : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t1 → E) (u : Fin t2 → E)
    (e : Fin t1 → ℕ) (e' : Fin t2 → ℕ) :
    kummerRoots G m (Fin.append h u) (Fin.append e e') = kummerRoots G m h e ∪ {x | ∃ a, x ^ e' a = u a} := by
  ext x
  simp only [kummerRoots, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (hG | ⟨j, hj⟩)
    · exact Or.inl (Or.inl hG)
    · revert hj
      refine Fin.addCases (fun a hj => ?_) (fun a hj => ?_) j
      · simp only [Fin.append_left] at hj; exact Or.inl (Or.inr ⟨a, hj⟩)
      · simp only [Fin.append_right] at hj; exact Or.inr ⟨a, hj⟩
  · rintro ((hG | ⟨a, ha⟩) | ⟨a, ha⟩)
    · exact Or.inl hG
    · exact Or.inr ⟨Fin.castAdd t2 a, by simpa using ha⟩
    · exact Or.inr ⟨Fin.natAdd t1 a, by simpa using ha⟩

theorem mem_fracSubfield_of_mem_kummerField (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) (B : Subring E) (hKB : ∀ x ∈ K, x ∈ fracSubfield B)
    (hrB : kummerRoots G m h e ⊆ fracSubfield B) :
    ∀ x ∈ kummerField K G m h e, x ∈ fracSubfield B := by
  let F : IntermediateField K E := (fracSubfield B).toIntermediateField (fun c => hKB c c.2)
  have hle : kummerExtension K G m h e ≤ F := by
    unfold kummerExtension
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact hrB hx
  intro x hx
  exact hle hx

theorem isFiniteEtaleOver_of_forall_mem_iff {R C2 : Subalgebra k E} (hRC : R ≤ C2) (T : Subalgebra R E) (hT : ∀ x, x ∈ T ↔ x ∈ C2)
    (hfin : Module.Finite R T) (het : Algebra.Etale R T) : IsFiniteEtaleOver hRC := by
  letI := algebraOfLE hRC
  let e : T ≃ₐ[R] C2 :=
    { toFun := fun x => ⟨x, (hT x).1 x.2⟩
      invFun := fun x => ⟨x, (hT x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact ⟨Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩

theorem isUnit_natCast_subalgebra [CharZero k] (R : Subalgebra k E) (n : ℕ) (hn : 0 < n) : IsUnit (n : R) := by
  have hnk : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have := (isUnit_iff_ne_zero.2 hnk).map (algebraMap k R)
  simpa using this

theorem isFiniteEtaleOver_kummerChart_adjoin_roots_of_units (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t t2 : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (h2 : Fin t2 → E) (e2 : Fin t2 → ℕ)
    (hD : IsKummerDatum K A piA G m h e) (S : Set E) (hS : S.Finite)
    (hroots : kummerRoots G m h2 e2 = kummerRoots G m h e ∪ S)
    (hSu : ∀ x ∈ S, ∃ n, 0 < n ∧ ∃ u ∈ A, u⁻¹ ∈ A ∧ u ≠ 0 ∧ x ^ n = u) :
    ∃ hle : kummerChart K A G m h e ≤ kummerChart K A G m h2 e2, IsFiniteEtaleOver hle := by
  classical
  haveI := hD.charZero_base
  set R := kummerChart K A G m h e with hRdef
  haveI hRic : IsIntegrallyClosed R := kummerChart_isIntegrallyClosed K A G m h e
  have hAR : A ≤ R := le_kummerChart K A G m h e hD.mem_functionField
  have hcore := etale_adjoin_roots_of_isUnit (R := R) (L := E) Subtype.val_injective (isUnit_natCast_subalgebra R) hS.toFinset
    (by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨n, hn, u, huA, huiA, hu0, hxu⟩ := hSu x hx
      refine ⟨n, hn, ⟨u, hAR huA⟩, ?_, hxu⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨u⁻¹, hAR huiA⟩, Subtype.ext ?_⟩
      show u * u⁻¹ = 1
      exact mul_inv_cancel₀ hu0)
  rw [Set.Finite.coe_toFinset] at hcore
  obtain ⟨het, hic⟩ := hcore
  set T := Algebra.adjoin R S with hTdef
  have hSint : ∀ x ∈ S, IsIntegral A x := by
    intro x hx
    obtain ⟨n, hn, u, huA, -, -, hxu⟩ := hSu x hx
    exact isIntegral_of_pow_eq_algebraMap (R := A) hn (c := ⟨u, huA⟩) hxu
  have hF12 : ∀ x ∈ kummerField K G m h e, x ∈ kummerField K G m h2 e2 :=
    kummerField_mono K G m h e h2 e2 (by rw [hroots]; exact Set.subset_union_left)

  let C2R : Subalgebra R E :=
    { toSubsemiring := (kummerChart K A G m h2 e2).toSubsemiring
      algebraMap_mem' := by
        intro r
        exact ⟨isIntegral_trans_subalgebra A R (fun c hc => hc.1) isIntegral_algebraMap, hF12 _ r.2.2⟩ }
  have hTC : T ≤ C2R := by
    rw [hTdef, Algebra.adjoin_le_iff]
    intro x hx
    refine ⟨hSint x hx, ?_⟩
    show x ∈ kummerField K G m h2 e2
    exact kummerRoots_subset_kummerField K G m h2 e2 (by rw [hroots]; exact Or.inr hx)

  have hRT : ∀ y ∈ R, y ∈ T := fun y hy => T.algebraMap_mem (⟨y, hy⟩ : R)
  have hCT : ∀ x ∈ kummerChart K A G m h2 e2, x ∈ T := by
    intro x hx
    have hxR : IsIntegral R x := isIntegral_mono_subalgebra hAR hx.1
    letI aRT : Algebra R T := T.algebra
    letI aTE : Algebra T E := T.toAlgebra
    let aRE : Algebra R E := R.toAlgebra
    letI : @IsScalarTower R T E aRT.toSMul aTE.toSMul aRE.toSMul :=
      @IsScalarTower.of_algebraMap_eq R T E R.toCommSemiring T.toCommSemiring inferInstance
        aRT aTE aRE (fun _ => rfl)
    refine (isIntegrallyClosed_subalgebra_iff T).1 hic x hxR.tower_top ?_
    refine mem_fracSubfield_of_mem_kummerField K G m h2 e2 T.toSubring ?_ ?_ x hx.2
    · intro c hc
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hD.exists_eq_div c hc
      exact ⟨a, hRT a (hAR ha), b, hRT b (hAR hb), hb0, rfl⟩
    · rw [hroots]
      rintro y (hy | hy)
      · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_kummerChart_div_eq K A piA G m h e hD y (kummerRoots_subset_kummerField K G m h e hy)
        exact ⟨a, hRT a ha, b, hRT b hb, hb0, rfl⟩
      · exact ⟨y, Algebra.subset_adjoin hy, 1, T.one_mem, one_ne_zero, (div_one y).symm⟩
  have hle : R ≤ kummerChart K A G m h2 e2 := fun y hy => hTC (hRT y hy)
  haveI : Algebra.IsIntegral R T := Algebra.IsIntegral.adjoin (fun x hx => isIntegral_mono_subalgebra hAR (hSint x hx))
  haveI : Algebra.FiniteType R T := inferInstance
  have hfin : Module.Finite R T := Algebra.IsIntegral.finite
  exact ⟨hle, isFiniteEtaleOver_of_forall_mem_iff hle T (fun x => ⟨fun hx => hTC hx, fun hx => hCT x hx⟩) hfin het⟩

theorem mem_localizationAt_of_mem (A : Subalgebra k E) (p : Ideal A) (hp : p.IsPrime) {a : E} (ha : a ∈ A) :
    a ∈ localizationAt A p := by
  apply Algebra.subset_adjoin
  exact ⟨⟨a, ha⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem isKummerDatum_change_list {K : IntermediateField k E} {A : Subalgebra k E} {piA : Ideal A} {r' t t' : ℕ}
    {G : Fin r' → E} {m : ℕ} {h : Fin t → E} {e : Fin t → ℕ} (hD : IsKummerDatum K A piA G m h e)
    (h' : Fin t' → E) (e' : Fin t' → ℕ) (he' : ∀ a, 0 < e' a) (hh' : ∀ a, h' a ∈ K ∧ h' a ≠ 0)
    (hu' : ∀ p : Ideal A, p.IsPrime → ¬ piA ≤ p → ∀ a, h' a ∈ localizationAt A p ∧ (h' a)⁻¹ ∈ localizationAt A p) :
    IsKummerDatum K A piA G m h' e' where
  isAlgClosed_base := hD.isAlgClosed_base
  charZero_base := hD.charZero_base
  isAlgClosed_ambient := hD.isAlgClosed_ambient
  fg := hD.fg
  isIntegrallyClosed := hD.isIntegrallyClosed
  mem_functionField := hD.mem_functionField
  exists_eq_div := hD.exists_eq_div
  rootDegree_pos := hD.rootDegree_pos
  equationOrder_pos := he'
  frame_mem_ne_zero := hD.frame_mem_ne_zero
  equation_mem_ne_zero := hh'
  isUnit_localizationAt_of_not_le := fun p hp hpZ => ⟨(hD.isUnit_localizationAt_of_not_le p hp hpZ).1, hu' p hp hpZ⟩

theorem kummerChartFiniteEtaleOfUnits (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : KummerChartFiniteEtaleOfUnits K A piA G m h e := by
  intro hD hunit
  have hD0 : IsKummerDatum K A piA G m (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) :=
    isKummerDatum_change_list hD _ _ (fun a => a.elim0) (fun a => a.elim0) (fun _ _ _ a => a.elim0)
  have hfin := kummerRoots_finite K G m h e (fun i => (hD.frame_mem_ne_zero i).1) (fun a => (hD.equation_mem_ne_zero a).1) hD.rootDegree_pos hD.equationOrder_pos
  refine isFiniteEtaleOver_kummerChart_adjoin_roots_of_units K A piA G m _ _ h e hD0 {x | ∃ a, x ^ e a = h a}
    (hfin.subset (fun x hx => Or.inr hx)) ?_ ?_
  · ext x
    simp only [kummerRoots, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (hG | hh)
      · exact Or.inl (Or.inl hG)
      · exact Or.inr hh
    · rintro ((hG | ⟨a, -⟩) | hh)
      · exact Or.inl hG
      · exact a.elim0
      · exact Or.inr hh
  · rintro x ⟨a, ha⟩
    exact ⟨e a, hD.equationOrder_pos a, h a, (hunit a).1, (hunit a).2, (hD.equation_mem_ne_zero a).2, ha⟩

theorem kummerChartChangeOfTrivialization (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : KummerChartChangeOfTrivialization K A piA G m h e := by
  intro hD u hu h'
  haveI := hD.isAlgClosed_ambient
  have hAK := hD.mem_functionField
  have hh'K : ∀ a, h' a ∈ K ∧ h' a ≠ 0 := fun a =>
    ⟨mul_mem (hAK _ (hu a).2.1) (hD.equation_mem_ne_zero a).1, mul_ne_zero (hu a).1 (hD.equation_mem_ne_zero a).2⟩
  have hD' : IsKummerDatum K A piA G m h' e := by
    refine isKummerDatum_change_list hD h' e hD.equationOrder_pos hh'K ?_
    intro p hp hpZ a
    have h1 := (hD.isUnit_localizationAt_of_not_le p hp hpZ).2 a
    have hu1 := mem_localizationAt_of_mem A p hp (hu a).2.1
    have hu2 := mem_localizationAt_of_mem A p hp (hu a).2.2
    refine ⟨mul_mem hu1 h1.1, ?_⟩
    show (u a * h a)⁻¹ ∈ localizationAt A p
    rw [mul_inv]
    exact mul_mem hu2 h1.2
  let Su : Set E := {x | ∃ a, x ^ e a = u a}
  have hSu : ∀ x ∈ Su, ∃ n, 0 < n ∧ ∃ v ∈ A, v⁻¹ ∈ A ∧ v ≠ 0 ∧ x ^ n = v := by
    rintro x ⟨a, ha⟩
    exact ⟨e a, hD.equationOrder_pos a, u a, (hu a).2.1, (hu a).2.2, (hu a).1, ha⟩
  have hSufin : Su.Finite := by
    have := kummerRoots_finite K G m u e (fun i => (hD.frame_mem_ne_zero i).1) (fun a => hAK _ (hu a).2.1) hD.rootDegree_pos hD.equationOrder_pos
    exact this.subset (fun x hx => Or.inr hx)
  have hr1 := kummerRoots_append G m h u e e
  have hr2 := kummerRoots_append G m h' u e e
  have hy : ∀ a, ∃ y : E, y ^ e a = u a := fun a => IsAlgClosed.exists_pow_nat_eq _ (hD.equationOrder_pos a)
  choose y hy using hy
  have hy0 : ∀ a, y a ≠ 0 := fun a h0 => (hu a).1 (by rw [← hy a, h0, zero_pow (hD.equationOrder_pos a).ne'])
  have hyF1 : ∀ a, y a ∈ kummerField K G m (Fin.append h u) (Fin.append e e) := fun a =>
    kummerRoots_subset_kummerField K G m _ _ (by rw [hr1]; exact Or.inr ⟨a, hy a⟩)
  have hyF2 : ∀ a, y a ∈ kummerField K G m (Fin.append h' u) (Fin.append e e) := fun a =>
    kummerRoots_subset_kummerField K G m _ _ (by rw [hr2]; exact Or.inr ⟨a, hy a⟩)
  have hF12 : ∀ x ∈ kummerField K G m (Fin.append h u) (Fin.append e e),
      x ∈ kummerField K G m (Fin.append h' u) (Fin.append e e) := by
    have hle : kummerExtension K G m (Fin.append h u) (Fin.append e e) ≤
        kummerExtension K G m (Fin.append h' u) (Fin.append e e) := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro x hx
      rw [hr1] at hx
      rcases hx with ((hG | ⟨a, ha⟩) | hu')
      · exact kummerRoots_subset_kummerField K G m _ _ (by rw [hr2]; exact Or.inl (Or.inl hG))
      · have hxy : x * y a ∈ kummerField K G m (Fin.append h' u) (Fin.append e e) :=
          kummerRoots_subset_kummerField K G m _ _ (by
            rw [hr2]; exact Or.inl (Or.inr ⟨a, by rw [mul_pow, ha, hy a, mul_comm]⟩))
        have hx : x = x * y a / y a := by field_simp [hy0 a]
        rw [hx]
        exact div_mem hxy (hyF2 a)
      · exact kummerRoots_subset_kummerField K G m _ _ (by rw [hr2]; exact Or.inr hu')
    exact fun x hx => hle hx
  have hF21 : ∀ x ∈ kummerField K G m (Fin.append h' u) (Fin.append e e),
      x ∈ kummerField K G m (Fin.append h u) (Fin.append e e) := by
    have hle : kummerExtension K G m (Fin.append h' u) (Fin.append e e) ≤
        kummerExtension K G m (Fin.append h u) (Fin.append e e) := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro x hx
      rw [hr2] at hx
      rcases hx with ((hG | ⟨a, ha⟩) | hu')
      · exact kummerRoots_subset_kummerField K G m _ _ (by rw [hr1]; exact Or.inl (Or.inl hG))
      · have hxy : x / y a ∈ kummerField K G m (Fin.append h u) (Fin.append e e) :=
          kummerRoots_subset_kummerField K G m _ _ (by
            rw [hr1]; refine Or.inl (Or.inr ⟨a, ?_⟩)
            rw [div_pow, ha, hy a]
            show u a * h a / u a = h a
            field_simp [(hu a).1])
        have hx : x = x / y a * y a := by field_simp [hy0 a]
        rw [hx]
        exact mul_mem hxy (hyF1 a)
      · exact kummerRoots_subset_kummerField K G m _ _ (by rw [hr1]; exact Or.inr hu')
    exact fun x hx => hle hx
  have hFeq : kummerField K G m (Fin.append h u) (Fin.append e e) = kummerField K G m (Fin.append h' u) (Fin.append e e) :=
    IntermediateField.ext fun x => ⟨hF12 x, hF21 x⟩
  obtain ⟨h1, hf1⟩ := isFiniteEtaleOver_kummerChart_adjoin_roots_of_units K A piA G m h e (Fin.append h u) (Fin.append e e) hD Su hSufin hr1 hSu
  obtain ⟨h2, hf2⟩ := isFiniteEtaleOver_kummerChart_adjoin_roots_of_units K A piA G m h' e (Fin.append h' u) (Fin.append e e) hD' Su hSufin hr2 hSu
  have hC : kummerChart K A G m (Fin.append h' u) (Fin.append e e) = kummerChart K A G m (Fin.append h u) (Fin.append e e) := by
    unfold kummerChart; rw [hFeq]
  have key : ∀ C : Subalgebra k E, kummerChart K A G m (Fin.append h' u) (Fin.append e e) = C →
      ∃ h2 : kummerChart K A G m h' e ≤ C, IsFiniteEtaleOver h2 := by
    rintro C rfl; exact ⟨h2, hf2⟩
  obtain ⟨h2', hf2'⟩ := key _ hC
  exact ⟨hFeq, h1, h2', hf1, hf2'⟩

end Glob

end Foliation.AllRanks.Global.KummerCharts
