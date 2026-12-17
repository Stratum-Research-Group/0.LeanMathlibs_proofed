import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationAtForms.NormalizationFiniteAtForm
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_ne_zero_mulVec_eq_zero_of_map {E L : Type u} [Field E] [Field L] (φ : E →+* L) {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n E) (c : n → L) (hc : (A.map φ).mulVec c = 0) (hc0 : c ≠ 0) : ∃ e : n → E, e ≠ 0 ∧ A.mulVec e = 0 := by
  by_contra hne
  push Not at hne
  have hker : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro e he
    by_contra h0
    exact hne e h0 (by simpa [Matrix.toLin'_apply] using he)
  obtain ⟨g', hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hBA : LinearMap.toMatrix' g' * A = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  apply hc0
  have h1 : (LinearMap.toMatrix' g').map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_one φ (map_zero φ) (map_one φ)]
  calc c = (1 : Matrix n n L).mulVec c := (Matrix.one_mulVec c).symm
    _ = 0 := by rw [← h1, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_ratFunc_eq_algebraMap_polynomial {F : Type u} [Field F] {R : Type u} [CommSemiring R] [Algebra R F[X]] (x : R) :
    algebraMap R (RatFunc F) x = algebraMap F[X] (RatFunc F) (algebraMap R F[X] x) := by
  rw [RatFunc.algebraMap_apply, map_one, div_one]

theorem algebraMap_ratFunc_eq_C {F : Type u} [Field F] (x : F) : algebraMap F (RatFunc F) x = algebraMap F[X] (RatFunc F) (C x) := by
  rw [algebraMap_ratFunc_eq_algebraMap_polynomial, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

noncomputable def levelPolynomialInclusion (M : FunctionFieldForm g K) : M.FormField[X] →+* K[X] := Polynomial.mapRingHom M.incl

theorem levelPolynomialInclusion_injective (M : FunctionFieldForm g K) : Function.Injective (levelPolynomialInclusion M) :=
  Polynomial.map_injective _ M.incl.injective

noncomputable def levelRatFuncInclusion (M : FunctionFieldForm g K) : RatFunc M.FormField →+* RatFunc K :=
  RatFunc.mapRingHom (levelPolynomialInclusion M) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (levelPolynomialInclusion_injective M))

theorem levelRatFuncInclusion_algebraMap_polynomial (M : FunctionFieldForm g K) (p : M.FormField[X]) :
    levelRatFuncInclusion M (algebraMap M.FormField[X] (RatFunc M.FormField) p) = algebraMap K[X] (RatFunc K) (p.map M.incl) := by
  have h := RatFunc.map_apply_div (levelPolynomialInclusion M) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (levelPolynomialInclusion_injective M)) p 1
  simp only [map_one, div_one] at h
  exact h

theorem levelRatFuncInclusion_algebraMap_subfield (M : FunctionFieldForm g K) (c : M.E) :
    levelRatFuncInclusion M (algebraMap M.E (RatFunc M.FormField) c) = algebraMap g.Eb (RatFunc K) (c : g.Eb) := by
  rw [algebraMap_ratFunc_eq_algebraMap_polynomial (R := M.E), levelRatFuncInclusion_algebraMap_polynomial, algebraMap_ratFunc_eq_algebraMap_polynomial (R := g.Eb), Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Polynomial.map_C, M.compat]

theorem algebraMap_valuedField_ratFunc_eq_C (c : g.Eb) : algebraMap g.Eb (RatFunc K) c = algebraMap K[X] (RatFunc K) (C (algebraMap g.Eb K c)) := by
  rw [algebraMap_ratFunc_eq_algebraMap_polynomial, Polynomial.algebraMap_apply]

theorem algebraMap_ratFunc_algebraMap_subfield (M : FunctionFieldForm g K) (r : M.E) :
    algebraMap M.FormField (RatFunc M.FormField) (algebraMap M.E M.FormField r) = algebraMap M.E (RatFunc M.FormField) r := by
  rw [algebraMap_ratFunc_eq_C, algebraMap_ratFunc_eq_algebraMap_polynomial (R := M.E), Polynomial.algebraMap_apply]

theorem exists_finset_adjoin_ratFunc_eq_top (M : FunctionFieldForm g K) : ∃ s : Finset (RatFunc M.FormField), IntermediateField.adjoin M.E (s : Set (RatFunc M.FormField)) = ⊤ := by
  classical
  obtain ⟨s0, hs0⟩ := M.fg
  refine ⟨insert (algebraMap M.FormField[X] (RatFunc M.FormField) X) (s0.image (algebraMap M.FormField (RatFunc M.FormField))), ?_⟩
  set F := IntermediateField.adjoin M.E ((insert (algebraMap M.FormField[X] (RatFunc M.FormField) X) (s0.image (algebraMap M.FormField (RatFunc M.FormField))) :
    Finset (RatFunc M.FormField)) : Set (RatFunc M.FormField)) with hF
  let T : IntermediateField M.E M.FormField := (F.toSubfield.comap (algebraMap M.FormField (RatFunc M.FormField))).toIntermediateField fun r => by
    show algebraMap M.FormField (RatFunc M.FormField) (algebraMap M.E M.FormField r) ∈ F
    rw [algebraMap_ratFunc_algebraMap_subfield]; exact F.algebraMap_mem r
  have hT : IntermediateField.adjoin M.E (s0 : Set M.FormField) ≤ T := IntermediateField.adjoin_le_iff.2 fun y hy => by
    show algebraMap M.FormField (RatFunc M.FormField) y ∈ F
    exact IntermediateField.subset_adjoin _ _ (by
      rw [Finset.coe_insert, Finset.coe_image]; exact Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
  have hK : ∀ y : M.FormField, algebraMap M.FormField (RatFunc M.FormField) y ∈ F := fun y => by
    have : y ∈ T := hT (hs0 ▸ IntermediateField.mem_top)
    exact this
  have hX : algebraMap M.FormField[X] (RatFunc M.FormField) X ∈ F :=
    IntermediateField.subset_adjoin _ _ (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)
  have hP : ∀ p : M.FormField[X], algebraMap M.FormField[X] (RatFunc M.FormField) p ∈ F := fun p => by
    induction p using Polynomial.induction_on with
    | C a => rw [← algebraMap_ratFunc_eq_C]; exact hK a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX
  rw [eq_top_iff]
  intro x _
  rw [← RatFunc.num_div_denom x]
  exact div_mem (hP _) (hP _)

theorem exists_subfield_relation_of_valuedField_relation (M : FunctionFieldForm g K) (n : ℕ) (P : Fin n → M.FormField[X]) (c : Fin n → g.Eb) (hc0 : ∃ i, c i ≠ 0)
    (h : ∀ m : ℕ, ∑ i, algebraMap g.Eb K (c i) * M.incl ((P i).coeff m) = 0) :
    ∃ e : Fin n → M.E, e ≠ 0 ∧ ∀ m : ℕ, ∑ i, algebraMap M.E M.FormField (e i) * (P i).coeff m = 0 := by
  classical
  let D := Finset.univ.sup fun i => (P i).natDegree
  let v : ULift.{u} (Fin n × Fin (D + 1)) → M.FormField := fun im => (P im.down.1).coeff im.down.2
  let W := Submodule.span M.E (Set.range v)
  haveI : FiniteDimensional M.E W := FiniteDimensional.span_of_finite _ (Set.finite_range v)
  let b : Module.Basis (Fin (Module.finrank M.E W)) M.E W := Module.finBasis M.E W
  let a : ULift.{u} (Fin n × Fin (D + 1)) → Fin (Module.finrank M.E W) → M.E := fun im => b.repr ⟨v im, Submodule.subset_span ⟨im, rfl⟩⟩
  have hv : ∀ im, v im = ∑ j, algebraMap M.E M.FormField (a im j) * ((b j : W) : M.FormField) := by
    intro im
    have h2 := congrArg Subtype.val (b.sum_repr ⟨v im, Submodule.subset_span ⟨im, rfl⟩⟩)
    rw [Submodule.coe_sum] at h2
    refine h2.symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def]
  have hind : ∀ d : Fin (Module.finrank M.E W) → g.Eb, ∑ j, algebraMap g.Eb K (d j) * M.incl ((b j : W) : M.FormField) = 0 → d = 0 := by
    intro d hd
    by_contra hd0
    obtain ⟨e, heE, he0, he⟩ := M.ld _ (fun j => ((b j : W) : M.FormField)) d hd (by
      by_contra h'; push Not at h'; exact hd0 (funext h'))
    let e' : Fin (Module.finrank M.E W) → M.E := fun j => ⟨e j, heE j⟩
    have hs : ∑ j, e' j • b j = 0 := by
      apply Subtype.ext
      apply M.incl.injective
      rw [Submodule.coe_sum, map_sum, Submodule.coe_zero, map_zero, ← he]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, Algebra.smul_def, map_mul, M.compat]
    obtain ⟨j, hj⟩ := he0
    exact hj (congrArg Subtype.val (Fintype.linearIndependent_iff.1 b.linearIndependent e' hs j))
  let A : Matrix (Fin (D + 1) × Fin (Module.finrank M.E W)) (Fin n) M.E := fun mj i => a ⟨(i, mj.1)⟩ mj.2
  have hA : (A.map M.E.subtype).mulVec c = 0 := by
    funext mj
    have h1 := h mj.1
    have h2i : ∀ i, algebraMap g.Eb K (c i) * M.incl ((P i).coeff mj.1) =
        ∑ j, algebraMap g.Eb K (c i * (a ⟨(i, mj.1)⟩ j : g.Eb)) * M.incl ((b j : W) : M.FormField) := by
      intro i
      have hvi : (P i).coeff mj.1 = v ⟨(i, mj.1)⟩ := rfl
      rw [hvi, hv, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, M.compat]; ring
    have h2 : ∑ i, algebraMap g.Eb K (c i) * M.incl ((P i).coeff mj.1) =
        ∑ j, algebraMap g.Eb K (∑ i, c i * (a ⟨(i, mj.1)⟩ j : g.Eb)) * M.incl ((b j : W) : M.FormField) := by
      rw [Finset.sum_congr rfl fun i _ => h2i i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, Finset.sum_mul]
    have h3 := hind _ (h2 ▸ h1)
    have h4 := congrFun h3 mj.2
    simp only [Pi.zero_apply] at h4
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]; rfl
  obtain ⟨e, he0, he⟩ := exists_ne_zero_mulVec_eq_zero_of_map M.E.subtype A c hA (by
    obtain ⟨i, hi⟩ := hc0; exact fun h' => hi (by simpa using congrFun h' i))
  refine ⟨e, he0, fun m => ?_⟩
  by_cases hm : m ≤ D
  · let m' : Fin (D + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    have hti : ∀ i, algebraMap M.E M.FormField (e i) * (P i).coeff m =
        ∑ j, algebraMap M.E M.FormField (e i * a ⟨(i, m')⟩ j) * ((b j : W) : M.FormField) := by
      intro i
      have hvi : (P i).coeff m = v ⟨(i, m')⟩ := rfl
      rw [hvi, hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [Finset.sum_congr rfl fun i _ => hti i, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    have h5 := congrFun he (m', j)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h5
    have h6 : ∑ i, e i * a ⟨(i, m')⟩ j = 0 := by
      rw [← h5]; refine Finset.sum_congr rfl fun i _ => ?_; rw [mul_comm]
    rw [h6, map_zero, zero_mul]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    exact lt_of_le_of_lt (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i)) (not_le.1 hm)

theorem exists_subfield_coeffs_of_linearDependent (M : FunctionFieldForm g K) (n : ℕ) (f : Fin n → RatFunc M.FormField) (c : Fin n → g.Eb)
    (h : ∑ i, algebraMap g.Eb (RatFunc K) (c i) * levelRatFuncInclusion M (f i) = 0) (hc : ∃ i, c i ≠ 0) :
    ∃ e : Fin n → g.Eb, (∀ i, e i ∈ M.E) ∧ (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap g.Eb (RatFunc K) (e i) * levelRatFuncInclusion M (f i) = 0 := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors M.FormField[X]) Finset.univ f
  choose P hP using fun i => hd i (Finset.mem_univ i)
  have hd0 : (d : M.FormField[X]) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hD : levelRatFuncInclusion M (algebraMap _ (RatFunc M.FormField) (d : M.FormField[X])) ≠ 0 := by
    rw [levelRatFuncInclusion_algebraMap_polynomial]
    exact fun h0 => (Polynomial.map_ne_zero hd0) (hinj (h0.trans (map_zero _).symm))
  have hf : ∀ i, levelRatFuncInclusion M (f i) * levelRatFuncInclusion M (algebraMap _ _ (d : M.FormField[X])) = algebraMap K[X] (RatFunc K) ((P i).map M.incl) := by
    intro i; rw [← map_mul, mul_comm, ← Algebra.smul_def, ← hP i, levelRatFuncInclusion_algebraMap_polynomial]
  have hc' : ∀ m, ∑ i, algebraMap g.Eb K (c i) * M.incl ((P i).coeff m) = 0 := by
    have h2 : algebraMap K[X] (RatFunc K) (∑ i, C (algebraMap g.Eb K (c i)) * (P i).map M.incl) = 0 := by
      have h1 := congrArg (· * levelRatFuncInclusion M (algebraMap _ _ (d : M.FormField[X]))) h
      simp only [zero_mul, Finset.sum_mul, mul_assoc, hf] at h1
      rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, algebraMap_valuedField_ratFunc_eq_C]
    have h3 := hinj (h2.trans (map_zero _).symm)
    intro m
    have h4 := congrArg (fun p => Polynomial.coeff p m) h3
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map] using h4
  obtain ⟨e, he0, he⟩ := exists_subfield_relation_of_valuedField_relation M n P c hc hc'
  refine ⟨fun i => (e i : g.Eb), fun i => (e i).2, ?_, ?_⟩
  · by_contra h0; push Not at h0; exact he0 (funext fun i => Subtype.ext (h0 i))
  · apply (mul_left_inj' hD).1
    rw [zero_mul, Finset.sum_mul]
    simp only [mul_assoc, hf]
    have h5 : ∑ i, (C (algebraMap M.E M.FormField (e i)) * P i) = 0 := by
      ext m; simp [Polynomial.finsetSum_coeff, he m]
    have h6 := congrArg (fun p => algebraMap K[X] (RatFunc K) (p.map M.incl)) h5
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, M.compat, map_sum, map_mul,
      Polynomial.map_zero, map_zero] at h6
    rw [← h6]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algebraMap_valuedField_ratFunc_eq_C]

def MemSpanLevelRatFunc (M : FunctionFieldForm g K) (x : RatFunc K) : Prop :=
  ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → RatFunc M.FormField), x = ∑ i, algebraMap g.Eb (RatFunc K) (c i) * levelRatFuncInclusion M (f i)

theorem memSpanLevelRatFunc_zero (M : FunctionFieldForm g K) : MemSpanLevelRatFunc M 0 := ⟨0, Fin.elim0, Fin.elim0, by simp⟩

theorem memSpanLevelRatFunc_add (M : FunctionFieldForm g K) {x y : RatFunc K} (hx : MemSpanLevelRatFunc M x) (hy : MemSpanLevelRatFunc M y) : MemSpanLevelRatFunc M (x + y) := by
  obtain ⟨n, c, f, rfl⟩ := hx
  obtain ⟨m, d, f', rfl⟩ := hy
  exact ⟨n + m, Fin.append c d, Fin.append f f', by rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩

theorem memSpanLevelRatFunc_algebraMap_mul (M : FunctionFieldForm g K) (c : g.Eb) (f : RatFunc M.FormField) : MemSpanLevelRatFunc M (algebraMap g.Eb (RatFunc K) c * levelRatFuncInclusion M f) :=
  ⟨1, fun _ => c, fun _ => f, by simp⟩

theorem memSpanLevelRatFunc_sum (M : FunctionFieldForm g K) {ι : Type*} (s : Finset ι) (x : ι → RatFunc K) (h : ∀ i ∈ s, MemSpanLevelRatFunc M (x i)) :
    MemSpanLevelRatFunc M (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => memSpanLevelRatFunc_add M) (memSpanLevelRatFunc_zero M) h

theorem memSpanLevelRatFunc_polynomial_mul (M : FunctionFieldForm g K) (P : K[X]) (z : RatFunc M.FormField) :
    MemSpanLevelRatFunc M (algebraMap K[X] (RatFunc K) P * levelRatFuncInclusion M z) := by
  classical
  rw [P.as_sum_support_C_mul_X_pow, map_sum, Finset.sum_mul]
  refine memSpanLevelRatFunc_sum M _ _ fun m _ => ?_
  obtain ⟨n, c, f, hκ⟩ := M.gen (P.coeff m)
  have hpoly : C (P.coeff m) * X ^ m = ∑ k, C (algebraMap g.Eb K (c k) * M.incl (f k)) * X ^ m := by
    rw [hκ, map_sum, Finset.sum_mul]
  have : algebraMap K[X] (RatFunc K) (C (P.coeff m) * X ^ m) * levelRatFuncInclusion M z =
      ∑ k, algebraMap g.Eb (RatFunc K) (c k) * levelRatFuncInclusion M (algebraMap M.FormField[X] (RatFunc M.FormField) (C (f k) * X ^ m) * z) := by
    rw [hpoly, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul (levelRatFuncInclusion M), levelRatFuncInclusion_algebraMap_polynomial, algebraMap_valuedField_ratFunc_eq_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    simp only [map_mul]
    ring
  rw [this]
  exact memSpanLevelRatFunc_sum M _ _ fun k _ => memSpanLevelRatFunc_algebraMap_mul M _ _

theorem isIntegral_levelPolynomialInclusion (M : FunctionFieldForm g K) (P : K[X]) : @IsIntegral M.FormField[X] K[X] _ _ (levelPolynomialInclusion M).toAlgebra P := by
  letI : Algebra M.FormField[X] K[X] := (levelPolynomialInclusion M).toAlgebra
  have hC : ∀ κ : K, IsIntegral M.FormField[X] (C κ) := by
    intro κ
    obtain ⟨n, c, f, rfl⟩ := M.gen κ
    rw [map_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    rw [C_mul]
    refine IsIntegral.mul ?_ ?_
    · have h1 : IsIntegral g.E₀ (c i) := (g.isAlgebraic_discreteSubfield (c i)).isIntegral
      let φ : g.E₀ →+* M.FormField[X] := (Polynomial.C).comp ((algebraMap M.E M.FormField).comp (Subfield.inclusion M.le))
      refine IsIntegral.map_of_comp_eq φ ((Polynomial.C).comp (algebraMap g.Eb K)) (RingHom.ext fun x => ?_) h1
      show levelPolynomialInclusion M (C (algebraMap M.E M.FormField (Subfield.inclusion M.le x))) = C (algebraMap g.Eb K (algebraMap g.E₀ g.Eb x))
      rw [levelPolynomialInclusion, Polynomial.coe_mapRingHom, Polynomial.map_C, M.compat]
      rfl
    · have : C (M.incl (f i)) = algebraMap M.FormField[X] K[X] (C (f i)) := by
        show _ = levelPolynomialInclusion M (C (f i)); rw [levelPolynomialInclusion, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [this]; exact isIntegral_algebraMap
  have hX : IsIntegral M.FormField[X] (X : K[X]) := by
    have : (X : K[X]) = algebraMap M.FormField[X] K[X] X := by
      show _ = levelPolynomialInclusion M X; rw [levelPolynomialInclusion, Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [this]; exact isIntegral_algebraMap
  rw [P.as_sum_support_C_mul_X_pow]
  exact IsIntegral.sum _ fun m _ => IsIntegral.mul (hC _) (IsIntegral.pow hX _)

theorem exists_sum_eq_levelRatFuncInclusion (M : FunctionFieldForm g K) (x : RatFunc K) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → RatFunc M.FormField), x = ∑ i, algebraMap g.Eb (RatFunc K) (c i) * levelRatFuncInclusion M (f i) := by
  letI : Algebra M.FormField[X] K[X] := (levelPolynomialInclusion M).toAlgebra
  have hQ := RatFunc.denom_ne_zero x
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := M.FormField[X]) hQ (Ideal.mem_span_singleton_self _) (isIntegral_levelPolynomialInclusion M (RatFunc.denom x))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨R, hR⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 ha)
  have hpa : algebraMap M.FormField[X] K[X] a = a.map M.incl := by
    show levelPolynomialInclusion M a = _; rw [levelPolynomialInclusion, Polynomial.coe_mapRingHom]
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hma : a.map M.incl ≠ 0 := Polynomial.map_ne_zero ha0
  have hma' : algebraMap K[X] (RatFunc K) (a.map M.incl) ≠ 0 := fun h0 => hma (hinj (h0.trans (map_zero _).symm))
  have hQ' : algebraMap K[X] (RatFunc K) (RatFunc.denom x) ≠ 0 := fun h0 => hQ (hinj (h0.trans (map_zero _).symm))
  have hinc : levelRatFuncInclusion M (algebraMap M.FormField[X] (RatFunc M.FormField) a)⁻¹ = (algebraMap K[X] (RatFunc K) (a.map M.incl))⁻¹ := by
    rw [map_inv₀, levelRatFuncInclusion_algebraMap_polynomial]
  have hx : x = algebraMap K[X] (RatFunc K) (RatFunc.num x * R) * levelRatFuncInclusion M (algebraMap M.FormField[X] (RatFunc M.FormField) a)⁻¹ := by
    rw [hinc, ← hpa, ← hR, map_mul, map_mul]
    have hR0 : algebraMap K[X] (RatFunc K) R ≠ 0 := by
      intro h0; apply hma'; rw [← hpa, ← hR, map_mul, h0, zero_mul]
    conv_lhs => rw [← RatFunc.num_div_denom x]
    field_simp
  rw [hx]
  exact memSpanLevelRatFunc_polynomial_mul M _ _

noncomputable def ratFuncLevel (M : FunctionFieldForm g K) : FunctionFieldForm g (RatFunc K) where
  toDiscreteSubfieldOver := M.toDiscreteSubfieldOver
  FormField := RatFunc M.FormField
  incl := levelRatFuncInclusion M
  compat := levelRatFuncInclusion_algebraMap_subfield M
  fg := exists_finset_adjoin_ratFunc_eq_top M
  ld := exists_subfield_coeffs_of_linearDependent M
  gen := exists_sum_eq_levelRatFuncInclusion M

end

theorem normalizationFiniteAtRatFunc : NormalizationFiniteAtRatFunc.{u} := fun _ _ g K _ _ M hR => normalizationFinite_of_formOver g g.E₀ (RatFunc K) (ratFuncLevel M) hR

end Desingularization.SemistableReduction.LevelIdeals
