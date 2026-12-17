import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

open LaurentPolynomial

variable (κ : Type*) [Field κ] {ι : Type*} (υ : Type*) (e : ι → ℕ)

def weightedReesGenerators : Set (LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) :=
  {T 1} ∪ Set.range fun s => C (MvPowerSeries.X (Sum.inl s)) * T (-(e s : ℤ))

def weightedReesRing : Subalgebra (MvPowerSeries (ι ⊕ υ) κ)
    (LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) :=
  Algebra.adjoin _ (weightedReesGenerators κ υ e)

def weightedReesT : weightedReesRing κ υ e :=
  ⟨T 1, Algebra.subset_adjoin (Or.inl rfl)⟩

def weightedReesY (s : ι) : weightedReesRing κ υ e :=
  ⟨C (MvPowerSeries.X (Sum.inl s)) * T (-(e s : ℤ)), Algebra.subset_adjoin (Or.inr ⟨s, rfl⟩)⟩

def weightedReesU (t : υ) : weightedReesRing κ υ e :=
  algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) (MvPowerSeries.X (Sum.inr t))

def weightedReesIdeal : Ideal (weightedReesRing κ υ e) :=
  Ideal.span (Set.range (weightedReesU κ υ e) ∪ {weightedReesT κ υ e} ∪ Set.range (weightedReesY κ υ e))

variable {κ e}

section WeightedReesMembershipFacts

variable {υ}

variable (κ υ e) in

def weightedReesWeightIdeal (i : ℤ) : Ideal (MvPowerSeries (ι ⊕ υ) κ) :=
  Ideal.span {g | ∃ b : ι →₀ ℕ, i ≤ ((b.sum fun s m => m * e s : ℕ) : ℤ) ∧
    g = MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1}

theorem weightedReesWeight_add (b c : ι →₀ ℕ) :
    ((b + c).sum fun s m => m * e s) = (b.sum fun s m => m * e s) + (c.sum fun s m => m * e s) :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem weightedReesWeightIdeal_eq_top {i : ℤ} (hi : i ≤ 0) :
    weightedReesWeightIdeal κ υ e i = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨0, by simpa using hi, ?_⟩
  simp

theorem weightedReesWeightIdeal_mul (i j : ℤ) :
    weightedReesWeightIdeal κ υ e i * weightedReesWeightIdeal κ υ e j ≤
      weightedReesWeightIdeal κ υ e (i + j) := by
  rw [weightedReesWeightIdeal, weightedReesWeightIdeal, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨b + c, ?_, ?_⟩
  · rw [weightedReesWeight_add, Nat.cast_add]; omega
  · dsimp only
    rw [MvPowerSeries.monomial_mul_monomial, Finsupp.mapDomain_add, one_mul]

theorem weightedReesWeightIdeal_X (s : ι) :
    (MvPowerSeries.X (Sum.inl s) : MvPowerSeries (ι ⊕ υ) κ) ∈
      weightedReesWeightIdeal κ υ e (e s) := by
  refine Ideal.subset_span ⟨Finsupp.single s 1, by simp [Finsupp.sum_single_index], ?_⟩
  rw [Finsupp.mapDomain_single]
  rfl

variable (κ υ e) in

def weightedReesCoeffSubalgebra : Subalgebra (MvPowerSeries (ι ⊕ υ) κ)
    (LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) where
  carrier := {f | ∀ n : ℤ, f.coeff n ∈ weightedReesWeightIdeal κ υ e (-n)}
  mul_mem' {f g} hf hg n := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
    split_ifs with h
    · have hab : -n = -a + -b := by omega
      rw [hab]
      exact weightedReesWeightIdeal_mul _ _ (Ideal.mul_mem_mul (hf a) (hg b))
    · exact zero_mem _
  one_mem' n := by
    have h := LaurentPolynomial.C_apply (1 : MvPowerSeries (ι ⊕ υ) κ) n
    rw [map_one] at h
    rw [h]
    split_ifs with hn
    · rw [weightedReesWeightIdeal_eq_top (by omega)]; exact Submodule.mem_top
    · exact zero_mem _
  add_mem' {f g} hf hg n := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hf n) (hg n)
  zero_mem' n := by simp
  algebraMap_mem' g n := by
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
    split_ifs with hn
    · rw [weightedReesWeightIdeal_eq_top (by omega)]; exact Submodule.mem_top
    · exact zero_mem _

theorem weightedReesRing_le_coeffSubalgebra :
    weightedReesRing κ υ e ≤ weightedReesCoeffSubalgebra κ υ e := by
  rw [weightedReesRing, Algebra.adjoin_le_iff]
  rintro f (hf | ⟨s, rfl⟩)
  · rw [Set.mem_singleton_iff] at hf
    subst hf
    intro n
    rw [LaurentPolynomial.T_apply]
    split_ifs with hn
    · rw [weightedReesWeightIdeal_eq_top (by omega)]; exact Submodule.mem_top
    · exact zero_mem _
  · intro n
    dsimp only
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hn
    · rw [← hn, neg_neg]; exact weightedReesWeightIdeal_X s
    · exact zero_mem _

theorem weightedRees_prod_gen (b : ι →₀ ℕ) :
    (b.prod fun s m => (C (MvPowerSeries.X (Sum.inl s)) * T (-(e s : ℤ)) :
      LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) ^ m) =
      C (MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1) *
        T (-((b.sum fun s m => m * e s : ℕ) : ℤ)) := by
  induction b using Finsupp.induction with
  | zero => simp
  | single_add a m b ha hm ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), ih,
      Finsupp.prod_single_index (by simp), weightedReesWeight_add, Finsupp.sum_single_index
      (zero_mul _), Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      show (MvPowerSeries.monomial (Finsupp.single (Sum.inl a) m + Finsupp.mapDomain Sum.inl b)
        (1 : κ) : MvPowerSeries (ι ⊕ υ) κ) = MvPowerSeries.monomial (Finsupp.single (Sum.inl a) m) 1 *
        MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1 by
        rw [MvPowerSeries.monomial_mul_monomial, one_mul], mul_pow, ← map_pow, LaurentPolynomial.T_pow,
      MvPowerSeries.X_pow_eq, map_mul]
    have h2 : -(((m * e a + b.sum fun s m => m * e s : ℕ)) : ℤ) =
        (m : ℤ) * -(e a : ℤ) + -((b.sum fun s m => m * e s : ℕ) : ℤ) := by push_cast; ring
    rw [h2, LaurentPolynomial.T_add]
    ring

theorem weightedRees_C_monomial_mul_T_mem {n : ℤ} (b : ι →₀ ℕ)
    (hb : -n ≤ ((b.sum fun s m => m * e s : ℕ) : ℤ)) :
    C (MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1) * T n ∈
      weightedReesRing κ υ e := by
  have hT : (T 1 : LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) ∈ weightedReesRing κ υ e :=
    Algebra.subset_adjoin (Or.inl rfl)
  have hY : ∀ s, (C (MvPowerSeries.X (Sum.inl s)) * T (-(e s : ℤ)) :
      LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) ∈ weightedReesRing κ υ e :=
    fun s => Algebra.subset_adjoin (Or.inr ⟨s, rfl⟩)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = n + ((b.sum fun s m => m * e s : ℕ) : ℤ) :=
    ⟨(n + ((b.sum fun s m => m * e s : ℕ) : ℤ)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have key : C (MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1) * T n =
      (T 1) ^ k * (b.prod fun s m => (C (MvPowerSeries.X (Sum.inl s)) * T (-(e s : ℤ)) :
        LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) ^ m) := by
    rw [weightedRees_prod_gen, LaurentPolynomial.T_pow, mul_one, hk, mul_left_comm, ← T_add]
    congr 2
    ring
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hT _)
    (Subalgebra.prod_mem _ fun s _ => Subalgebra.pow_mem _ (hY s) _)

theorem weightedRees_C_mul_T_mem {n : ℤ} {g : MvPowerSeries (ι ⊕ υ) κ}
    (hg : g ∈ weightedReesWeightIdeal κ υ e (-n)) : C g * T n ∈ weightedReesRing κ υ e := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact weightedRees_C_monomial_mul_T_mem b hb
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, mul_assoc, LaurentPolynomial.C_eq_algebraMap]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) hx

theorem weightedRees_eq_sum (f : LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) :
    f = f.coeff.sum fun n r => C r * T n := by
  conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff f, ← Finsupp.sum_single f.coeff]
  rw [AddMonoidAlgebra.ofCoeff_finsuppSum]
  simp only [AddMonoidAlgebra.ofCoeff_single, LaurentPolynomial.single_eq_C_mul_T]

variable (κ υ e) in

def weightedReesSubstVars : ι ⊕ υ → MvPowerSeries (Option (ι ⊕ υ)) κ :=
  Sum.elim (fun s => (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ) ^ e s *
      MvPowerSeries.X (some (Sum.inl s)))
    (fun t => MvPowerSeries.X (some (Sum.inr t)))

theorem weightedReesSubstVars_hasSubst [Finite ι] [Finite υ] :
    MvPowerSeries.HasSubst (weightedReesSubstVars κ υ e) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun x => by
    cases x <;> simp [weightedReesSubstVars]

variable (e) in

def weightedReesWt (c : ι ⊕ υ →₀ ℕ) : ℕ := c.sum fun x m => m * Sum.elim e (fun _ => 0) x

theorem weightedReesWt_add (c d : ι ⊕ υ →₀ ℕ) :
    weightedReesWt e (c + d) = weightedReesWt e c + weightedReesWt e d :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem weightedReesWt_single (x : ι ⊕ υ) (m : ℕ) :
    weightedReesWt e (Finsupp.single x m) = m * Sum.elim e (fun _ => 0) x :=
  Finsupp.sum_single_index (zero_mul _)

theorem weightedRees_optionElim_add (c d : ι ⊕ υ →₀ ℕ) (a b : ℕ) :
    (c + d).optionElim (a + b) = c.optionElim a + d.optionElim b := by
  ext o; cases o <;> simp

theorem weightedRees_optionElim_inj {c d : ι ⊕ υ →₀ ℕ} {a b : ℕ} :
    c.optionElim a = d.optionElim b ↔ c = d ∧ a = b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg Finsupp.some h
      rwa [Finsupp.some_optionElim, Finsupp.some_optionElim] at this
    · have := DFunLike.congr_fun h none
      rwa [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_none] at this
  · rintro ⟨rfl, rfl⟩; rfl

theorem weightedReesSubstVars_eq (x : ι ⊕ υ) :
    weightedReesSubstVars κ υ e x =
      MvPowerSeries.monomial ((Finsupp.single x 1).optionElim (Sum.elim e (fun _ => 0) x)) 1 := by
  cases x with
  | inl s =>
    have h : (Finsupp.single (Sum.inl s) 1 : ι ⊕ υ →₀ ℕ).optionElim (e s) =
        Finsupp.single none (e s) + Finsupp.single (some (Sum.inl s)) 1 := by
      ext o
      cases o with
      | none => simp
      | some x => simp [Finsupp.single_apply_left (Option.some_injective _)]
    simp only [weightedReesSubstVars, Sum.elim_inl]
    rw [h, MvPowerSeries.X_pow_eq, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
  | inr t =>
    have h : (Finsupp.single (Sum.inr t) 1 : ι ⊕ υ →₀ ℕ).optionElim 0 =
        Finsupp.single (some (Sum.inr t)) 1 := by
      ext o
      cases o with
      | none => simp
      | some x => simp [Finsupp.single_apply_left (Option.some_injective _)]
    simp only [weightedReesSubstVars, Sum.elim_inr]
    rw [h]
    rfl

theorem weightedRees_prod_substVars (c : ι ⊕ υ →₀ ℕ) :
    (c.prod fun x m => weightedReesSubstVars κ υ e x ^ m) =
      MvPowerSeries.monomial (c.optionElim (weightedReesWt e c)) 1 := by
  induction c using Finsupp.induction with
  | zero => simp [weightedReesWt]
  | single_add a m c ha hm ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), ih,
      Finsupp.prod_single_index (by simp), weightedReesSubstVars_eq, MvPowerSeries.monomial_pow,
      one_pow, MvPowerSeries.monomial_mul_monomial, one_mul, weightedReesWt_add,
      weightedRees_optionElim_add, weightedReesWt_single]
    refine congrArg (fun d => (MvPowerSeries.monomial d (1 : κ) :
      MvPowerSeries (Option (ι ⊕ υ)) κ)) ?_
    congr 1
    ext o
    cases o with
    | none => simp
    | some x => by_cases h : a = x <;> simp [h]

theorem weightedRees_coeff_subst [Finite ι] [Finite υ] (g : MvPowerSeries (ι ⊕ υ) κ)
    (c : ι ⊕ υ →₀ ℕ) (a : ℕ) :
    MvPowerSeries.coeff (c.optionElim a) (MvPowerSeries.subst (weightedReesSubstVars κ υ e) g) =
      if a = weightedReesWt e c then MvPowerSeries.coeff c g else 0 := by
  classical
  rw [MvPowerSeries.coeff_subst weightedReesSubstVars_hasSubst]
  simp_rw [weightedRees_prod_substVars, MvPowerSeries.coeff_monomial, weightedRees_optionElim_inj]
  split_ifs with ha
  · rw [finsum_eq_single _ c]
    · simp [ha]
    · intro d hd
      simp [Ne.symm hd]
  · refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rw [if_neg, smul_zero]
    rintro ⟨rfl, h⟩
    exact ha h

variable (κ ι υ) in

abbrev WeightedReesLoc := Localization.Away (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ)

theorem weightedRees_isUnit_X :
    IsUnit (algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ)
      (Localization.Away (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ))
        (MvPowerSeries.X none)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem weightedRees_algebraMap_injective :
    Function.Injective (algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ)
      (Localization.Away (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ))) :=
  IsLocalization.injective (M := Submonoid.powers (MvPowerSeries.X none)) _
    (Submonoid.powers_le.mpr MvPowerSeries.X_mem_nonzeroDivisors)

variable (κ υ e) in

def weightedReesGens : Option (ι ⊕ υ) → weightedReesRing κ υ e :=
  fun o => Option.elim o (weightedReesT κ υ e) (Sum.elim (weightedReesY κ υ e) (weightedReesU κ υ e))

variable (κ υ e) in

def weightedReesAlpha : MvPolynomial (Option (ι ⊕ υ)) κ →+* weightedReesRing κ υ e :=
  MvPolynomial.eval₂Hom ((algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e)).comp
    (algebraMap κ (MvPowerSeries (ι ⊕ υ) κ))) (weightedReesGens κ υ e)

theorem weightedReesAlpha_X (o : Option (ι ⊕ υ)) :
    weightedReesAlpha κ υ e (MvPolynomial.X o) = weightedReesGens κ υ e o :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem weightedReesAlpha_C (c : κ) :
    weightedReesAlpha κ υ e (MvPolynomial.C c) =
      algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) (MvPowerSeries.C c) := by
  rw [weightedReesAlpha, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

theorem weightedReesGens_mem (o : Option (ι ⊕ υ)) :
    weightedReesGens κ υ e o ∈ weightedReesIdeal κ υ e := by
  apply Ideal.subset_span
  rcases o with _ | (s | t)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨s, rfl⟩
  · exact Or.inl (Or.inl ⟨t, rfl⟩)

theorem weightedRees_algebraMap_X_inl (s : ι) :
    algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) (MvPowerSeries.X (Sum.inl s)) =
      weightedReesT κ υ e ^ e s * weightedReesY κ υ e s := by
  apply Subtype.ext
  simp only [Subalgebra.coe_algebraMap, SubmonoidClass.coe_pow, Subalgebra.coe_mul, weightedReesT,
    weightedReesY]
  rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.T_pow, mul_left_comm, ← T_add]
  simp

theorem weightedRees_algebraMap_X_mem (x : ι ⊕ υ) :
    algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) (MvPowerSeries.X x) ∈
      weightedReesIdeal κ υ e := by
  rcases x with s | t
  · rw [weightedRees_algebraMap_X_inl]
    exact Ideal.mul_mem_left _ _ (weightedReesGens_mem (some (Sum.inl s)))
  · exact weightedReesGens_mem (some (Sum.inr t))

theorem weightedRees_exp_inl (b : ι →₀ ℕ) (n : υ →₀ ℕ) (s : ι) :
    (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n : ι ⊕ υ →₀ ℕ) (Sum.inl s) = b s := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]

theorem weightedRees_exp_inr (b : ι →₀ ℕ) (n : υ →₀ ℕ) (t : υ) :
    (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n : ι ⊕ υ →₀ ℕ) (Sum.inr t) = n t := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]

theorem weightedReesWt_exp (b : ι →₀ ℕ) (n : υ →₀ ℕ) :
    weightedReesWt e (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n) =
      b.sum fun s m => m * e s := by
  rw [weightedReesWt_add, weightedReesWt, weightedReesWt,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp

theorem weightedReesWt_mapDomain_inr (n : υ →₀ ℕ) :
    weightedReesWt e (Finsupp.mapDomain (Sum.inr : υ → ι ⊕ υ) n) = 0 := by
  rw [weightedReesWt, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp

variable (κ ι υ) in

def weightedReesEps : MvPowerSeries (Option (ι ⊕ υ)) κ →+* MvPowerSeries (ι ⊕ υ) κ :=
  (PowerSeries.constantCoeff : PowerSeries (MvPowerSeries (ι ⊕ υ) κ) →+* MvPowerSeries (ι ⊕ υ) κ).comp
    (MvPowerSeries.optionEquivLeft (ι ⊕ υ) κ).toRingEquiv.toRingHom

theorem weightedReesEps_coeff (w : MvPowerSeries (Option (ι ⊕ υ)) κ) (c : ι ⊕ υ →₀ ℕ) :
    MvPowerSeries.coeff c (weightedReesEps κ ι υ w) = MvPowerSeries.coeff (c.optionElim 0) w := by
  rw [weightedReesEps, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact MvPowerSeries.coeff_coeff_optionEquivLeft _ _ _

theorem weightedReesEps_X_none :
    weightedReesEps κ ι υ (MvPowerSeries.X none) = 0 := by
  rw [weightedReesEps, RingHom.comp_apply]
  simp [MvPowerSeries.optionEquivLeft_X_none]

theorem weightedReesEps_X_some (x : ι ⊕ υ) :
    weightedReesEps κ ι υ (MvPowerSeries.X (some x)) = MvPowerSeries.X x := by
  rw [weightedReesEps, RingHom.comp_apply]
  simp [MvPowerSeries.optionEquivLeft_X_some]

theorem weightedRees_factorPow_evalₐ {C : Type*} [CommRing C] (L : Ideal C) {a b : ℕ} (hle : a ≤ b)
    (x : AdicCompletion L C) :
    Ideal.Quotient.factorPow L hle (AdicCompletion.evalₐ L b x) = AdicCompletion.evalₐ L a x := by
  obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective L C x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk]
  exact AdicCompletion.Ideal.mk_eq_mk (hmn := hle) (r := y)

theorem weightedRees_adicCompletion_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (K : Ideal B) (φ : ∀ n : ℕ, A ⧸ I ^ n ≃+* B ⧸ K ^ n)
    (hφ : ∀ {a b : ℕ} (hle : a ≤ b) (x : A ⧸ I ^ b),
      φ a (Ideal.Quotient.factorPow I hle x) = Ideal.Quotient.factorPow K hle (φ b x)) :
    ∃ E : AdicCompletion I A ≃+* AdicCompletion K B,
      ∀ n x, AdicCompletion.evalₐ K n (E x) = φ n (AdicCompletion.evalₐ I n x) := by
  let F : AdicCompletion I A →+* AdicCompletion K B :=
    AdicCompletion.liftRingHom K
      (fun n => (φ n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom)
      (fun {a b} hle => RingHom.ext fun x => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        rw [← hφ hle, weightedRees_factorPow_evalₐ])
  let G : AdicCompletion K B →+* AdicCompletion I A :=
    AdicCompletion.liftRingHom I
      (fun n => (φ n).symm.toRingHom.comp (AdicCompletion.evalₐ K n).toRingHom)
      (fun {a b} hle => RingHom.ext fun x => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        apply (φ a).injective
        rw [hφ hle, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
          weightedRees_factorPow_evalₐ])
  have hF : ∀ n x, AdicCompletion.evalₐ K n (F x) = φ n (AdicCompletion.evalₐ I n x) :=
    fun n x => AdicCompletion.evalₐ_liftRingHom _ _ _ n x
  have hG : ∀ n y, AdicCompletion.evalₐ I n (G y) = (φ n).symm (AdicCompletion.evalₐ K n y) :=
    fun n y => AdicCompletion.evalₐ_liftRingHom _ _ _ n y
  let E : AdicCompletion I A ≃+* AdicCompletion K B :=
    { toFun := F
      invFun := G
      left_inv := fun x => AdicCompletion.ext_evalₐ fun n => by
        rw [hG, hF, RingEquiv.symm_apply_apply]
      right_inv := fun y => AdicCompletion.ext_evalₐ fun n => by
        rw [hF, hG, RingEquiv.apply_symm_apply]
      map_mul' := map_mul F
      map_add' := map_add F }
  exact ⟨E, hF⟩

end WeightedReesMembershipFacts

theorem mem_weightedReesRing_iff (f : LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) :
    f ∈ weightedReesRing κ υ e ↔ ∀ n : ℤ, f.coeff n ∈ Ideal.span
      {g | ∃ b : ι →₀ ℕ, -n ≤ ((b.sum fun s m => m * e s : ℕ) : ℤ) ∧
        g = MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1} := by
  constructor
  · intro hf
    exact weightedReesRing_le_coeffSubalgebra hf
  · intro hf
    rw [weightedRees_eq_sum f]
    exact Subalgebra.sum_mem _ fun n _ => weightedRees_C_mul_T_mem (hf n)

variable [Finite ι] [Finite υ]

theorem weightedReesRing_isNoetherianRing : IsNoetherianRing (weightedReesRing κ υ e) := by
  have hfin : (weightedReesGenerators κ υ e).Finite :=
    (Set.finite_singleton _).union (Set.finite_range _)
  have : Algebra.FiniteType (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩
  exact Algebra.FiniteType.isNoetherianRing (MvPowerSeries (ι ⊕ υ) κ) _

section WeightedReesQuotientFacts

variable {υ}

variable (κ υ e) in

def weightedReesLaurentMap : LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ) →+*
    Localization.Away (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ) :=
  LaurentPolynomial.eval₂ ((algebraMap _ _).comp
    (MvPowerSeries.substAlgHom (weightedReesSubstVars_hasSubst (κ := κ) (υ := υ) (e := e))).toRingHom)
    weightedRees_isUnit_X.unit

theorem weightedReesLaurentMap_C (g : MvPowerSeries (ι ⊕ υ) κ) :
    weightedReesLaurentMap κ υ e (C g) =
      algebraMap _ _ (MvPowerSeries.subst (weightedReesSubstVars κ υ e) g) := by
  rw [weightedReesLaurentMap, LaurentPolynomial.eval₂_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPowerSeries.substAlgHom_apply]

theorem weightedReesLaurentMap_T :
    weightedReesLaurentMap κ υ e (T 1) =
      algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ) (WeightedReesLoc κ ι υ) (MvPowerSeries.X none) := by
  rw [weightedReesLaurentMap, LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]

theorem weightedReesLaurentMap_C_mul_T_neg (g : MvPowerSeries (ι ⊕ υ) κ) (i : ℕ) :
    algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ) (WeightedReesLoc κ ι υ)
        ((MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ) ^ i) *
      weightedReesLaurentMap κ υ e (C g * T (-(i : ℤ))) =
      algebraMap _ _ (MvPowerSeries.subst (weightedReesSubstVars κ υ e) g) := by
  rw [map_mul, weightedReesLaurentMap_C, weightedReesLaurentMap, LaurentPolynomial.eval₂_T,
    zpow_neg, zpow_natCast, map_pow]
  have hu : (algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ) (WeightedReesLoc κ ι υ)
      (MvPowerSeries.X none)) ^ i =
      ((weightedRees_isUnit_X.unit ^ i : (WeightedReesLoc κ ι υ)ˣ) : WeightedReesLoc κ ι υ) := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [hu, mul_left_comm, Units.mul_inv, mul_one]

theorem weightedReesLaurentMap_gen (s : ι) :
    weightedReesLaurentMap κ υ e (C (MvPowerSeries.X (Sum.inl s)) * T (-(e s : ℤ))) =
      algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ) (WeightedReesLoc κ ι υ)
        (MvPowerSeries.X (some (Sum.inl s))) := by
  refine ((weightedRees_isUnit_X (κ := κ) (ι := ι) (υ := υ)).pow (e s)).mul_left_cancel ?_
  rw [← map_pow, weightedReesLaurentMap_C_mul_T_neg,
    MvPowerSeries.subst_X weightedReesSubstVars_hasSubst, ← map_mul]
  rfl

theorem weightedReesLaurentMap_mem (r : weightedReesRing κ υ e) :
    weightedReesLaurentMap κ υ e r ∈ (algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ)
      (Localization.Away (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ))).range := by
  obtain ⟨f, hf⟩ := r
  show weightedReesLaurentMap κ υ e f ∈ _
  have hf' : f ∈ Algebra.adjoin _ (weightedReesGenerators κ υ e) := hf
  clear hf
  induction hf' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨_, weightedReesLaurentMap_T.symm⟩
    · exact ⟨_, (weightedReesLaurentMap_gen s).symm⟩
  | algebraMap g =>
    rw [← LaurentPolynomial.C_eq_algebraMap]
    exact ⟨_, (weightedReesLaurentMap_C g).symm⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

variable (κ υ e) in

def weightedReesPhi : weightedReesRing κ υ e →+* MvPowerSeries (Option (ι ⊕ υ)) κ :=
  (RingEquiv.ofBijective (algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ)
      (Localization.Away (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ))).rangeRestrict
      ⟨fun _ _ h => weightedRees_algebraMap_injective (congrArg Subtype.val h),
        RingHom.rangeRestrict_surjective _⟩).symm.toRingHom.comp
    (((weightedReesLaurentMap κ υ e).comp (weightedReesRing κ υ e).val.toRingHom).codRestrict _
      weightedReesLaurentMap_mem)

theorem weightedReesPhi_spec (r : weightedReesRing κ υ e) :
    algebraMap _ (Localization.Away (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ))
      (weightedReesPhi κ υ e r) = weightedReesLaurentMap κ υ e r := by
  have h := (RingEquiv.ofBijective (algebraMap (MvPowerSeries (Option (ι ⊕ υ)) κ)
      (Localization.Away (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ))).rangeRestrict
      ⟨fun _ _ h => weightedRees_algebraMap_injective (congrArg Subtype.val h),
        RingHom.rangeRestrict_surjective _⟩).apply_symm_apply
    ⟨weightedReesLaurentMap κ υ e r, weightedReesLaurentMap_mem r⟩
  exact congrArg Subtype.val h

theorem weightedReesPhi_eq_iff (r : weightedReesRing κ υ e) (w : MvPowerSeries (Option (ι ⊕ υ)) κ) :
    weightedReesPhi κ υ e r = w ↔ weightedReesLaurentMap κ υ e r = algebraMap _ _ w := by
  rw [← weightedReesPhi_spec]
  exact weightedRees_algebraMap_injective.eq_iff.symm

theorem weightedReesPhi_algebraMap (g : MvPowerSeries (ι ⊕ υ) κ) :
    weightedReesPhi κ υ e (algebraMap _ _ g) = MvPowerSeries.subst (weightedReesSubstVars κ υ e) g := by
  rw [weightedReesPhi_eq_iff, Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap,
    weightedReesLaurentMap_C]

theorem weightedReesPhi_T : weightedReesPhi κ υ e (weightedReesT κ υ e) = MvPowerSeries.X none := by
  rw [weightedReesPhi_eq_iff]
  exact weightedReesLaurentMap_T

theorem weightedReesPhi_Y (s : ι) :
    weightedReesPhi κ υ e (weightedReesY κ υ e s) = MvPowerSeries.X (some (Sum.inl s)) := by
  rw [weightedReesPhi_eq_iff]
  exact weightedReesLaurentMap_gen s

theorem weightedReesPhi_U (t : υ) :
    weightedReesPhi κ υ e (weightedReesU κ υ e t) = MvPowerSeries.X (some (Sum.inr t)) := by
  rw [weightedReesU, weightedReesPhi_algebraMap, MvPowerSeries.subst_X weightedReesSubstVars_hasSubst]
  rfl

theorem weightedReesPhi_gens (o : Option (ι ⊕ υ)) :
    weightedReesPhi κ υ e (weightedReesGens κ υ e o) = MvPowerSeries.X o := by
  rcases o with _ | (s | t)
  · exact weightedReesPhi_T
  · exact weightedReesPhi_Y s
  · exact weightedReesPhi_U t

theorem weightedReesPhi_alpha (p : MvPolynomial (Option (ι ⊕ υ)) κ) :
    weightedReesPhi κ υ e (weightedReesAlpha κ υ e p) = (p : MvPowerSeries (Option (ι ⊕ υ)) κ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [weightedReesAlpha_C, weightedReesPhi_algebraMap, MvPowerSeries.subst_C, MvPolynomial.coe_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p o hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.coe_mul, MvPolynomial.coe_X, weightedReesAlpha_X,
      weightedReesPhi_gens]

theorem weightedReesAlpha_pow_le (n : ℕ) :
    MvPolynomial.idealOfVars (Option (ι ⊕ υ)) κ ^ n ≤
      (weightedReesIdeal κ υ e ^ n).comap (weightedReesAlpha κ υ e) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ n
  rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
  rw [weightedReesAlpha_X]
  exact weightedReesGens_mem o

theorem weightedReesPhi_constantCoeff {r : weightedReesRing κ υ e} (hr : r ∈ weightedReesIdeal κ υ e) :
    MvPowerSeries.constantCoeff (weightedReesPhi κ υ e r) = 0 := by
  have h : weightedReesIdeal κ υ e ≤
      RingHom.ker ((MvPowerSeries.constantCoeff).comp (weightedReesPhi κ υ e)) := by
    rw [weightedReesIdeal, Ideal.span_le]
    rintro _ ((⟨t, rfl⟩ | rfl) | ⟨s, rfl⟩)
    · simp [weightedReesPhi_U]
    · simp [weightedReesPhi_T]
    · simp [weightedReesPhi_Y]
  exact h hr

theorem weightedReesPhi_order {n : ℕ} {r : weightedReesRing κ υ e}
    (hr : r ∈ weightedReesIdeal κ υ e ^ n) : (n : ℕ∞) ≤ (weightedReesPhi κ υ e r).order := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [map_mul]
      refine le_trans ?_ MvPowerSeries.le_order_mul
      have h1 : (1 : ℕ∞) ≤ (weightedReesPhi κ υ e a).order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (weightedReesPhi_constantCoeff ha)
      have h2 := ih hb
      calc ((n + 1 : ℕ) : ℕ∞) = 1 + (n : ℕ∞) := by push_cast; ring
        _ ≤ _ := add_le_add h1 h2
    · rw [map_add]
      exact le_trans (le_min hx hy) MvPowerSeries.min_order_le_add

theorem weightedRees_algebraMap_mem_pow {n : ℕ} {h : MvPowerSeries (ι ⊕ υ) κ}
    (hh : ∀ c, MvPowerSeries.coeff c h ≠ 0 → n ≤ c.degree) :
    algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) h ∈ weightedReesIdeal κ υ e ^ n := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite υ
  have hU : ∀ b c : ι ⊕ υ →₀ ℕ, b ∈ {b : ι ⊕ υ →₀ ℕ | n ≤ b.degree} → b ≤ c →
      c ∈ {b : ι ⊕ υ →₀ ℕ | n ≤ b.degree} := fun b c hb hbc => le_trans hb (Finsupp.degree_mono hbc)
  have hspan := (centreIdeal_mem_span_monomial_iff hU h).2 hh
  refine (Ideal.span_le.2 ?_ : _ ≤ (weightedReesIdeal κ υ e ^ n).comap
    (algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e))) hspan
  rintro _ ⟨b, hb, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, Ideal.mem_comap, ← centreIdeal_prod_X_pow, map_prod]
  refine Ideal.pow_le_pow_right hb ?_
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.prod_mem_prod fun x _ => ?_
  rw [map_pow]
  exact Ideal.pow_mem_pow (weightedRees_algebraMap_X_mem x) _

variable (e) in

def weightedReesPolySubst : MvPolynomial (ι ⊕ υ) κ →+* MvPolynomial (Option (ι ⊕ υ)) κ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim
    (fun s => MvPolynomial.X none ^ e s * MvPolynomial.X (some (Sum.inl s)))
    (fun t => MvPolynomial.X (some (Sum.inr t))))

theorem weightedReesAlpha_polySubst_X (x : ι ⊕ υ) :
    weightedReesAlpha κ υ e (weightedReesPolySubst e (MvPolynomial.X x)) =
      algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) (MvPowerSeries.X x) := by
  rw [weightedReesPolySubst, MvPolynomial.eval₂Hom_X']
  rcases x with s | t
  · rw [Sum.elim_inl, map_mul, map_pow, weightedReesAlpha_X, weightedReesAlpha_X,
      weightedRees_algebraMap_X_inl]
    rfl
  · rw [Sum.elim_inr, weightedReesAlpha_X]
    rfl

theorem weightedReesAlpha_polySubst (p : MvPolynomial (ι ⊕ υ) κ) :
    weightedReesAlpha κ υ e (weightedReesPolySubst e p) =
      algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [weightedReesPolySubst, MvPolynomial.eval₂Hom_C, weightedReesAlpha_C, MvPolynomial.coe_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.coe_add, map_add]
  | mul_X p x hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.coe_mul, map_mul, MvPolynomial.coe_X,
      weightedReesAlpha_polySubst_X]

theorem weightedRees_exists_alpha_sub_mem (n : ℕ) (r : weightedReesRing κ υ e) :
    ∃ q, r - weightedReesAlpha κ υ e q ∈ weightedReesIdeal κ υ e ^ n := by
  obtain ⟨f, hf⟩ := r
  change f ∈ Algebra.adjoin _ (weightedReesGenerators κ υ e) at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨MvPolynomial.X none, ?_⟩
      rw [weightedReesAlpha_X]
      convert zero_mem (weightedReesIdeal κ υ e ^ n)
      exact sub_self _
    · refine ⟨MvPolynomial.X (some (Sum.inl s)), ?_⟩
      rw [weightedReesAlpha_X]
      convert zero_mem (weightedReesIdeal κ υ e ^ n)
      exact sub_self _
  | algebraMap g =>
    refine ⟨weightedReesPolySubst e (MvPowerSeries.truncTotal n g), ?_⟩
    rw [weightedReesAlpha_polySubst]
    have h := weightedRees_algebraMap_mem_pow (κ := κ) (e := e) (n := n)
      (h := g - (MvPowerSeries.truncTotal n g : MvPowerSeries (ι ⊕ υ) κ)) (fun c hc => by
        by_contra hlt
        rw [not_le] at hlt
        apply hc
        rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hlt, sub_self])
    rw [map_sub] at h
    exact h
  | add x y hx hy ihx ihy =>
    obtain ⟨q1, h1⟩ := ihx
    obtain ⟨q2, h2⟩ := ihy
    refine ⟨q1 + q2, ?_⟩
    have e1 : (⟨x + y, add_mem hx hy⟩ : weightedReesRing κ υ e) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e1, map_add, show ∀ a b c d : weightedReesRing κ υ e, a + b - (c + d) = (a - c) + (b - d)
      from fun _ _ _ _ => by ring]
    exact add_mem h1 h2
  | mul x y hx hy ihx ihy =>
    obtain ⟨q1, h1⟩ := ihx
    obtain ⟨q2, h2⟩ := ihy
    refine ⟨q1 * q2, ?_⟩
    have e1 : (⟨x * y, mul_mem hx hy⟩ : weightedReesRing κ υ e) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e1, map_mul, show ∀ a b c d : weightedReesRing κ υ e, a * b - c * d = (a - c) * b + c * (b - d)
      from fun _ _ _ _ => by ring]
    exact add_mem (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h2)

theorem weightedRees_mem_pow_of_coeff {n : ℕ} (r : weightedReesRing κ υ e)
    (hr : ∀ d : Option (ι ⊕ υ) →₀ ℕ, d.degree < n →
      MvPowerSeries.coeff d (weightedReesPhi κ υ e r) = 0) :
    r ∈ weightedReesIdeal κ υ e ^ n := by
  obtain ⟨q, hq⟩ := weightedRees_exists_alpha_sub_mem n r
  have hq' := weightedReesPhi_order hq
  have hmem : q ∈ MvPolynomial.idealOfVars (Option (ι ⊕ υ)) κ ^ n := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    have h1 := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) hq')
    rw [map_sub, weightedReesPhi_alpha, map_sub, hr d hd, zero_sub, neg_eq_zero,
      MvPolynomial.coeff_coe] at h1
    exact h1
  have := weightedReesAlpha_pow_le (κ := κ) (υ := υ) (e := e) n hmem
  rw [Ideal.mem_comap] at this
  simpa using add_mem hq this

variable (κ υ e) in

def weightedReesGamma :
    weightedReesRing κ υ e ⧸ Ideal.span {weightedReesT κ υ e} →+* MvPowerSeries (ι ⊕ υ) κ :=
  Ideal.Quotient.lift _ ((weightedReesEps κ ι υ).comp (weightedReesPhi κ υ e)) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, map_mul, weightedReesPhi_T, map_mul, weightedReesEps_X_none, mul_zero])

theorem weightedReesGamma_mk (r : weightedReesRing κ υ e) :
    weightedReesGamma κ υ e (Ideal.Quotient.mk _ r) = weightedReesEps κ ι υ (weightedReesPhi κ υ e r) :=
  rfl

variable (κ υ e) in

def weightedReesBeta :
    MvPolynomial ι (MvPowerSeries υ κ) →+* weightedReesRing κ υ e ⧸ Ideal.span {weightedReesT κ υ e} :=
  MvPolynomial.eval₂Hom ((Ideal.Quotient.mk _).comp
    ((algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e)).comp
      (MvPowerSeries.rename (R := κ) (⇑(Function.Embedding.inr : υ ↪ ι ⊕ υ))).toRingHom))
    (fun s => Ideal.Quotient.mk _ (weightedReesY κ υ e s))

theorem weightedRees_eps_subst_rename (c : MvPowerSeries υ κ) :
    weightedReesEps κ ι υ (MvPowerSeries.subst (weightedReesSubstVars κ υ e)
      (MvPowerSeries.rename (⇑(Function.Embedding.inr : υ ↪ ι ⊕ υ)) c)) =
      MvPowerSeries.rename (⇑(Function.Embedding.inr : υ ↪ ι ⊕ υ)) c := by
  ext d
  rw [weightedReesEps_coeff, weightedRees_coeff_subst]
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain (⇑(Function.Embedding.inr : υ ↪ ι ⊕ υ)))
  · obtain ⟨n, rfl⟩ := hd
    rw [if_pos]
    exact (weightedReesWt_mapDomain_inr n).symm
  · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hd]
    split_ifs <;> rfl

theorem weightedReesTheta_C (c : MvPowerSeries υ κ) :
    weightedReesGamma κ υ e (weightedReesBeta κ υ e (MvPolynomial.C c)) =
      MvPowerSeries.rename (⇑(Function.Embedding.inr : υ ↪ ι ⊕ υ)) c := by
  rw [weightedReesBeta, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
    weightedReesGamma_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, weightedReesPhi_algebraMap,
    weightedRees_eps_subst_rename]

theorem weightedReesTheta_X (s : ι) :
    weightedReesGamma κ υ e (weightedReesBeta κ υ e (MvPolynomial.X s)) =
      MvPowerSeries.X (Sum.inl s) := by
  rw [weightedReesBeta, MvPolynomial.eval₂Hom_X', weightedReesGamma_mk, weightedReesPhi_Y,
    weightedReesEps_X_some]

theorem weightedRees_exp_sub_single (b : ι →₀ ℕ) (n : υ →₀ ℕ) (s : ι) :
    Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n - Finsupp.single (Sum.inl s) 1 =
      Finsupp.mapDomain Sum.inl (b - Finsupp.single s 1) + Finsupp.mapDomain Sum.inr n := by
  classical
  ext x
  rcases x with s' | t
  · rw [Finsupp.tsub_apply, weightedRees_exp_inl, weightedRees_exp_inl, Finsupp.tsub_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : s = s'
    · subst h; simp
    · simp [h]
  · rw [Finsupp.tsub_apply, weightedRees_exp_inr, weightedRees_exp_inr,
      Finsupp.single_eq_of_ne (by simp), tsub_zero]

theorem weightedReesTheta_coeff (p : MvPolynomial ι (MvPowerSeries υ κ)) (b : ι →₀ ℕ)
    (n : υ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n)
      (weightedReesGamma κ υ e (weightedReesBeta κ υ e p)) =
      MvPowerSeries.coeff n (MvPolynomial.coeff b p) := by
  classical
  induction p using MvPolynomial.induction_on generalizing b with
  | C c =>
    rw [weightedReesTheta_C, MvPolynomial.coeff_C]
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl, Finsupp.mapDomain_zero, zero_add, show (Finsupp.mapDomain Sum.inr n : ι ⊕ υ →₀ ℕ) =
        Finsupp.embDomain (Function.Embedding.inr : υ ↪ ι ⊕ υ) n from
          (Finsupp.embDomain_eq_mapDomain (Function.Embedding.inr : υ ↪ ι ⊕ υ) n).symm]
      exact MvPowerSeries.coeff_embDomain_rename _ _ _
    · rw [if_neg (Ne.symm hb), map_zero, MvPowerSeries.coeff_rename_eq_zero]
      rintro ⟨m, hm⟩
      apply hb
      ext s
      have := DFunLike.congr_fun hm (Sum.inl s)
      rw [weightedRees_exp_inl, Function.Embedding.coeFn_mk] at this
      rw [← this, Finsupp.zero_apply]
      exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  | add p q hp hq =>
    rw [(weightedReesBeta κ υ e).map_add, (weightedReesGamma κ υ e).map_add, LinearMap.map_add, hp, hq,
      MvPolynomial.coeff_add_apply, LinearMap.map_add]
  | mul_X p s hp =>
    rw [(weightedReesBeta κ υ e).map_mul, (weightedReesGamma κ υ e).map_mul, weightedReesTheta_X,
      MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial,
      MvPolynomial.coeff_mul_X', mul_one]
    by_cases hs : s ∈ b.support
    · rw [if_pos hs, if_pos, weightedRees_exp_sub_single, hp]
      rw [Finsupp.single_le_iff, weightedRees_exp_inl]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
    · rw [if_neg hs, if_neg, map_zero]
      rw [Finsupp.single_le_iff, weightedRees_exp_inl]
      rw [Finsupp.mem_support_iff, not_not] at hs
      omega

theorem weightedReesBeta_injective : Function.Injective (weightedReesBeta κ υ e) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro p hp
  ext b n
  rw [← weightedReesTheta_coeff (e := e), hp, map_zero, map_zero, MvPolynomial.coeff_zero_apply, map_zero]

theorem weightedRees_algebraMap_mem_span_T (he : ∀ s, 0 < e s) {h : MvPowerSeries (ι ⊕ υ) κ}
    (hh : ∀ c, MvPowerSeries.coeff c h ≠ 0 → ∃ s, c (Sum.inl s) ≠ 0) :
    algebraMap _ (weightedReesRing κ υ e) h ∈ Ideal.span {weightedReesT κ υ e} := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite υ
  have hU : ∀ b c : ι ⊕ υ →₀ ℕ, b ∈ {b : ι ⊕ υ →₀ ℕ | ∃ s, b (Sum.inl s) ≠ 0} → b ≤ c →
      c ∈ {b : ι ⊕ υ →₀ ℕ | ∃ s, b (Sum.inl s) ≠ 0} := by
    rintro b c ⟨s, hs⟩ hbc
    exact ⟨s, fun h0 => hs (Nat.eq_zero_of_le_zero (h0 ▸ hbc (Sum.inl s)))⟩
  have hspan := (centreIdeal_mem_span_monomial_iff hU h).2 hh
  refine (Ideal.span_le.2 ?_ : _ ≤ (Ideal.span {weightedReesT κ υ e}).comap
    (algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e))) hspan
  rintro _ ⟨b, ⟨s, hs⟩, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, Ideal.mem_comap]
  have hle : Finsupp.single (Sum.inl s) 1 ≤ b :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
  have hmon : (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries (ι ⊕ υ) κ) =
      MvPowerSeries.X (Sum.inl s) * MvPowerSeries.monomial (b - Finsupp.single (Sum.inl s) 1) 1 := by
    rw [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  rw [hmon, map_mul, weightedRees_algebraMap_X_inl]
  obtain ⟨k, hk⟩ : ∃ k, e s = k + 1 := ⟨e s - 1, by have := he s; omega⟩
  rw [hk, pow_succ', mul_assoc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem weightedReesBeta_surjective (he : ∀ s, 0 < e s) :
    Function.Surjective (weightedReesBeta κ υ e) := by
  intro y
  obtain ⟨⟨f, hf⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
  change f ∈ Algebra.adjoin _ (weightedReesGenerators κ υ e) at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    · exact ⟨MvPolynomial.X s, MvPolynomial.eval₂Hom_X' _ _ _⟩
  | algebraMap g =>
    refine ⟨MvPolynomial.C (MvPowerSeries.killCompl (Function.Embedding.inr : υ ↪ ι ⊕ υ) g), ?_⟩
    rw [weightedReesBeta, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
      Ideal.Quotient.eq]
    have : (⟨algebraMap _ _ g, Subalgebra.algebraMap_mem _ g⟩ : weightedReesRing κ υ e) =
        algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) g := rfl
    rw [this, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← map_sub]
    apply weightedRees_algebraMap_mem_span_T he
    intro c hc
    by_contra hall
    push Not at hall
    apply hc
    have hcn : c = Finsupp.mapDomain (⇑(Function.Embedding.inr : υ ↪ ι ⊕ υ))
        (Finsupp.comapDomain Sum.inr c Sum.inr_injective.injOn) := by
      ext x
      rcases x with s | t
      · rw [hall s]
        exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).symm
      · show c (Sum.inr t) = (Finsupp.mapDomain Sum.inr
          (Finsupp.comapDomain Sum.inr c Sum.inr_injective.injOn)) (Sum.inr t)
        rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.comapDomain_apply]
    rw [map_sub, hcn, ← Finsupp.embDomain_eq_mapDomain, MvPowerSeries.coeff_embDomain_rename,
      MvPowerSeries.coeff_killCompl, sub_self]
  | add x y hx hy ihx ihy =>
    obtain ⟨p, hp⟩ := ihx
    obtain ⟨q, hq⟩ := ihy
    exact ⟨p + q, by rw [RingHom.map_add, hp, hq]; rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨p, hp⟩ := ihx
    obtain ⟨q, hq⟩ := ihy
    exact ⟨p * q, by rw [map_mul, hp, hq]; rfl⟩

theorem weightedReesBeta_bijective (he : ∀ s, 0 < e s) :
    Function.Bijective (weightedReesBeta κ υ e) :=
  ⟨weightedReesBeta_injective, weightedReesBeta_surjective he⟩

theorem weightedReesPhi_coeff_of_eq {i : ℕ} {g : MvPowerSeries (ι ⊕ υ) κ}
    {x : weightedReesRing κ υ e}
    (hx : (x : LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) = C g * T (-(i : ℤ)))
    (c : ι ⊕ υ →₀ ℕ) :
    MvPowerSeries.coeff (c.optionElim 0) (weightedReesPhi κ υ e x) =
      if i = weightedReesWt e c then MvPowerSeries.coeff c g else 0 := by
  have h1 : (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ) ^ i *
      weightedReesPhi κ υ e x = MvPowerSeries.subst (weightedReesSubstVars κ υ e) g := by
    apply weightedRees_algebraMap_injective
    rw [map_mul, weightedReesPhi_spec, hx, weightedReesLaurentMap_C_mul_T_neg]
  have hle : Finsupp.single none i ≤ c.optionElim i := by
    rw [Finsupp.single_le_iff]
    simp
  have hexp : c.optionElim i - Finsupp.single none i = c.optionElim 0 := by
    ext o
    cases o <;> simp
  rw [← weightedRees_coeff_subst, ← h1, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
    if_pos hle, one_mul, hexp]

end WeightedReesQuotientFacts

theorem weightedReesT_span_isPrime (he : ∀ s, 0 < e s) :
    (Ideal.span {weightedReesT κ υ e}).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  have : IsDomain (MvPowerSeries υ κ) := NoZeroDivisors.to_isDomain _
  exact MulEquiv.isDomain (MvPolynomial ι (MvPowerSeries υ κ))
    (RingEquiv.ofBijective _ (weightedReesBeta_bijective (κ := κ) (υ := υ) (e := e) he)).symm.toMulEquiv

theorem weightedRees_quotient_T_equiv (he : ∀ s, 0 < e s) :
    ∃ φ : (weightedReesRing κ υ e ⧸ Ideal.span {weightedReesT κ υ e}) ≃+*
        MvPolynomial ι (MvPowerSeries υ κ),
      (∀ s, φ (Ideal.Quotient.mk _ (weightedReesY κ υ e s)) = MvPolynomial.X s) ∧
      ∀ (i : ℕ) (g : MvPowerSeries (ι ⊕ υ) κ) (x : weightedReesRing κ υ e),
        (x : LaurentPolynomial (MvPowerSeries (ι ⊕ υ) κ)) = C g * T (-(i : ℤ)) →
        ∀ b : ι →₀ ℕ, MvPolynomial.coeff b (φ (Ideal.Quotient.mk _ x)) =
          if (b.sum fun s m => m * e s) = i then
            ((fun n : υ →₀ ℕ => MvPowerSeries.coeff
              (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n) g) : MvPowerSeries υ κ)
          else 0 := by
  refine ⟨(RingEquiv.ofBijective _ (weightedReesBeta_bijective (κ := κ) (υ := υ) (e := e) he)).symm, fun s => ?_,
    fun i g x hx b => ?_⟩
  · rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, weightedReesBeta,
      MvPolynomial.eval₂Hom_X']
  · have hp : weightedReesBeta κ υ e ((RingEquiv.ofBijective _ (weightedReesBeta_bijective (κ := κ) (υ := υ) (e := e) he)).symm
        (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x :=
      (RingEquiv.ofBijective _ (weightedReesBeta_bijective (κ := κ) (υ := υ) (e := e) he)).apply_symm_apply _
    ext n
    rw [← weightedReesTheta_coeff (e := e), hp, weightedReesGamma_mk, weightedReesEps_coeff,
      weightedReesPhi_coeff_of_eq hx, weightedReesWt_exp]
    by_cases hb : (b.sum fun s m => m * e s) = i
    · rw [if_pos hb.symm, if_pos hb]
      rfl
    · rw [if_neg (Ne.symm hb), if_neg hb]
      rfl

section WeightedReesCompletionFacts

variable {υ}

theorem weightedReesAlpha_comap_pow_le (n : ℕ) :
    (weightedReesIdeal κ υ e ^ n).comap (weightedReesAlpha κ υ e) ≤
      MvPolynomial.idealOfVars (Option (ι ⊕ υ)) κ ^ n := by
  intro q hq
  rw [Ideal.mem_comap] at hq
  have h := weightedReesPhi_order hq
  rw [weightedReesPhi_alpha] at h
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  intro d hd
  rw [← MvPolynomial.coeff_coe]
  exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) h)

variable (κ υ e) in

def weightedReesQuotEquiv (n : ℕ) :
    MvPolynomial (Option (ι ⊕ υ)) κ ⧸ MvPolynomial.idealOfVars (Option (ι ⊕ υ)) κ ^ n ≃+*
      weightedReesRing κ υ e ⧸ weightedReesIdeal κ υ e ^ n :=
  RingEquiv.ofBijective (Ideal.quotientMap _ (weightedReesAlpha κ υ e) (weightedReesAlpha_pow_le n))
    ⟨Ideal.quotientMap_injective' (weightedReesAlpha_comap_pow_le n), by
      intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨q, hq⟩ := weightedRees_exists_alpha_sub_mem (e := e) n r
      refine ⟨Ideal.Quotient.mk _ q, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
      rw [← neg_mem_iff, neg_sub]
      exact hq⟩

theorem weightedReesQuotEquiv_mk (n : ℕ) (q : MvPolynomial (Option (ι ⊕ υ)) κ) :
    weightedReesQuotEquiv κ υ e n (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (weightedReesAlpha κ υ e q) := by
  rfl

theorem weightedRees_adicCompletion_equiv_phi :
    ∃ φ : AdicCompletion (weightedReesIdeal κ υ e) (weightedReesRing κ υ e) ≃+*
        MvPowerSeries (Option (ι ⊕ υ)) κ,
      ∀ r, φ (AdicCompletion.of _ _ r) = weightedReesPhi κ υ e r := by
  obtain ⟨E, hE⟩ := weightedRees_adicCompletion_ringEquiv
    (MvPolynomial.idealOfVars (Option (ι ⊕ υ)) κ) (weightedReesIdeal κ υ e)
    (weightedReesQuotEquiv κ υ e) (fun {a b} hle x => by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [weightedReesQuotEquiv_mk])
  refine ⟨E.symm.trans (MvPowerSeries.toAdicCompletionAlgEquiv (Option (ι ⊕ υ)) κ).symm.toRingEquiv,
    fun r => ?_⟩
  rw [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_eq, RingEquiv.symm_apply_eq]
  refine AdicCompletion.ext_evalₐ fun n => ?_
  have key : AdicCompletion.evalₐ (MvPolynomial.idealOfVars (Option (ι ⊕ υ)) κ) n
      (MvPowerSeries.toAdicCompletion (Option (ι ⊕ υ)) κ (weightedReesPhi κ υ e r)) =
      Ideal.Quotient.mk _ (MvPowerSeries.truncTotal n (weightedReesPhi κ υ e r)) :=
    AdicCompletion.evalₐ_liftAlgHom _ _ (fun h ↦ AlgHom.ext fun _ ↦ by
      simpa [Ideal.Quotient.mk_eq_mk_iff_sub_mem] using
        MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars h (le_refl _) _) _ _
  rw [hE, AdicCompletion.evalₐ_of, MvPowerSeries.toAdicCompletionAlgEquiv_apply, key,
    weightedReesQuotEquiv_mk, Ideal.Quotient.eq]
  apply weightedRees_mem_pow_of_coeff
  intro d hd
  rw [map_sub, weightedReesPhi_alpha, map_sub, MvPolynomial.coeff_coe,
    MvPowerSeries.coeff_truncTotal _ hd, sub_self]

end WeightedReesCompletionFacts

theorem weightedRees_adicCompletion_equiv (he : ∀ s, 0 < e s) :
    ∃ φ : AdicCompletion (weightedReesIdeal κ υ e) (weightedReesRing κ υ e) ≃+*
        MvPowerSeries (Option (ι ⊕ υ)) κ,
      φ (AdicCompletion.of _ _ (weightedReesT κ υ e)) = MvPowerSeries.X none ∧
      (∀ s, φ (AdicCompletion.of _ _ (weightedReesY κ υ e s)) = MvPowerSeries.X (some (Sum.inl s))) ∧
      (∀ t, φ (AdicCompletion.of _ _ (weightedReesU κ υ e t)) = MvPowerSeries.X (some (Sum.inr t))) ∧
      ∀ g : MvPowerSeries (ι ⊕ υ) κ,
        φ (AdicCompletion.of _ _ (algebraMap (MvPowerSeries (ι ⊕ υ) κ) (weightedReesRing κ υ e) g)) =
          MvPowerSeries.subst (Sum.elim
            (fun s => (MvPowerSeries.X none : MvPowerSeries (Option (ι ⊕ υ)) κ) ^ e s *
              MvPowerSeries.X (some (Sum.inl s)))
            (fun t => MvPowerSeries.X (some (Sum.inr t)))) g := by
  have _ := he
  obtain ⟨φ, hφ⟩ := weightedRees_adicCompletion_equiv_phi (κ := κ) (υ := υ) (e := e)
  refine ⟨φ, ?_, fun s => ?_, fun t => ?_, fun g => ?_⟩
  · rw [hφ, weightedReesPhi_T]
  · rw [hφ, weightedReesPhi_Y]
  · rw [hφ, weightedReesPhi_U]
  · rw [hφ, weightedReesPhi_algebraMap]
    rfl

end LargeCharacteristic

end
