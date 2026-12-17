import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.WeierstrassDivision
universe u

open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
namespace SubstSeries.MaximalIdeals

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {F₁ : Subfield Ω}

open Classical in
noncomputable def reindexCoeff {a : ℕ} (P : (Fin a →₀ ℕ) → Prop) (σ : (Fin a →₀ ℕ) → (Fin a →₀ ℕ))
    (f : MvPowerSeries (Fin a) Ω) : MvPowerSeries (Fin a) Ω :=
  fun m => if P m then coeff (σ m) f else 0

open Classical in
lemma coeff_reindexCoeff {a : ℕ} (P : (Fin a →₀ ℕ) → Prop) (σ : (Fin a →₀ ℕ) → (Fin a →₀ ℕ))
    (f : MvPowerSeries (Fin a) Ω) (m : Fin a →₀ ℕ) :
    coeff m (reindexCoeff P σ f) = if P m then coeff (σ m) f else 0 := rfl

lemma memIntegralSubstSeries_reindexCoeff {a : ℕ} (P : (Fin a →₀ ℕ) → Prop) (σ : (Fin a →₀ ℕ) → (Fin a →₀ ℕ))
    {f : MvPowerSeries (Fin a) Ω} (hf : MemIntegralSubstSeries F₁ f) : MemIntegralSubstSeries F₁ (reindexCoeff P σ f) := by
  classical
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  let e : (Fin k ⊕ Fin a →₀ ℕ) ≃ (Fin k →₀ ℕ) × (Fin a →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp
  let G' : MvPowerSeries (Fin k ⊕ Fin a) F₁ :=
    fun x => if P (e x).2 then coeff (e.symm ((e x).1, σ (e x).2)) G else 0
  refine ⟨k, y, G', hy, ?_⟩
  have hG' : ∀ n m, coeff (e.symm (n, m)) G' = if P m then coeff (e.symm (n, σ m)) G else 0 := by
    intro n m
    show (if P (e (e.symm (n, m))).2 then coeff (e.symm ((e (e.symm (n, m))).1, σ (e (e.symm (n, m))).2)) G
      else 0) = _
    simp only [Equiv.apply_symm_apply]
  ext m
  rw [coeff_reindexCoeff]
  show _ = ∑' n : Fin k →₀ ℕ, ((coeff (e.symm (n, m)) G' : F₁) : Ω) * ∏ i, y i ^ n i
  simp_rw [hG']
  split_ifs with hP
  · rfl
  · simp

lemma norm_coeff_le_one_of_memIntegralSubstSeries (hF : IsCoefficientField F₁) {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemIntegralSubstSeries F₁ f)
    (m : Fin a →₀ ℕ) : ‖coeff m f‖ ≤ 1 := by
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  exact WeierstrassDivision.norm_coeff_substPoint_le_one hF y hy G m

lemma memSubstSeries_of_memIntegralSubstSeries {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemIntegralSubstSeries F₁ f) : MemSubstSeries F₁ f :=
  ⟨1, f, hf, (one_smul _ _).symm⟩

lemma memIntegralSubstSeries_one (hC : ContainsConstantsAndVariables F₁) (a : ℕ) : MemIntegralSubstSeries F₁ (1 : MvPowerSeries (Fin a) Ω) := by
  simpa using (hC a).1 1 (by simp)

lemma memSubstSeries_C (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (c : Ω) : MemSubstSeries F₁ (C c : MvPowerSeries (Fin a) Ω) :=
  ⟨c, 1, memIntegralSubstSeries_one hC a, by rw [smul_eq_C_mul, mul_one]⟩

lemma eval_smul {a : ℕ} (c : Ω) (f : MvPowerSeries (Fin a) Ω) (z : Fin a → Ω) : eval (c • f) z = c * eval f z := by
  unfold eval
  simp_rw [coeff_smul, mul_assoc]
  exact tsum_mul_left

lemma eq_C_constantCoeff_of_fin_zero (g : MvPowerSeries (Fin 0) Ω) : g = C (constantCoeff g) := by
  classical
  ext n
  have : n = 0 := Subsingleton.elim _ _
  subst this
  simp [coeff_C]

lemma exists_mul_eq_one_of_norm_constantCoeff_eq_one (hF : IsCoefficientField F₁) (hC : ContainsConstantsAndVariables F₁) (hDiv : WeierstrassDivisionExists F₁) {a : ℕ}
    {u : MvPowerSeries (Fin a) Ω} (hu : MemIntegralSubstSeries F₁ u) (h1 : ‖constantCoeff u‖ = 1) :
    ∃ q, MemIntegralSubstSeries F₁ q ∧ q * u = 1 := by
  rcases a with _ | n
  · have hne : constantCoeff u ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨C (constantCoeff u)⁻¹, (hC 0).1 _ (by rw [norm_inv, h1, inv_one]), ?_⟩
    have hu0 := eq_C_constantCoeff_of_fin_zero u
    rw [show C (constantCoeff u)⁻¹ * u = C (constantCoeff u)⁻¹ * C (constantCoeff u) by rw [← hu0],
      ← map_mul, inv_mul_cancel₀ hne, map_one]
  · have hb : ∀ m, ‖coeff m u‖ ≤ 1 := norm_coeff_le_one_of_memIntegralSubstSeries hF hu
    let H : MvPowerSeries (Fin (n + 1)) F₁ := fun m =>
      ⟨Classical.choose (hF.2 (coeff m u) (hb m)), (Classical.choose_spec (hF.2 (coeff m u) (hb m))).1⟩
    have hred : ReducesTo F₁ u H := fun m => by
      rw [WeierstrassDivision.coeff_mapCoeffField]; exact (Classical.choose_spec (hF.2 (coeff m u) (hb m))).2
    have hreg : IsRegularInLastVar H 0 := by
      refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      rw [Finsupp.single_zero]
      intro h0
      have := hred 0
      rw [WeierstrassDivision.coeff_mapCoeffField, h0, coeff_zero_eq_constantCoeff_apply] at this
      simp [h1] at this
    obtain ⟨q, r, hq, -, hdeg, heq⟩ := hDiv n u 1 H 0 hu (memIntegralSubstSeries_one hC _) hred hreg
    have hr0 : r = 0 := by ext m; exact hdeg m (Nat.zero_le _)
    exact ⟨q, hq, by rw [heq, hr0, add_zero]⟩

noncomputable def constantsRingHom (hC : ContainsConstantsAndVariables F₁) (hS : SubstSeriesIsSubring F₁) (a : ℕ) : Ω →+* substSeries F₁ hS a :=
  (C : Ω →+* MvPowerSeries (Fin a) Ω).codRestrict (substSeries F₁ hS a) (fun c => memSubstSeries_C hC c)

lemma coe_constantsRingHom (hC : ContainsConstantsAndVariables F₁) (hS : SubstSeriesIsSubring F₁) (a : ℕ) (c : Ω) :
    ((constantsRingHom hC hS a c : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) = C c := rfl

noncomputable def evalRingHom (hEv : EvalSummableRingHom F₁) (hS : SubstSeriesIsSubring F₁) {a : ℕ} (z : Fin a → Ω) (hz : z ∈ OpenUnitPolydisc a) :
    substSeries F₁ hS a →+* Ω where
  toFun f := eval (f : MvPowerSeries (Fin a) Ω) z
  map_one' := (hEv a z hz).2.1
  map_mul' f g := ((hEv a z hz).2.2.1 f g f.2 g.2).2
  map_zero' := by simp [eval]
  map_add' f g := ((hEv a z hz).2.2.1 f g f.2 g.2).1

lemma eq_zero_of_hasDimension_of_isMaximal (hC : ContainsConstantsAndVariables F₁) (hLin : LinearSubstPreserves F₁) (hS : SubstSeriesIsSubring F₁) {a : ℕ}
    (m : Ideal (substSeries F₁ hS a)) [hm : m.IsMaximal] {d : ℕ} (hd : HasDimension hS m d) : d = 0 := by
  classical
  obtain ⟨h, A, hA, hinj, s, hgen⟩ := hd
  by_contra hd0
  let φ : MvPowerSeries (Fin d) Ω →ₐ[Ω] MvPowerSeries (Fin a) Ω := (linearSubst (A.map (↑))).comp (embedFirstVars h)
  letI : Field (substSeries F₁ hS a ⧸ m) := Ideal.Quotient.field m
  let T : Subring (substSeries F₁ hS a ⧸ m) :=
  { carrier := {k | ∃ (y : substSeries F₁ hS a) (g : MvPowerSeries (Fin d) Ω), MemSubstSeries F₁ g ∧
        (y : MvPowerSeries (Fin a) Ω) = φ g ∧ Ideal.Quotient.mk m y = k}
    mul_mem' := by
      rintro _ _ ⟨y1, g1, hg1, hy1, rfl⟩ ⟨y2, g2, hg2, hy2, rfl⟩
      exact ⟨y1 * y2, g1 * g2, ((hS d).2.2.2.1 _ _ hg1 hg2).2, by simp [hy1, hy2], by simp⟩
    one_mem' := ⟨1, 1, (hS d).2.1, by simp, by simp⟩
    add_mem' := by
      rintro _ _ ⟨y1, g1, hg1, hy1, rfl⟩ ⟨y2, g2, hg2, hy2, rfl⟩
      exact ⟨y1 + y2, g1 + g2, ((hS d).2.2.2.1 _ _ hg1 hg2).1, by simp [hy1, hy2], by simp⟩
    zero_mem' := ⟨0, 0, (hS d).2.2.1, by simp, by simp⟩
    neg_mem' := by
      rintro _ ⟨y, g, hg, hy, rfl⟩
      exact ⟨-y, -g, (hS d).2.2.2.2 _ hg, by simp [hy], by simp⟩ }
  have hspan : Submodule.span T ((Ideal.Quotient.mk m) '' (s : Set (substSeries F₁ hS a))) = ⊤ := by
    rw [eq_top_iff]
    rintro k -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective k
    obtain ⟨c, y, hc, hy, hmem⟩ := hgen f
    have hk : Ideal.Quotient.mk m f =
        ∑ x ∈ s, Ideal.Quotient.mk m (y x) * Ideal.Quotient.mk m x := by
      simp_rw [← map_mul, ← map_sum]
      exact Ideal.Quotient.eq.mpr hmem
    rw [hk]
    refine Submodule.sum_mem _ (fun x hx => ?_)
    have hT : Ideal.Quotient.mk m (y x) ∈ T := ⟨y x, c x, hc x, hy x, rfl⟩
    have : Ideal.Quotient.mk m (y x) * Ideal.Quotient.mk m x =
        (⟨_, hT⟩ : T) • Ideal.Quotient.mk m x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  haveI : Module.Finite T (substSeries F₁ hS a ⧸ m) :=
    ⟨⟨s.image (Ideal.Quotient.mk m), by rw [Finset.coe_image, hspan]⟩⟩
  haveI : Algebra.IsIntegral T (substSeries F₁ hS a ⧸ m) := Algebra.IsIntegral.of_finite _ _
  have hTf : IsField T :=
    isField_of_isIntegral_of_isField (fun x y hxy => Subtype.ext hxy) (Field.toIsField _)
  have hd' : 0 < d := Nat.pos_of_ne_zero hd0
  let i0 : Fin d := ⟨0, hd'⟩
  have hX : MemSubstSeries F₁ (X i0 : MvPowerSeries (Fin d) Ω) := memSubstSeries_of_memIntegralSubstSeries ((hC d).2.2 i0)
  have hφX : MemSubstSeries F₁ (φ (X i0)) := by
    have hi : (embedFirstVars h (X i0) : MvPowerSeries (Fin a) Ω) = X (Fin.castLE h i0) := substAlgHom_X _ i0
    have : φ (X i0) = linearSubst (A.map (↑)) (X (Fin.castLE h i0)) := by
      rw [← hi, AlgHom.comp_apply]
    rw [this]
    exact (hLin a A hA _).1 (memSubstSeries_of_memIntegralSubstSeries ((hC a).2.2 _))
  let y0 : substSeries F₁ hS a := ⟨φ (X i0), hφX⟩
  have ht0 : Ideal.Quotient.mk m y0 ∈ T := ⟨y0, X i0, hX, rfl, rfl⟩
  have hne : (⟨_, ht0⟩ : T) ≠ 0 := by
    intro h0
    have h0' : Ideal.Quotient.mk m y0 = 0 := congrArg Subtype.val h0
    have hy0 : y0 ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp h0'
    have h1 := congrArg (coeff (Finsupp.single i0 1)) (hinj (X i0) hX y0 rfl hy0)
    simp [coeff_X] at h1
  obtain ⟨t, ht⟩ := hTf.mul_inv_cancel hne
  obtain ⟨y1, g1, hg1, hy1, hk⟩ := t.2
  have ht' : Ideal.Quotient.mk m y0 * Ideal.Quotient.mk m y1 = 1 := by
    rw [hk]; exact congrArg Subtype.val ht
  have hmem : y0 * y1 - 1 ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ht', sub_self]
  have hg : MemSubstSeries F₁ (X i0 * g1 - 1 : MvPowerSeries (Fin d) Ω) := by
    rw [sub_eq_add_neg]
    exact ((hS d).2.2.2.1 _ _ ((hS d).2.2.2.1 _ _ hX hg1).2 ((hS d).2.2.2.2 _ (hS d).2.1)).1
  have hval : ((y0 * y1 - 1 : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) = φ (X i0 * g1 - 1) := by
    rw [map_sub, map_mul, map_one, ← hy1]; rfl
  have h2 := hinj (X i0 * g1 - 1) hg (y0 * y1 - 1) hval hmem
  have h3 := congrArg constantCoeff h2
  simp at h3

lemma exists_ringHom_ker_eq_of_hasDimension_zero [IsAlgClosed Ω] (hC : ContainsConstantsAndVariables F₁) (hS : SubstSeriesIsSubring F₁) {a : ℕ}
    (m : Ideal (substSeries F₁ hS a)) [hm : m.IsMaximal] (hd : HasDimension hS m 0) :
    ∃ ψ : substSeries F₁ hS a →+* Ω, (∀ c, ψ (constantsRingHom hC hS a c) = c) ∧ ∀ f, f ∈ m ↔ ψ f = 0 := by
  classical
  obtain ⟨h, A, hA, hinj, s, hgen⟩ := hd
  letI : Field (substSeries F₁ hS a ⧸ m) := Ideal.Quotient.field m
  let j : Ω →+* substSeries F₁ hS a ⧸ m := (Ideal.Quotient.mk m).comp (constantsRingHom hC hS a)
  letI : Algebra Ω (substSeries F₁ hS a ⧸ m) := j.toAlgebra
  have e1 : ∀ {b : ℕ} (c : Ω), (algebraMap Ω (MvPowerSeries (Fin b) Ω) c) = C c := fun c => by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hφ : ∀ g : MvPowerSeries (Fin 0) Ω, linearSubst (A.map (↑)) (embedFirstVars h g) = C (constantCoeff g) := by
    intro g
    have hg := eq_C_constantCoeff_of_fin_zero g
    set c := constantCoeff g
    rw [hg, ← e1, AlgHom.commutes, AlgHom.commutes, e1]
  have hspan : Submodule.span Ω ((Ideal.Quotient.mk m) '' (s : Set (substSeries F₁ hS a))) = ⊤ := by
    rw [eq_top_iff]
    rintro k -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective k
    obtain ⟨c, y, hc, hy, hmem⟩ := hgen f
    have hyx : ∀ x, y x = constantsRingHom hC hS a (constantCoeff (c x)) := fun x => Subtype.ext (by rw [hy x, hφ]; rfl)
    have hk : Ideal.Quotient.mk m f = ∑ x ∈ s, (constantCoeff (c x)) • Ideal.Quotient.mk m x := by
      rw [Ideal.Quotient.eq.mpr hmem, map_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_mul, hyx, Algebra.smul_def]
      rfl
    rw [hk]
    exact Submodule.sum_mem _ (fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩))
  haveI : Module.Finite Ω (substSeries F₁ hS a ⧸ m) :=
    ⟨⟨s.image (Ideal.Quotient.mk m), by rw [Finset.coe_image, hspan]⟩⟩
  haveI : Algebra.IsIntegral Ω (substSeries F₁ hS a ⧸ m) := Algebra.IsIntegral.of_finite _ _
  have hbij : Function.Bijective (algebraMap Ω (substSeries F₁ hS a ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := RingEquiv.ofBijective (algebraMap Ω (substSeries F₁ hS a ⧸ m)) hbij
  refine ⟨(e.symm : (substSeries F₁ hS a ⧸ m) →+* Ω).comp (Ideal.Quotient.mk m), fun c => ?_, fun f => ?_⟩
  · exact e.symm_apply_apply c
  · rw [RingHom.comp_apply, ← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h0; rw [h0]; exact map_zero _
    · intro h0
      have := congrArg e h0
      simpa using this

def FirstVarsExponentZero {a : ℕ} (j : ℕ) (m : Fin a →₀ ℕ) : Prop := ∀ i : Fin a, i.val < j → m i = 0

lemma reindexCoeff_firstVarsExponentZero_zero {a : ℕ} (g : MvPowerSeries (Fin a) Ω) : reindexCoeff (FirstVarsExponentZero 0) id g = g := by
  ext m
  rw [coeff_reindexCoeff, if_pos (show FirstVarsExponentZero 0 m from fun i hi => absurd hi (Nat.not_lt_zero _))]
  rfl

lemma reindexCoeff_firstVarsExponentZero_all_eq_C {a : ℕ} (g : MvPowerSeries (Fin a) Ω) : reindexCoeff (FirstVarsExponentZero a) id g = C (constantCoeff g) := by
  classical
  ext m
  rw [coeff_reindexCoeff, coeff_C]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos (show FirstVarsExponentZero a (0 : Fin a →₀ ℕ) from fun i _ => rfl), if_pos rfl, id, coeff_zero_eq_constantCoeff_apply]
  · have hP : ¬ FirstVarsExponentZero a m := fun hP => hm (Finsupp.ext fun i => hP i i.2)
    rw [if_neg hP, if_neg hm]

lemma reindexCoeff_firstVarsExponentZero_eq_add_X_mul {a : ℕ} (g : MvPowerSeries (Fin a) Ω) (j : ℕ) (hj : j < a) :
    reindexCoeff (FirstVarsExponentZero j) id g = reindexCoeff (FirstVarsExponentZero (j + 1)) id g + X ⟨j, hj⟩ *
      reindexCoeff (fun _ => True) (fun m => m + Finsupp.single ⟨j, hj⟩ 1) (reindexCoeff (FirstVarsExponentZero j) id g) := by
  classical
  ext m
  rw [map_add, X_def, coeff_monomial_mul]
  simp only [coeff_reindexCoeff, id, one_mul, if_true]
  by_cases hm : m ⟨j, hj⟩ = 0
  · have hle : ¬ Finsupp.single (⟨j, hj⟩ : Fin a) 1 ≤ m := by
      rw [Finsupp.single_le_iff, hm]; omega
    have hP : FirstVarsExponentZero (j + 1) m ↔ FirstVarsExponentZero j m := by
      constructor
      · intro hP i hi; exact hP i (by omega)
      · intro hP i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact hP i hi
        · have : i = ⟨j, hj⟩ := Fin.ext hi
          rw [this]; exact hm
    rw [if_neg hle, add_zero]
    by_cases hPj : FirstVarsExponentZero j m
    · rw [if_pos hPj, if_pos (hP.2 hPj)]
    · rw [if_neg hPj, if_neg (fun h => hPj (hP.1 h))]
  · have hle : Finsupp.single (⟨j, hj⟩ : Fin a) 1 ≤ m := by
      rw [Finsupp.single_le_iff]; omega
    have hP : ¬ FirstVarsExponentZero (j + 1) m := fun hP => hm (hP ⟨j, hj⟩ (by simp))
    rw [if_pos hle, if_neg hP, zero_add, tsub_add_cancel_of_le hle]

lemma exists_point_mem_iff_eval_eq_zero_of_isMaximal [IsAlgClosed Ω] (hF : IsCoefficientField F₁) (hS : SubstSeriesIsSubring F₁) (hB : SubstSeriesBaseProperties F₁)
    (hFO : PrimeHasDimensionExists hS) {a : ℕ} (m : Ideal (substSeries F₁ hS a)) (hm : m.IsMaximal) :
    ∃ z ∈ OpenUnitPolydisc a, ∀ f : substSeries F₁ hS a, f ∈ m ↔ eval (f : MvPowerSeries (Fin a) Ω) z = 0 := by
  classical
  obtain ⟨hC, -, hEv, hLip, -, hDiv, -, -, hLin⟩ := hB
  obtain ⟨d, hd⟩ := hFO a m hm.isPrime
  have hd0 : d = 0 := eq_zero_of_hasDimension_of_isMaximal hC hLin hS m hd
  subst hd0
  obtain ⟨ψ, hψC, hψm⟩ := exists_ringHom_ker_eq_of_hasDimension_zero hC hS m hd
  have hSo := (hS a).1
  let Xs : Fin a → substSeries F₁ hS a := fun k => ⟨X k, memSubstSeries_of_memIntegralSubstSeries ((hC a).2.2 k)⟩
  let z : Fin a → Ω := fun k => ψ (Xs k)
  have key : ∀ (h : substSeries F₁ hS a), MemIntegralSubstSeries F₁ (h : MvPowerSeries (Fin a) Ω) → ∀ w : Ω, ‖w‖ ≤ 1 →
      ‖w * constantCoeff (h : MvPowerSeries (Fin a) Ω)‖ < 1 → w * ψ h ≠ 1 := by
    intro h hh w hw hlt heq
    let u : substSeries F₁ hS a := 1 - constantsRingHom hC hS a w * h
    have huo : MemIntegralSubstSeries F₁ (u : MvPowerSeries (Fin a) Ω) := by
      show MemIntegralSubstSeries F₁ (1 - C w * (h : MvPowerSeries (Fin a) Ω))
      rw [sub_eq_add_neg]
      exact (hSo.2.2.1 _ _ hSo.1 (hSo.2.2.2 _ (hSo.2.2.1 _ _ ((hC a).1 w hw) hh).2)).1
    have hu1 : ‖constantCoeff (u : MvPowerSeries (Fin a) Ω)‖ = 1 := by
      show ‖constantCoeff (1 - C w * (h : MvPowerSeries (Fin a) Ω))‖ = 1
      rw [map_sub, map_one, map_mul, constantCoeff_C, sub_eq_add_neg]
      have hx : ‖-(w * constantCoeff (h : MvPowerSeries (Fin a) Ω))‖ < ‖(1 : Ω)‖ := by
        rw [norm_neg, norm_one]; exact hlt
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne', max_eq_left hx.le, norm_one]
    obtain ⟨q, hq, hqu⟩ := exists_mul_eq_one_of_norm_constantCoeff_eq_one hF hC hDiv huo hu1
    have hψu : ψ u = 0 := by
      simp only [u, map_sub, map_mul, map_one, hψC, heq, sub_self]
    have h1 : ψ (⟨q, memSubstSeries_of_memIntegralSubstSeries hq⟩ * u) = 1 := by
      rw [show (⟨q, memSubstSeries_of_memIntegralSubstSeries hq⟩ * u : substSeries F₁ hS a) = 1 from Subtype.ext hqu, map_one]
    rw [map_mul, hψu, mul_zero] at h1
    exact zero_ne_one h1
  have hz : ∀ k, ‖z k‖ < 1 := by
    intro k
    by_contra hk
    push_neg at hk
    have hz0 : z k ≠ 0 := by intro h0; rw [h0, norm_zero] at hk; linarith
    refine key (Xs k) ((hC a).2.2 k) (z k)⁻¹ ?_ ?_ (inv_mul_cancel₀ hz0)
    · rw [norm_inv]; exact inv_le_one_of_one_le₀ hk
    · show ‖(z k)⁻¹ * constantCoeff (X k : MvPowerSeries (Fin a) Ω)‖ < 1
      simp
  have hψb : ∀ h : substSeries F₁ hS a, MemIntegralSubstSeries F₁ (h : MvPowerSeries (Fin a) Ω) → ‖ψ h‖ ≤ 1 := by
    intro h hh
    by_contra hc
    push_neg at hc
    have hc0 : ψ h ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; linarith
    refine key h hh (ψ h)⁻¹ ?_ ?_ (inv_mul_cancel₀ hc0)
    · rw [norm_inv]; exact inv_le_one_of_one_le₀ hc.le
    · rw [norm_mul, norm_inv]
      have hb : ‖constantCoeff (h : MvPowerSeries (Fin a) Ω)‖ ≤ 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]; exact norm_coeff_le_one_of_memIntegralSubstSeries hF hh 0
      calc ‖ψ h‖⁻¹ * ‖constantCoeff (h : MvPowerSeries (Fin a) Ω)‖ ≤ ‖ψ h‖⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (norm_nonneg _))
        _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hc
  have hzD : z ∈ OpenUnitPolydisc a := hz
  let E := evalRingHom hEv hS z hzD
  have hEX : ∀ k, E (Xs k) = z k := fun k => (hEv a z hzD).2.2.2.2 k
  have hEC : ∀ c, E (constantsRingHom hC hS a c) = c := fun c => (hEv a z hzD).2.2.2.1 c
  let δ : substSeries F₁ hS a → Ω := fun x => ψ x - E x
  have hδ1 : ∀ x : substSeries F₁ hS a, MemIntegralSubstSeries F₁ (x : MvPowerSeries (Fin a) Ω) → ‖δ x‖ ≤ 1 := by
    intro x hx
    have hEx : ‖E x‖ ≤ 1 := ((hLip a _ hx z hzD).1)
    calc ‖δ x‖ = ‖ψ x + -E x‖ := by show ‖ψ x - E x‖ = _; rw [sub_eq_add_neg]
      _ ≤ max ‖ψ x‖ ‖-E x‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (hψb x hx) (by rw [norm_neg]; exact hEx)
  obtain ⟨r, hr0, hr1, hzr⟩ := WeierstrassDivision.exists_norm_le_lt_one z hz
  let toSS : ∀ g : MvPowerSeries (Fin a) Ω, MemIntegralSubstSeries F₁ g → substSeries F₁ hS a := fun g hg => ⟨g, memSubstSeries_of_memIntegralSubstSeries hg⟩
  have hstep : ∀ n : ℕ, (∀ x : substSeries F₁ hS a, MemIntegralSubstSeries F₁ (x : MvPowerSeries (Fin a) Ω) → ‖δ x‖ ≤ r ^ n) →
      ∀ x : substSeries F₁ hS a, MemIntegralSubstSeries F₁ (x : MvPowerSeries (Fin a) Ω) → ‖δ x‖ ≤ r ^ (n + 1) := by
    intro n ih x hx
    have hU : ∀ j, MemIntegralSubstSeries F₁ (reindexCoeff (FirstVarsExponentZero j) id (x : MvPowerSeries (Fin a) Ω)) := fun j => memIntegralSubstSeries_reindexCoeff _ _ hx
    have claim : ∀ j, j ≤ a → ‖δ x - δ (toSS _ (hU j))‖ ≤ r ^ (n + 1) := by
      intro j
      induction j with
      | zero =>
        intro _
        have : toSS _ (hU 0) = x := Subtype.ext (reindexCoeff_firstVarsExponentZero_zero _)
        rw [this, sub_self, norm_zero]; positivity
      | succ j ihj =>
        intro hj
        have hja : j < a := by omega
        have hS' : MemIntegralSubstSeries F₁ (reindexCoeff (fun _ => True) (fun m => m + Finsupp.single ⟨j, hja⟩ 1)
            (reindexCoeff (FirstVarsExponentZero j) id (x : MvPowerSeries (Fin a) Ω))) := memIntegralSubstSeries_reindexCoeff _ _ (hU j)
        have e : toSS _ (hU j) = toSS _ (hU (j + 1)) + Xs ⟨j, hja⟩ * toSS _ hS' :=
          Subtype.ext (reindexCoeff_firstVarsExponentZero_eq_add_X_mul _ j hja)
        have hδe : δ (toSS _ (hU (j + 1))) = δ (toSS _ (hU j)) - z ⟨j, hja⟩ * δ (toSS _ hS') := by
          have : δ (toSS _ (hU j)) = δ (toSS _ (hU (j + 1))) + z ⟨j, hja⟩ * δ (toSS _ hS') := by
            simp only [δ]
            rw [e, map_add, map_add, map_mul, map_mul, hEX]
            ring
          rw [this]; ring
        rw [hδe, show δ x - (δ (toSS _ (hU j)) - z ⟨j, hja⟩ * δ (toSS _ hS')) =
          (δ x - δ (toSS _ (hU j))) + z ⟨j, hja⟩ * δ (toSS _ hS') by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ihj (by omega)) ?_)
        rw [norm_mul, pow_succ, mul_comm (r ^ n) r]
        exact mul_le_mul (hzr _) (ih _ hS') (norm_nonneg _) hr0
    have htop := claim a le_rfl
    have : toSS _ (hU a) = constantsRingHom hC hS a (constantCoeff (x : MvPowerSeries (Fin a) Ω)) :=
      Subtype.ext (reindexCoeff_firstVarsExponentZero_all_eq_C _)
    rw [this] at htop
    have h0 : δ (constantsRingHom hC hS a (constantCoeff (x : MvPowerSeries (Fin a) Ω))) = 0 := by
      simp only [δ, hψC, hEC, sub_self]
    rwa [h0, sub_zero] at htop
  have hall : ∀ n : ℕ, ∀ x : substSeries F₁ hS a, MemIntegralSubstSeries F₁ (x : MvPowerSeries (Fin a) Ω) → ‖δ x‖ ≤ r ^ n := by
    intro n
    induction n with
    | zero => intro x hx; rw [pow_zero]; exact hδ1 x hx
    | succ n ih => exact hstep n ih
  have hδ0 : ∀ x : substSeries F₁ hS a, MemIntegralSubstSeries F₁ (x : MvPowerSeries (Fin a) Ω) → δ x = 0 := by
    intro x hx
    have : ‖δ x‖ ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) (fun n => hall n x hx)
    exact norm_le_zero_iff.mp this
  refine ⟨z, hzD, fun f => ?_⟩
  obtain ⟨c, g, hg, hfg⟩ := f.2
  have hf : f = constantsRingHom hC hS a c * toSS g hg := Subtype.ext (by rw [hfg, smul_eq_C_mul]; rfl)
  have hψE : ψ f = E f := by
    have := hδ0 (toSS g hg) hg
    rw [hf, map_mul, map_mul, hψC, hEC, sub_eq_zero.mp this]
  rw [hψm, hψE]
  rfl

end SubstSeries.MaximalIdeals

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.MaximalIdeals in
theorem maximalIdealsOfHasDimension_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [IsAlgClosed Ω] {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : MaximalIdealsOfHasDimension F₁ := by
  intro hS hB _ hFO _ a
  refine ⟨fun m hm => exists_point_mem_iff_eval_eq_zero_of_isMaximal hF hS hB hFO m hm, fun z hz => ?_⟩
  obtain ⟨hC, -, hEv, -⟩ := hB
  refine ⟨RingHom.ker (evalRingHom hEv hS z hz), RingHom.ker_isMaximal_of_surjective _ ?_, fun f => RingHom.mem_ker⟩
  intro c
  exact ⟨constantsRingHom hC hS a c, (hEv a z hz).2.2.2.1 c⟩

namespace SubstSeries.MaximalIdeals

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {F₁ : Subfield Ω}

lemma memIntegralSubstSeries_mul (hF : IsCoefficientField F₁) {a : ℕ} {f g : MvPowerSeries (Fin a) Ω} (hf : MemIntegralSubstSeries F₁ f)
    (hg : MemIntegralSubstSeries F₁ g) : MemIntegralSubstSeries F₁ (f * g) := by
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  obtain ⟨k', y', G', hy', rfl⟩ := hg
  let Y : Fin (k + k') → Ω := Fin.append y y'
  have hY : ∀ i, ‖Y i‖ < 1 := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Y, Fin.append_left]; exact hy i
    · simp only [Y, Fin.append_right]; exact hy' i
  refine ⟨k + k', Y, rename (Function.Embedding.sumMap (Fin.castAddEmb k') (Function.Embedding.refl _)) G *
    rename (Function.Embedding.sumMap (Fin.natAddEmb k) (Function.Embedding.refl _)) G', hY, ?_⟩
  have e1 : Y ∘ (Fin.castAddEmb k') = y := funext fun i => by simp [Y]
  have e2 : Y ∘ (Fin.natAddEmb k) = y' := funext fun i => by simp [Y]
  rw [WeierstrassDivision.substPoint_mul hF Y hY, WeierstrassDivision.substPoint_rename hF _ Y hY, WeierstrassDivision.substPoint_rename hF _ Y hY, e1, e2]

lemma hasSubst_linear {a : ℕ} (A : Matrix (Fin a) (Fin a) Ω) :
    HasSubst (fun i => ∑ j, C (A i j) * X j : Fin a → MvPowerSeries (Fin a) Ω) :=
  hasSubst_of_constantCoeff_zero fun i => by simp

lemma linearSubst_eq_subst {a : ℕ} (A : Matrix (Fin a) (Fin a) Ω) (f : MvPowerSeries (Fin a) Ω) :
    linearSubst A f = subst (fun i => ∑ j, C (A i j) * X j) f := by
  rw [linearSubst, substAlgHom_apply]

lemma linearSubst_linearSubst {a : ℕ} (A B : Matrix (Fin a) (Fin a) Ω) (f : MvPowerSeries (Fin a) Ω) :
    linearSubst B (linearSubst A f) = linearSubst (A * B) f := by
  rw [linearSubst_eq_subst, linearSubst_eq_subst, linearSubst_eq_subst, subst_comp_subst_apply (hasSubst_linear A) (hasSubst_linear B)]
  refine congrArg (fun b => subst b f) (funext fun i => ?_)
  rw [← substAlgHom_apply (hasSubst_linear B), map_sum]
  have hC' : ∀ c : Ω, (C c : MvPowerSeries (Fin a) Ω) = algebraMap Ω _ c := fun c => by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [map_mul, substAlgHom_X, hC', AlgHom.commutes]
  simp only [← hC', Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc, ← map_mul]
  exact Finset.sum_comm

lemma linearSubst_one {a : ℕ} (f : MvPowerSeries (Fin a) Ω) : linearSubst (1 : Matrix (Fin a) (Fin a) Ω) f = f := by
  classical
  rw [linearSubst_eq_subst]
  have : (fun i => ∑ j, C ((1 : Matrix (Fin a) (Fin a) Ω) i j) * X j : Fin a → MvPowerSeries (Fin a) Ω) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [this, subst_self]
  rfl

end SubstSeries.MaximalIdeals

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.MaximalIdeals in
theorem integralOfBoundedByOneOfBase_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : IntegralOfBoundedByOneOfBase F₁ := by
  intro hB a f hf hbd
  obtain ⟨hC, -, -, -, hSup, -, -, hPrep, hLin⟩ := hB
  rcases a with _ | n
  · have hz : (fun i : Fin 0 => (0 : Ω)) ∈ OpenUnitPolydisc 0 := fun i => i.elim0
    have hev : eval f (fun i : Fin 0 => (0 : Ω)) = constantCoeff f := by
      unfold eval
      rw [tsum_eq_single 0 (fun b hb => absurd (Subsingleton.elim b 0) hb)]
      simp [coeff_zero_eq_constantCoeff_apply]
    have h1 := hbd _ hz
    rw [hev] at h1
    rw [eq_C_constantCoeff_of_fin_zero f]
    exact (hC 0).1 _ h1
  · by_cases hf0 : f = 0
    · rw [hf0]; simpa using (hC (n + 1)).1 0 (by simp)
    obtain ⟨c, A, H, D, hc, hA, hg, hred, hreg⟩ := hPrep n f hf hf0
    have hH : H ≠ 0 := fun h => hreg.1 (by rw [h]; simp)
    have hc1 : 1 ≤ ‖c‖ := by
      by_contra hlt
      push_neg at hlt
      obtain ⟨z, hz, hz1⟩ := hSup (n + 1) _ H hg hred hH (1 - ‖c‖) (by linarith)
      have hAz : (fun i => ∑ j, ((A i j : F₁) : Ω) * z j) ∈ OpenUnitPolydisc (n + 1) := by
        intro i
        obtain ⟨ρ, hρ0, hρ1, hρ⟩ := SubstSeries.WeierstrassDivision.exists_norm_le_lt_one z hz
        refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun j _ => ?_) hρ1
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (SubstSeries.WeierstrassDivision.norm_le_one_of_isCoefficientField hF _)).trans (hρ j)
      rw [eval_smul, (hLin (n + 1) A hA f).2.2 z hz hf, norm_mul] at hz1
      have h2 := hbd _ hAz
      have h3 : ‖c‖ * ‖eval f fun i => ∑ j, ((A i j : F₁) : Ω) * z j‖ ≤ ‖c‖ :=
        mul_le_of_le_one_right (norm_nonneg _) h2
      have h4 : ‖eval f fun i => ∑ j, ((A i j : F₁) : Ω) * z j‖ =
          ‖eval f fun i => ∑ j, (A.map (↑) : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i j * z j‖ := rfl
      linarith
    have hL : MemIntegralSubstSeries F₁ (linearSubst (A.map (↑)) f) := by
      have : linearSubst (A.map (↑)) f = C c⁻¹ * (c • linearSubst (A.map (↑)) f) := by
        rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rw [this]
      exact memIntegralSubstSeries_mul hF ((hC _).1 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hc1)) hg
    have hA' : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
    have h5 := (hLin (n + 1) A⁻¹ hA' _).2.1 hL
    have hmul : (A.map (↑) : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) * (A⁻¹).map (↑) = 1 := by
      have e : (A * A⁻¹).map (F₁.subtype) = A.map (F₁.subtype) * (A⁻¹).map (F₁.subtype) :=
        Matrix.map_mul
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)] at e
      rw [Matrix.map_one _ (map_zero _) (map_one _)] at e
      exact e.symm
    rwa [linearSubst_linearSubst, hmul, linearSubst_one] at h5

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
namespace SubstSeries.DistinguishedSeries

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.MaximalIdeals

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {F₁ : Subfield Ω}

open Classical in
noncomputable def reindexCoeffs {a b : ℕ} (P : (Fin b →₀ ℕ) → Prop) (σ : (Fin b →₀ ℕ) → (Fin a →₀ ℕ))
    (f : MvPowerSeries (Fin a) Ω) : MvPowerSeries (Fin b) Ω :=
  fun m => if P m then coeff (σ m) f else 0

open Classical in
lemma coeff_reindexCoeffs {a b : ℕ} (P : (Fin b →₀ ℕ) → Prop) (σ : (Fin b →₀ ℕ) → (Fin a →₀ ℕ))
    (f : MvPowerSeries (Fin a) Ω) (m : Fin b →₀ ℕ) :
    coeff m (reindexCoeffs P σ f) = if P m then coeff (σ m) f else 0 := rfl

lemma memIntegralSubstSeries_reindexCoeffs {a b : ℕ} (P : (Fin b →₀ ℕ) → Prop) (σ : (Fin b →₀ ℕ) → (Fin a →₀ ℕ))
    {f : MvPowerSeries (Fin a) Ω} (hf : MemIntegralSubstSeries F₁ f) : MemIntegralSubstSeries F₁ (reindexCoeffs P σ f) := by
  classical
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  let e : (Fin k ⊕ Fin a →₀ ℕ) ≃ (Fin k →₀ ℕ) × (Fin a →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp
  let e' : (Fin k ⊕ Fin b →₀ ℕ) ≃ (Fin k →₀ ℕ) × (Fin b →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp
  let G' : MvPowerSeries (Fin k ⊕ Fin b) F₁ :=
    fun x => if P (e' x).2 then coeff (e.symm ((e' x).1, σ (e' x).2)) G else 0
  refine ⟨k, y, G', hy, ?_⟩
  have hG' : ∀ n m, coeff (e'.symm (n, m)) G' = if P m then coeff (e.symm (n, σ m)) G else 0 := by
    intro n m
    show (if P (e' (e'.symm (n, m))).2 then coeff (e.symm ((e' (e'.symm (n, m))).1, σ (e' (e'.symm (n, m))).2)) G
      else 0) = _
    simp only [Equiv.apply_symm_apply]
  ext m
  rw [coeff_reindexCoeffs]
  show _ = ∑' n : Fin k →₀ ℕ, ((coeff (e'.symm (n, m)) G' : F₁) : Ω) * ∏ i, y i ^ n i
  simp_rw [hG']
  split_ifs with hP
  · rfl
  · simp

lemma memSubstSeries_reindexCoeffs {a b : ℕ} (P : (Fin b →₀ ℕ) → Prop) (σ : (Fin b →₀ ℕ) → (Fin a →₀ ℕ))
    {f : MvPowerSeries (Fin a) Ω} (hf : MemSubstSeries F₁ f) : MemSubstSeries F₁ (reindexCoeffs P σ f) := by
  classical
  obtain ⟨c, g, hg, rfl⟩ := hf
  refine ⟨c, reindexCoeffs P σ g, memIntegralSubstSeries_reindexCoeffs P σ hg, ?_⟩
  ext m
  simp only [coeff_reindexCoeffs, coeff_smul]
  split_ifs <;> simp

noncomputable def restrictCastSucc {a : ℕ} (m : Fin (a + 1) →₀ ℕ) : Fin a →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m i.castSucc)

noncomputable def finsuppSnoc {a : ℕ} (m : Fin a →₀ ℕ) (j : ℕ) : Fin (a + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑m) j)

@[simp] lemma restrictCastSucc_apply {a : ℕ} (m : Fin (a + 1) →₀ ℕ) (i : Fin a) : restrictCastSucc m i = m i.castSucc := by
  simp [restrictCastSucc]

@[simp] lemma finsuppSnoc_castSucc {a : ℕ} (m : Fin a →₀ ℕ) (j : ℕ) (i : Fin a) : finsuppSnoc m j i.castSucc = m i := by
  simp [finsuppSnoc]

@[simp] lemma finsuppSnoc_last {a : ℕ} (m : Fin a →₀ ℕ) (j : ℕ) : finsuppSnoc m j (Fin.last a) = j := by
  simp [finsuppSnoc]

lemma finsuppSnoc_restrictCastSucc {a : ℕ} (m : Fin (a + 1) →₀ ℕ) : finsuppSnoc (restrictCastSucc m) (m (Fin.last a)) = m := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

lemma restrictCastSucc_sub_single_last {a : ℕ} (m : Fin (a + 1) →₀ ℕ) (j : ℕ) :
    restrictCastSucc (m - Finsupp.single (Fin.last a) j) = restrictCastSucc m := by
  ext i
  simp [Finsupp.single_apply, (Fin.castSucc_lt_last i).ne]

noncomputable abbrev castSuccRename (a : ℕ) : MvPowerSeries (Fin a) Ω →ₐ[Ω] MvPowerSeries (Fin (a + 1)) Ω :=
  rename (Fin.castSuccEmb : Fin a ↪ Fin (a + 1))

lemma coeff_castSuccRename {a : ℕ} (g : MvPowerSeries (Fin a) Ω) (m : Fin (a + 1) →₀ ℕ) :
    coeff m (castSuccRename a g) = if m (Fin.last a) = 0 then coeff (restrictCastSucc m) g else 0 := by
  classical
  split_ifs with h
  · have hm : m = Finsupp.embDomain Fin.castSuccEmb (restrictCastSucc m) := by
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [h, Finsupp.embDomain_notin_range]
        rintro ⟨j, hj⟩
        exact (Fin.castSucc_lt_last j).ne (by simpa using hj)
      · rw [show (Fin.castSucc i) = Fin.castSuccEmb i from rfl, Finsupp.embDomain_apply_self, restrictCastSucc_apply]
        rfl
    conv_lhs => rw [hm]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, Finsupp.mapDomain_notin_range]
    rintro ⟨j, hj⟩
    exact (Fin.castSucc_lt_last j).ne (by simpa using hj)

lemma castSuccRename_eq_reindexCoeffs {a : ℕ} (g : MvPowerSeries (Fin a) Ω) :
    castSuccRename a g = reindexCoeffs (fun m => m (Fin.last a) = 0) restrictCastSucc g := by
  classical
  ext m; rw [coeff_castSuccRename, coeff_reindexCoeffs]; split_ifs <;> rfl

lemma memSubstSeries_castSuccRename {a : ℕ} {g : MvPowerSeries (Fin a) Ω} (hg : MemSubstSeries F₁ g) : MemSubstSeries F₁ (castSuccRename a g) := by
  rw [castSuccRename_eq_reindexCoeffs]; exact memSubstSeries_reindexCoeffs _ _ hg

noncomputable def coeffLastPow {a : ℕ} (j : ℕ) (u : MvPowerSeries (Fin (a + 1)) Ω) : MvPowerSeries (Fin a) Ω :=
  reindexCoeffs (fun _ => True) (fun m => finsuppSnoc m j) u

lemma coeff_coeffLastPow {a : ℕ} (j : ℕ) (u : MvPowerSeries (Fin (a + 1)) Ω) (m : Fin a →₀ ℕ) :
    coeff m (coeffLastPow j u) = coeff (finsuppSnoc m j) u := by
  rw [coeffLastPow, coeff_reindexCoeffs, if_pos trivial]

lemma memSubstSeries_coeffLastPow {a : ℕ} (j : ℕ) {u : MvPowerSeries (Fin (a + 1)) Ω} (hu : MemSubstSeries F₁ u) : MemSubstSeries F₁ (coeffLastPow j u) :=
  memSubstSeries_reindexCoeffs _ _ hu

lemma coeff_castSuccRename_mul_X_last_pow {a : ℕ} (g : MvPowerSeries (Fin a) Ω) (j : ℕ) (m : Fin (a + 1) →₀ ℕ) :
    coeff m (castSuccRename a g * X (Fin.last a) ^ j) = if m (Fin.last a) = j then coeff (restrictCastSucc m) g else 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, mul_one]
  by_cases hj : j ≤ m (Fin.last a)
  · rw [if_pos (Finsupp.single_le_iff.mpr hj), coeff_castSuccRename, restrictCastSucc_sub_single_last]
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    by_cases h : m (Fin.last a) = j
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · rw [if_neg (fun h => hj (Finsupp.single_le_iff.mp h)), if_neg (by omega)]

lemma eq_sum_castSuccRename_coeffLastPow_mul_X_pow {a D : ℕ} (R : MvPowerSeries (Fin (a + 1)) Ω) (hR : DegreeLtInLastVar R D) :
    R = ∑ j : Fin D, castSuccRename a (coeffLastPow j R) * X (Fin.last a) ^ (j : ℕ) := by
  classical
  ext m
  rw [map_sum]
  simp_rw [coeff_castSuccRename_mul_X_last_pow, coeff_coeffLastPow]
  by_cases hm : m (Fin.last a) < D
  · rw [Finset.sum_eq_single ⟨m (Fin.last a), hm⟩]
    · rw [if_pos rfl]
      exact (congrArg (fun x => coeff x R) (finsuppSnoc_restrictCastSucc m)).symm
    · intro j _ hj
      rw [if_neg]
      intro h; apply hj; ext; exact h.symm
    · simp
  · rw [hR m (by omega)]
    symm
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg]
    have := j.2; omega

lemma eval_castSuccRename_snoc_zero {a : ℕ} (g : MvPowerSeries (Fin a) Ω) (t : Ω) :
    eval (castSuccRename a g) (Fin.snoc (0 : Fin a → Ω) t) = constantCoeff g := by
  classical
  unfold eval
  rw [tsum_eq_single 0]
  · have h0 : restrictCastSucc (0 : Fin (a + 1) →₀ ℕ) = 0 := by ext i; simp
    rw [coeff_castSuccRename, if_pos (by simp), h0]
    simp [coeff_zero_eq_constantCoeff_apply]
  · intro m hm
    rw [coeff_castSuccRename]
    split_ifs with h
    · have : ∃ i : Fin a, m i.castSucc ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hm
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simpa using h
        · simpa using hc i
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i.castSucc) (by simp [zero_pow hi]), mul_zero]
    · simp

lemma restrictCastSucc_finsuppSnoc {a : ℕ} (m : Fin a →₀ ℕ) (j : ℕ) : restrictCastSucc (finsuppSnoc m j) = m := by
  ext i; simp

section

variable (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁)

noncomputable def castSuccRingHom (a : ℕ) : substSeries F₁ hS a →+* substSeries F₁ hS (a + 1) :=
  ((castSuccRename a : MvPowerSeries (Fin a) Ω →ₐ[Ω] _).toRingHom.comp (substSeries F₁ hS a).subtype).codRestrict
    (substSeries F₁ hS (a + 1)) (fun x => memSubstSeries_castSuccRename x.2)

noncomputable def lastVar (a : ℕ) : substSeries F₁ hS (a + 1) := ⟨X (Fin.last a), memSubstSeries_of_memIntegralSubstSeries ((hC (a + 1)).2.2 _)⟩

noncomputable def polynomialEvalXLast (a : ℕ) : Polynomial (substSeries F₁ hS a) →+* substSeries F₁ hS (a + 1) :=
  Polynomial.eval₂RingHom (castSuccRingHom hS a) (lastVar hS hC a)

lemma coe_polynomialEvalXLast {a : ℕ} (p : Polynomial (substSeries F₁ hS a)) :
    (polynomialEvalXLast hS hC a p : MvPowerSeries (Fin (a + 1)) Ω) = ∑ j ∈ Finset.range (p.natDegree + 1),
      castSuccRename a (p.coeff j : MvPowerSeries (Fin a) Ω) * X (Fin.last a) ^ j := by
  rw [polynomialEvalXLast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow]
  rfl

lemma coeff_polynomialEvalXLast {a : ℕ} (p : Polynomial (substSeries F₁ hS a)) (m : Fin (a + 1) →₀ ℕ) :
    coeff m (polynomialEvalXLast hS hC a p : MvPowerSeries (Fin (a + 1)) Ω) =
      coeff (restrictCastSucc m) (p.coeff (m (Fin.last a)) : MvPowerSeries (Fin a) Ω) := by
  classical
  rw [coe_polynomialEvalXLast, map_sum]
  simp_rw [coeff_castSuccRename_mul_X_last_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega)]
    simp

lemma coeffLastPow_polynomialEvalXLast {a : ℕ} (p : Polynomial (substSeries F₁ hS a)) (j : ℕ) :
    coeffLastPow j (polynomialEvalXLast hS hC a p : MvPowerSeries (Fin (a + 1)) Ω) = (p.coeff j : MvPowerSeries (Fin a) Ω) := by
  ext m
  rw [coeff_coeffLastPow, coeff_polynomialEvalXLast, finsuppSnoc_last, restrictCastSucc_finsuppSnoc]

lemma polynomialEvalXLast_injective {a : ℕ} : Function.Injective (polynomialEvalXLast hS hC a) := fun p q h =>
  Polynomial.ext fun j => Subtype.ext (by rw [← coeffLastPow_polynomialEvalXLast hS hC p, ← coeffLastPow_polynomialEvalXLast hS hC q, h])

lemma degreeLtInLastVar_polynomialEvalXLast {a D : ℕ} (p : Polynomial (substSeries F₁ hS a)) (hp : p.degree < D) :
    DegreeLtInLastVar (polynomialEvalXLast hS hC a p : MvPowerSeries (Fin (a + 1)) Ω) D := by
  intro m hm
  rw [coeff_polynomialEvalXLast, Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (by exact_mod_cast hm))]
  simp

lemma coe_polynomialEvalXLast_sum_C_mul_X_pow {a D : ℕ} (cs : Fin D → substSeries F₁ hS a) :
    (polynomialEvalXLast hS hC a (∑ j : Fin D, Polynomial.C (cs j) * Polynomial.X ^ (j : ℕ)) : MvPowerSeries (Fin (a + 1)) Ω) =
      ∑ j : Fin D, castSuccRename a (cs j : MvPowerSeries (Fin a) Ω) * X (Fin.last a) ^ (j : ℕ) := by
  rw [map_sum]
  simp only [map_mul, map_pow, polynomialEvalXLast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow]
  rfl

noncomputable def constantCoeffRingHom (a : ℕ) : substSeries F₁ hS a →+* Ω := (constantCoeff : MvPowerSeries (Fin a) Ω →+* Ω).comp (substSeries F₁ hS a).subtype

lemma evalRingHom_comp_polynomialEvalXLast (hEv : EvalSummableRingHom F₁) {a : ℕ} (t : Ω) (hw : (Fin.snoc (0 : Fin a → Ω) t : Fin (a + 1) → Ω) ∈ OpenUnitPolydisc (a + 1)) :
    (evalRingHom hEv hS _ hw).comp (polynomialEvalXLast hS hC a) = Polynomial.eval₂RingHom (constantCoeffRingHom hS a) t := by
  refine Polynomial.ringHom_ext (fun x => ?_) ?_
  · simp only [RingHom.comp_apply, polynomialEvalXLast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact eval_castSuccRename_snoc_zero _ t
  · simp only [RingHom.comp_apply, polynomialEvalXLast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    show eval (X (Fin.last a)) _ = t
    rw [(hEv (a + 1) _ hw).2.2.2.2 (Fin.last a)]
    simp

end

instance instIsDomainMvPowerSeries (a : ℕ) : IsDomain (MvPowerSeries (Fin a) Ω) := NoZeroDivisors.to_isDomain _

instance instIsDomainSubring (hS : SubstSeriesIsSubring F₁) (a : ℕ) : IsDomain (substSeries F₁ hS a) := inferInstance

section

variable (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁)

structure IsDistinguished (a D : ℕ) (Pt : Polynomial (substSeries F₁ hS a)) : Prop where
  monic : Pt.Monic
  natDeg : Pt.natDegree = D
  inSSo : MemIntegralSubstSeries F₁ (polynomialEvalXLast hS hC a Pt : MvPowerSeries (Fin (a + 1)) Ω)
  red : ∃ H, ReducesTo F₁ (polynomialEvalXLast hS hC a Pt : MvPowerSeries (Fin (a + 1)) Ω) H ∧ IsRegularInLastVar H D

lemma finsuppSnoc_zero {a : ℕ} (j : ℕ) : finsuppSnoc (0 : Fin a →₀ ℕ) j = Finsupp.single (Fin.last a) j := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Finsupp.single_apply, (Fin.castSucc_lt_last i).ne']

lemma IsDistinguished.norm_constantCoeffRingHom_coeff_lt_one {a D : ℕ} {Pt : Polynomial (substSeries F₁ hS a)} (hd : IsDistinguished hS hC a D Pt) (j : ℕ) (hj : j < D) :
    ‖constantCoeffRingHom hS a (Pt.coeff j)‖ < 1 := by
  obtain ⟨H, hred, hreg⟩ := hd.red
  have h1 := hred (Finsupp.single (Fin.last a) j)
  rw [WeierstrassDivision.coeff_mapCoeffField, hreg.2 j hj, ← finsuppSnoc_zero, coeff_polynomialEvalXLast, restrictCastSucc_finsuppSnoc, finsuppSnoc_last] at h1
  simpa [constantCoeffRingHom, coeff_zero_eq_constantCoeff_apply] using h1

lemma exists_eq_mul_add_of_isDistinguished (hDiv : WeierstrassDivisionExists F₁) {a D : ℕ} {Pt : Polynomial (substSeries F₁ hS a)} (hd : IsDistinguished hS hC a D Pt)
    (u : substSeries F₁ hS (a + 1)) : ∃ (Q : substSeries F₁ hS (a + 1)) (Rt : Polynomial (substSeries F₁ hS a)),
      u = Q * polynomialEvalXLast hS hC a Pt + polynomialEvalXLast hS hC a Rt := by
  obtain ⟨H, hred, hreg⟩ := hd.red
  obtain ⟨c, u0, hu0, hu⟩ := u.2
  obtain ⟨q, r, hq, hr, hdeg, heq⟩ := hDiv a _ u0 H D hd.inSSo hu0 hred hreg
  let rr : MvPowerSeries (Fin (a + 1)) Ω := c • r
  have hrr : MemSubstSeries F₁ rr := ⟨c, r, hr, rfl⟩
  have hrrdeg : DegreeLtInLastVar rr D := fun m hm => by simp [rr, coeff_smul, hdeg m hm]
  let Rt : Polynomial (substSeries F₁ hS a) := ∑ j : Fin D, Polynomial.C (⟨coeffLastPow j rr, memSubstSeries_coeffLastPow j hrr⟩ : substSeries F₁ hS a) *
      Polynomial.X ^ (j : ℕ)
  have hι : ((polynomialEvalXLast hS hC a Rt : substSeries F₁ hS (a + 1)) : MvPowerSeries (Fin (a + 1)) Ω) = rr := by
    rw [coe_polynomialEvalXLast_sum_C_mul_X_pow]; exact (eq_sum_castSuccRename_coeffLastPow_mul_X_pow rr hrrdeg).symm
  refine ⟨constantsRingHom hC hS (a + 1) c * ⟨q, memSubstSeries_of_memIntegralSubstSeries hq⟩, Rt, Subtype.ext ?_⟩
  rw [Subring.coe_add, hι, Subring.coe_mul, Subring.coe_mul, hu, heq]
  simp only [rr, smul_eq_C_mul, coe_constantsRingHom]
  ring

lemma dvd_of_polynomialEvalXLast_dvd (hDU : WeierstrassDivisionUnique F₁) {a D : ℕ} {Pt : Polynomial (substSeries F₁ hS a)} (hd : IsDistinguished hS hC a D Pt)
    (Rt : Polynomial (substSeries F₁ hS a)) (h : polynomialEvalXLast hS hC a Pt ∣ polynomialEvalXLast hS hC a Rt) : Pt ∣ Rt := by
  obtain ⟨H, hred, hreg⟩ := hd.red
  obtain ⟨Q, hQ⟩ := h
  have hsplit := Polynomial.modByMonic_add_div Rt Pt
  have hdeg : (Rt %ₘ Pt).degree < D := by
    have := Polynomial.degree_modByMonic_lt Rt hd.monic
    rwa [Polynomial.degree_eq_natDegree hd.monic.ne_zero, hd.natDeg] at this
  have e1 : (polynomialEvalXLast hS hC a (Rt /ₘ Pt) - Q) * polynomialEvalXLast hS hC a Pt + polynomialEvalXLast hS hC a (Rt %ₘ Pt) = 0 := by
    have := congrArg (polynomialEvalXLast hS hC a) hsplit
    rw [map_add, map_mul] at this
    linear_combination this + hQ
  obtain ⟨-, h0⟩ := hDU a _ _ _ H D hd.inSSo hred hreg (polynomialEvalXLast hS hC a (Rt /ₘ Pt) - Q).2 (polynomialEvalXLast hS hC a (Rt %ₘ Pt)).2
    (degreeLtInLastVar_polynomialEvalXLast hS hC _ hdeg) (congrArg Subtype.val e1)
  have h1 : polynomialEvalXLast hS hC a (Rt %ₘ Pt) = polynomialEvalXLast hS hC a 0 := by rw [map_zero]; exact Subtype.ext h0
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hd.monic).mp (polynomialEvalXLast_injective hS hC h1)

end

lemma norm_lt_one_of_eval_eq_zero_of_norm_coeff_lt_one {D : ℕ} (p : Polynomial Ω) (hmon : p.Monic) (hdeg : p.natDegree = D)
    (hsmall : ∀ j < D, ‖p.coeff j‖ < 1) (t : Ω) (ht : p.eval t = 0) : ‖t‖ < 1 := by
  by_contra ht1
  push Not at ht1
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := WeierstrassDivision.exists_norm_le_lt_one (fun j : Fin D => p.coeff j) (fun j => hsmall j j.2)
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg, hmon.coeff_natDegree, hdeg,
    one_mul, add_eq_zero_iff_eq_neg] at ht
  have htD : 1 ≤ ‖t‖ ^ D := one_le_pow₀ ht1
  have hb : ‖∑ i ∈ Finset.range D, p.coeff i * t ^ i‖ ≤ ρ * ‖t‖ ^ D := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i < D := Finset.mem_range.mp hi
    exact mul_le_mul (hρ ⟨i, hi'⟩) (pow_le_pow_right₀ ht1 hi'.le) (by positivity) hρ0
  have : ‖t ^ D‖ ≤ ρ * ‖t‖ ^ D := by rw [← norm_neg, ← ht]; exact hb
  rw [norm_pow] at this
  nlinarith

lemma not_isUnit_polynomialEvalXLast_of_monic_dvd [IsAlgClosed Ω] (hS : SubstSeriesIsSubring F₁) (hC : ContainsConstantsAndVariables F₁) (hEv : EvalSummableRingHom F₁) {a D : ℕ}
    {Pt : Polynomial (substSeries F₁ hS a)} (hd : IsDistinguished hS hC a D Pt) (A1 : Polynomial (substSeries F₁ hS a)) (hA : A1.Monic)
    (hdeg : 0 < A1.natDegree) (hdvd : A1 ∣ Pt) : ¬ IsUnit (polynomialEvalXLast hS hC a A1) := by
  intro hu
  set q := A1.map (constantCoeffRingHom hS a)
  have hqm : q.Monic := hA.map _
  have hqd : q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hqm.ne_zero, hA.natDegree_map]
    exact_mod_cast hdeg.ne'
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root q hqd
  have hpt : (Pt.map (constantCoeffRingHom hS a)).eval t = 0 := by
    obtain ⟨B, hB⟩ := hdvd
    rw [hB, Polynomial.map_mul, Polynomial.eval_mul, ht.eq_zero, zero_mul]
  have htl : ‖t‖ < 1 := norm_lt_one_of_eval_eq_zero_of_norm_coeff_lt_one _ (hd.monic.map _) (by rw [hd.monic.natDegree_map, hd.natDeg])
    (fun j hj => by rw [Polynomial.coeff_map]; exact IsDistinguished.norm_constantCoeffRingHom_coeff_lt_one hS hC hd j hj) t hpt
  have hw : (Fin.snoc (0 : Fin a → Ω) t : Fin (a + 1) → Ω) ∈ OpenUnitPolydisc (a + 1) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using htl
    · simp
  have h1 := congrArg (fun φ => φ A1) (evalRingHom_comp_polynomialEvalXLast hS hC hEv t hw)
  simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom] at h1
  have h2 : (evalRingHom hEv hS _ hw) (polynomialEvalXLast hS hC a A1) = 0 := by
    rw [h1, ← Polynomial.eval_map]; exact ht.eq_zero
  exact (hu.map (evalRingHom hEv hS _ hw)).ne_zero h2

lemma eq_single_last_of_le_single_last {a : ℕ} {m : Fin (a + 1) →₀ ℕ} {j : ℕ} (h : m ≤ Finsupp.single (Fin.last a) j) :
    m = Finsupp.single (Fin.last a) (m (Fin.last a)) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · have := h i.castSucc
    simp [Finsupp.single_apply, (Fin.castSucc_lt_last i).ne'] at this ⊢
    omega

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma norm_eq_one_of_norm_one_sub_lt_one {x : Ω} (h : ‖1 - x‖ < 1) : ‖x‖ = 1 := by
  have h1 : x = 1 + -(1 - x) := by ring
  have h2 : ‖-(1 - x)‖ < ‖(1 : Ω)‖ := by rw [norm_neg, norm_one]; exact h
  rw [h1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne', max_eq_left h2.le, norm_one]

lemma exists_reducesTo_of_norm_coeff_le_one (hF : IsCoefficientField F₁) {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hb : ∀ m, ‖coeff m f‖ ≤ 1) :
    ∃ H : MvPowerSeries (Fin a) F₁, ReducesTo F₁ f H ∧ ∀ m, (coeff m H = 0 ↔ ‖coeff m f‖ < 1) := by
  let H : MvPowerSeries (Fin a) F₁ := fun m =>
    ⟨Classical.choose (hF.2 (coeff m f) (hb m)), (Classical.choose_spec (hF.2 (coeff m f) (hb m))).1⟩
  have hred : ReducesTo F₁ f H := fun m => by
    rw [WeierstrassDivision.coeff_mapCoeffField]; exact (Classical.choose_spec (hF.2 (coeff m f) (hb m))).2
  refine ⟨H, hred, fun m => ⟨fun h0 => ?_, fun hlt => ?_⟩⟩
  · have := hred m
    rwa [WeierstrassDivision.coeff_mapCoeffField, h0, ZeroMemClass.coe_zero, sub_zero] at this
  · by_contra hne
    have h1 : ‖((coeff m H : F₁) : Ω)‖ = 1 := hF.1 _ (coeff m H).2 (fun h => hne (Subtype.ext h))
    have h2 := hred m
    rw [WeierstrassDivision.coeff_mapCoeffField] at h2
    have : ‖((coeff m H : F₁) : Ω)‖ < 1 := by
      have e : ((coeff m H : F₁) : Ω) = coeff m f + -(coeff m f - (coeff m H : F₁)) := by ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt (by rw [norm_neg]; exact h2))
    linarith

lemma coeff_single_last_X_last_pow {a : ℕ} (D j : ℕ) :
    coeff (Finsupp.single (Fin.last a) j) (X (Fin.last a) ^ D : MvPowerSeries (Fin (a + 1)) Ω) =
      if j = D then 1 else 0 := by
  classical
  rw [X_pow_eq, coeff_monomial]
  by_cases h : j = D
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'
    exact h (by simpa using congrArg (fun m => m (Fin.last a)) h')

lemma exists_X_last_pow_eq_mul_add_of_isRegularInLastVar (hF : IsCoefficientField F₁) (hC : ContainsConstantsAndVariables F₁) (hDiv : WeierstrassDivisionExists F₁) {a D : ℕ}
    {g : MvPowerSeries (Fin (a + 1)) Ω} {H : MvPowerSeries (Fin (a + 1)) F₁} (hg : MemIntegralSubstSeries F₁ g)
    (hred : ReducesTo F₁ g H) (hreg : IsRegularInLastVar H D) :
    ∃ q r, MemIntegralSubstSeries F₁ q ∧ MemIntegralSubstSeries F₁ r ∧ DegreeLtInLastVar r D ∧ X (Fin.last a) ^ D = q * g + r ∧
      (∃ q', MemIntegralSubstSeries F₁ q' ∧ q' * q = 1) ∧ ∀ j < D, ‖coeff (Finsupp.single (Fin.last a) j) r‖ < 1 := by
  classical
  have hXd : MemIntegralSubstSeries F₁ (X (Fin.last a) ^ D : MvPowerSeries (Fin (a + 1)) Ω) := by
    have := (hC (a + 1)).2.1 (X (Fin.last a) ^ D)
    rwa [mapCoeffField, map_pow, MvPowerSeries.map_X] at this
  obtain ⟨q, r, hq, hr, hdeg, heq⟩ := hDiv a g _ H D hg hXd hred hreg
  have hsg : ∀ k < D, ‖coeff (Finsupp.single (Fin.last a) k) g‖ < 1 := fun k hk => by
    have := hred (Finsupp.single (Fin.last a) k)
    rwa [WeierstrassDivision.coeff_mapCoeffField, hreg.2 k hk, ZeroMemClass.coe_zero, sub_zero] at this
  have hbq := norm_coeff_le_one_of_memIntegralSubstSeries hF hq
  have hbg := norm_coeff_le_one_of_memIntegralSubstSeries hF hg
  have hterm : ∀ p : (Fin (a + 1) →₀ ℕ) × (Fin (a + 1) →₀ ℕ), ∀ j,
      p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (Fin.last a) j) → p.2 (Fin.last a) < D →
      ‖coeff p.1 q * coeff p.2 g‖ < 1 := by
    intro p j hp hlt
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle : p.2 ≤ Finsupp.single (Fin.last a) j := by rw [← hp]; exact le_add_self
    rw [norm_mul, eq_single_last_of_le_single_last hle]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hbq _)) (hsg _ hlt)
  have hqg : ∀ j < D, ‖coeff (Finsupp.single (Fin.last a) j) (q * g)‖ < 1 := by
    intro j hj
    rw [coeff_mul]
    refine norm_sum_lt_one _ _ (fun p hp => hterm p j hp ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have := congrArg (fun m => m (Fin.last a)) hp
    simp at this
    omega
  have hr_small : ∀ j < D, ‖coeff (Finsupp.single (Fin.last a) j) r‖ < 1 := by
    intro j hj
    have := congrArg (coeff (Finsupp.single (Fin.last a) j)) heq
    rw [coeff_single_last_X_last_pow, if_neg hj.ne, map_add] at this
    rw [show coeff (Finsupp.single (Fin.last a) j) r = -coeff (Finsupp.single (Fin.last a) j) (q * g) by
      linear_combination -this, norm_neg]
    exact hqg j hj
  have hD1 : coeff (Finsupp.single (Fin.last a) D) (q * g) = 1 := by
    have := congrArg (coeff (Finsupp.single (Fin.last a) D)) heq
    rw [coeff_single_last_X_last_pow, if_pos rfl, map_add,
      hdeg _ (by simp)] at this
    rw [this, add_zero]
  have hmem : ((0 : Fin (a + 1) →₀ ℕ), Finsupp.single (Fin.last a) D) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.single (Fin.last a) D) := by simp
  have hsplit := Finset.add_sum_erase _ (fun p : (Fin (a + 1) →₀ ℕ) × (Fin (a + 1) →₀ ℕ) =>
    coeff p.1 q * coeff p.2 g) hmem
  rw [← coeff_mul, hD1] at hsplit
  have hrest : ‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (Finsupp.single (Fin.last a) D)).erase
      ((0 : Fin (a + 1) →₀ ℕ), Finsupp.single (Fin.last a) D), coeff p.1 q * coeff p.2 g‖ < 1 := by
    refine norm_sum_lt_one _ _ (fun p hp => ?_)
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    refine hterm p D hp ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle : p.2 ≤ Finsupp.single (Fin.last a) D := by rw [← hp]; exact le_add_self
    have h2 := eq_single_last_of_le_single_last hle
    have hlast : p.2 (Fin.last a) ≤ D := by simpa using hle (Fin.last a)
    rcases lt_or_eq_of_le hlast with h | h
    · exact h
    · exfalso
      apply hne
      have hp2 : p.2 = Finsupp.single (Fin.last a) D := by rw [h2, h]
      have hp1 : p.1 = 0 := by
        rw [hp2] at hp
        simpa using hp
      exact Prod.ext hp1 hp2
  have hlead : ‖1 - coeff 0 q * coeff (Finsupp.single (Fin.last a) D) g‖ < 1 := by
    rw [← hsplit, add_sub_cancel_left]
    exact hrest
  have h1 := norm_eq_one_of_norm_one_sub_lt_one hlead
  have hq0 : ‖constantCoeff q‖ = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    rw [norm_mul] at h1
    have := hbq 0
    have := hbg (Finsupp.single (Fin.last a) D)
    nlinarith [norm_nonneg (coeff 0 q), norm_nonneg (coeff (Finsupp.single (Fin.last a) D) g)]
  exact ⟨q, r, hq, hr, hdeg, heq, exists_mul_eq_one_of_norm_constantCoeff_eq_one hF hC hDiv hq hq0, hr_small⟩

lemma map_mul_map_inv_eq_one {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A) :
    (A.map (↑) : Matrix (Fin a) (Fin a) Ω) * (A⁻¹).map (↑) = 1 ∧
      ((A⁻¹).map (↑) : Matrix (Fin a) (Fin a) Ω) * A.map (↑) = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  constructor
  · have e : (A * A⁻¹).map (F₁.subtype) = A.map (F₁.subtype) * (A⁻¹).map (F₁.subtype) := Matrix.map_mul
    rw [Matrix.mul_nonsing_inv _ hd, Matrix.map_one _ (map_zero _) (map_one _)] at e
    exact e.symm
  · have e : (A⁻¹ * A).map (F₁.subtype) = (A⁻¹).map (F₁.subtype) * A.map (F₁.subtype) := Matrix.map_mul
    rw [Matrix.nonsing_inv_mul _ hd, Matrix.map_one _ (map_zero _) (map_one _)] at e
    exact e.symm

noncomputable def linearChangeRingHom (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁) {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁)
    (hA : IsUnit A) : substSeries F₁ hS a →+* substSeries F₁ hS a :=
  ((linearSubst (A.map (↑)) : MvPowerSeries (Fin a) Ω →ₐ[Ω] _).toRingHom.comp (substSeries F₁ hS a).subtype).codRestrict
    (substSeries F₁ hS a) (fun x => (hLin a A hA x.1).1 x.2)

noncomputable def linearChangeRingEquiv (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁) {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁)
    (hA : IsUnit A) : substSeries F₁ hS a ≃+* substSeries F₁ hS a :=
  RingEquiv.ofRingHom (linearChangeRingHom hS hLin A hA) (linearChangeRingHom hS hLin A⁻¹ (Matrix.isUnit_nonsing_inv_iff.mpr hA))
    (RingHom.ext fun x => Subtype.ext (by
      show linearSubst (A.map (↑)) (linearSubst ((A⁻¹).map (↑)) x.1) = x.1
      rw [linearSubst_linearSubst, (map_mul_map_inv_eq_one A hA).2, linearSubst_one]))
    (RingHom.ext fun x => Subtype.ext (by
      show linearSubst ((A⁻¹).map (↑)) (linearSubst (A.map (↑)) x.1) = x.1
      rw [linearSubst_linearSubst, (map_mul_map_inv_eq_one A hA).1, linearSubst_one]))

lemma coe_linearChangeRingEquiv (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁) {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁)
    (hA : IsUnit A) (x : substSeries F₁ hS a) :
    ((linearChangeRingEquiv hS hLin A hA x : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) = linearSubst (A.map (↑)) x.1 := rfl

lemma isUnit_of_mul_eq_one {M : Type*} [CommMonoid M] (x y : M) (h : x * y = 1) : IsUnit x :=
  ⟨⟨x, y, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma prime_of_irreducible [IsAlgClosed Ω] (hF : IsCoefficientField F₁) (hS : SubstSeriesIsSubring F₁) (hB : SubstSeriesBaseProperties F₁) {a : ℕ}
    [UniqueFactorizationMonoid (substSeries F₁ hS a)] (f : substSeries F₁ hS (a + 1)) (hf : Irreducible f) : Prime f := by
  classical
  obtain ⟨hC, -, hEv, -, -, hDiv, hDU, hPrep, hLin⟩ := hB
  have hSo := (hS (a + 1)).1
  have hf0 : (f : MvPowerSeries (Fin (a + 1)) Ω) ≠ 0 := fun h => hf.ne_zero (Subtype.ext h)
  obtain ⟨c, A, H, D, hc, hA, hg, hred, hreg⟩ := hPrep a f.1 f.2 hf0
  let φ := linearChangeRingEquiv hS hLin A hA
  let g : substSeries F₁ hS (a + 1) := constantsRingHom hC hS (a + 1) c * φ f
  have hgv : (g : MvPowerSeries (Fin (a + 1)) Ω) = c • linearSubst (A.map (↑)) f.1 := by
    rw [smul_eq_C_mul]; rfl
  have hcu : IsUnit (constantsRingHom hC hS (a + 1) c) :=
    isUnit_of_mul_eq_one _ (constantsRingHom hC hS (a + 1) c⁻¹) (by rw [← map_mul, mul_inv_cancel₀ hc, map_one])
  have hgi : Irreducible g := (irreducible_isUnit_mul hcu).mpr ((MulEquiv.irreducible_iff φ).mpr hf)
  rw [← hgv] at hg hred
  obtain ⟨q, r, hq, hr, hdeg, heq, ⟨q', hq', hq'q⟩, hrs⟩ := exists_X_last_pow_eq_mul_add_of_isRegularInLastVar hF hC hDiv hg hred hreg
  let Rs : Polynomial (substSeries F₁ hS a) := ∑ j : Fin D,
    Polynomial.C (⟨coeffLastPow j r, memSubstSeries_coeffLastPow j (memSubstSeries_of_memIntegralSubstSeries hr)⟩ : substSeries F₁ hS a) * Polynomial.X ^ (j : ℕ)
  let Pt : Polynomial (substSeries F₁ hS a) := Polynomial.X ^ D - Rs
  have hPv : (polynomialEvalXLast hS hC a Pt : MvPowerSeries (Fin (a + 1)) Ω) = X (Fin.last a) ^ D - r := by
    have e1 : (polynomialEvalXLast hS hC a Rs : MvPowerSeries (Fin (a + 1)) Ω) = r := by
      rw [coe_polynomialEvalXLast_sum_C_mul_X_pow]; exact (eq_sum_castSuccRename_coeffLastPow_mul_X_pow r hdeg).symm
    have e2 : polynomialEvalXLast hS hC a Polynomial.X = lastVar hS hC a := by
      simp [polynomialEvalXLast]
    rw [map_sub, map_pow, e2, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, e1]
    rfl
  have hPq : (polynomialEvalXLast hS hC a Pt : MvPowerSeries (Fin (a + 1)) Ω) = q * g := by
    rw [hPv, heq]; ring
  have hdegS : Rs.degree < D := Polynomial.degree_sum_fin_lt _
  have hmon : Pt.Monic := Polynomial.monic_X_pow_sub hdegS
  have hnat : Pt.natDegree = D := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  have hPo : MemIntegralSubstSeries F₁ (polynomialEvalXLast hS hC a Pt : MvPowerSeries (Fin (a + 1)) Ω) := by
    rw [hPq]; exact (hSo.2.2.1 _ _ hq hg).2
  obtain ⟨H', hred', hH'⟩ := exists_reducesTo_of_norm_coeff_le_one hF (norm_coeff_le_one_of_memIntegralSubstSeries hF hPo)
  have hreg' : IsRegularInLastVar H' D := by
    refine ⟨fun h0 => ?_, fun j hj => ?_⟩
    · have := (hH' _).mp h0
      rw [hPv, map_sub, coeff_single_last_X_last_pow, if_pos rfl, hdeg _ (by simp), sub_zero, norm_one] at this
      exact lt_irrefl _ this
    · rw [hH', hPv, map_sub, coeff_single_last_X_last_pow, if_neg hj.ne, zero_sub, norm_neg]
      exact hrs j hj
  have hd : IsDistinguished hS hC a D Pt := ⟨hmon, hnat, hPo, H', hred', hreg'⟩
  let qS : substSeries F₁ hS (a + 1) := ⟨q, memSubstSeries_of_memIntegralSubstSeries hq⟩
  have hqu : IsUnit qS := isUnit_of_mul_eq_one qS ⟨q', memSubstSeries_of_memIntegralSubstSeries hq'⟩
    (Subtype.ext (by show q * q' = 1; rw [mul_comm]; exact hq'q))
  have hPg : polynomialEvalXLast hS hC a Pt = qS * g := Subtype.ext hPq
  have hPi : Irreducible (polynomialEvalXLast hS hC a Pt) := by
    rw [hPg]; exact (irreducible_isUnit_mul hqu).mpr hgi
  have hPti : Irreducible Pt := by
    rw [hmon.irreducible_iff_natDegree]
    refine ⟨fun h1 => hPi.not_isUnit (by rw [h1, map_one]; exact isUnit_one), fun f1 g1 hf1 hg1 hfg => ?_⟩
    have h2 := hPi.isUnit_or_isUnit (show polynomialEvalXLast hS hC a Pt = polynomialEvalXLast hS hC a f1 * polynomialEvalXLast hS hC a g1 by rw [← hfg, map_mul])
    rcases h2 with h | h
    · left
      by_contra hne
      exact not_isUnit_polynomialEvalXLast_of_monic_dvd hS hC hEv hd f1 hf1 (Nat.pos_of_ne_zero hne) ⟨g1, hfg.symm⟩ h
    · right
      by_contra hne
      exact not_isUnit_polynomialEvalXLast_of_monic_dvd hS hC hEv hd g1 hg1 (Nat.pos_of_ne_zero hne) ⟨f1, by rw [← hfg, mul_comm]⟩ h
  have hPtp : Prime Pt := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPti
  have hPp : Prime (polynomialEvalXLast hS hC a Pt) := by
    refine ⟨hPi.ne_zero, hPi.not_isUnit, fun u v huv => ?_⟩
    obtain ⟨Q1, U, hU⟩ := exists_eq_mul_add_of_isDistinguished hS hC hDiv hd u
    obtain ⟨Q2, V, hV⟩ := exists_eq_mul_add_of_isDistinguished hS hC hDiv hd v
    have e : polynomialEvalXLast hS hC a U * polynomialEvalXLast hS hC a V =
        u * v - polynomialEvalXLast hS hC a Pt * (Q1 * v + polynomialEvalXLast hS hC a U * Q2) := by
      rw [hU, hV]; ring
    have h1 : polynomialEvalXLast hS hC a Pt ∣ polynomialEvalXLast hS hC a (U * V) := by
      rw [map_mul, e]
      exact dvd_sub huv (dvd_mul_right _ _)
    have h2 := dvd_of_polynomialEvalXLast_dvd hS hC hDU hd _ h1
    rcases hPtp.dvd_or_dvd h2 with h | h
    · left; rw [hU]; exact dvd_add (dvd_mul_left _ _) (map_dvd _ h)
    · right; rw [hV]; exact dvd_add (dvd_mul_left _ _) (map_dvd _ h)
  rw [hPg] at hPp
  have hgp : Prime g := (associated_unit_mul_left g qS hqu).prime_iff.mp hPp
  have hφp : Prime (φ f) := (associated_unit_mul_left (φ f) _ hcu).prime_iff.mp hgp
  exact (MulEquiv.prime_iff φ).mp hφp

lemma isUnit_substSeries_zero_of_ne_zero (hC : ContainsConstantsAndVariables F₁) (hS : SubstSeriesIsSubring F₁) (p : substSeries F₁ hS 0) (hp : p ≠ 0) : IsUnit p := by
  have hp' := eq_C_constantCoeff_of_fin_zero (p : MvPowerSeries (Fin 0) Ω)
  have hc : constantCoeff (p : MvPowerSeries (Fin 0) Ω) ≠ 0 := fun h =>
    hp (Subtype.ext (by rw [hp', h, map_zero]; rfl))
  refine isUnit_of_mul_eq_one p (constantsRingHom hC hS 0 (constantCoeff (p : MvPowerSeries (Fin 0) Ω))⁻¹) (Subtype.ext ?_)
  show (p : MvPowerSeries (Fin 0) Ω) * C _ = 1
  conv_lhs => arg 1; rw [hp']
  rw [← map_mul, mul_inv_cancel₀ hc, map_one]

lemma uniqueFactorizationMonoid_substSeries [IsAlgClosed Ω] (hF : IsCoefficientField F₁) (hS : SubstSeriesIsSubring F₁) (hB : SubstSeriesBaseProperties F₁) (hN : SubstSeriesNoetherian hS) (a : ℕ) :
    UniqueFactorizationMonoid (substSeries F₁ hS a) := by
  induction a with
  | zero =>
    haveI := hN 0
    exact { irreducible_iff_prime := fun {p} =>
      ⟨fun hp => absurd (isUnit_substSeries_zero_of_ne_zero hB.1 hS p hp.ne_zero) hp.not_isUnit, Prime.irreducible⟩ }
  | succ a ih =>
    haveI := hN (a + 1)
    exact { irreducible_iff_prime := fun {p} => ⟨prime_of_irreducible hF hS hB p, Prime.irreducible⟩ }

end SubstSeries.DistinguishedSeries

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.DistinguishedSeries in
theorem integrallyClosedOfBase_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [IsAlgClosed Ω] {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : IntegrallyClosedOfBase F₁ := by
  intro hS hB hN _ _ a
  haveI := uniqueFactorizationMonoid_substSeries hF hS hB hN a
  infer_instance

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
