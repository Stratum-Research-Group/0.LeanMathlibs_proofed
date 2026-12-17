import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionCloseTranslation
import LargeCharacteristic.Invariant.ReductionInitialForm
import LargeCharacteristic.LimitLemma.TraceMap
import LargeCharacteristic.SeriesDescent

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma MvPowerSeries
open scoped ENNReal NNReal

section Series

variable {k : Type*} [Field k] {m : ℕ}

theorem reductionLift_fix_tailEmb (ψ : MvPowerSeries (Fin (m + 2)) k ≃ₐ[k] MvPowerSeries (Fin (m + 2)) k)
    (hψ : ∀ j : Fin (m + 1), ψ (X j.succ) = X j.succ) (h : MvPowerSeries (Fin (m + 1)) k) :
    ψ (tailEmb k (m + 1) h) = tailEmb k (m + 1) h := by
  have hm : ∀ s, constantCoeff (ψ (X s : MvPowerSeries (Fin (m + 2)) k)) = 0 := fun s => by
    have h1 := FormalInverseFunction.algEquiv_mem_pow ψ (n := 1)
      (g := (X s : MvPowerSeries (Fin (m + 2)) k)) (by rw [pow_one]; exact X_mem_seriesMaximalIdeal s)
    rw [pow_one, mem_seriesMaximalIdeal] at h1
    exact h1
  have hsub : HasSubst (fun s => ψ (X s : MvPowerSeries (Fin (m + 2)) k)) :=
    hasSubst_of_constantCoeff_zero hm
  show ψ (MvPowerSeries.rename Fin.succ h) = MvPowerSeries.rename Fin.succ h
  rw [SeriesDescent.algEquiv_eq_subst ψ, MvPowerSeries.rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp Fin.succ) hsub]
  congr 1
  funext j
  simp only [Function.comp, subst_X hsub, hψ j]

theorem reductionLift_coeff_single_mul {σ : Type*} [Fintype σ] {z : MvPowerSeries σ k}
    (hz : constantCoeff z = 0) (u : MvPowerSeries σ k) (s : σ) :
    coeff (Finsupp.single s 1) (z * u) = coeff (Finsupp.single s 1) z * constantCoeff u := by
  have h1 : z * u = z * C (constantCoeff u) + z * (u - C (constantCoeff u)) := by ring
  have h2 : z * (u - C (constantCoeff u)) ∈ seriesMaximalIdeal σ k ^ 2 := by
    rw [pow_two]
    refine Ideal.mul_mem_mul (mem_seriesMaximalIdeal.2 hz) (mem_seriesMaximalIdeal.2 ?_)
    simp
  rw [h1, map_add, coeff_mul_C,
    SeriesDescent.coeff_eq_zero_of_mem_pow h2 (by simp [Finsupp.degree_single]), add_zero]

theorem reductionLift_factor (z : MvPowerSeries (Fin (m + 2)) k) (hz0 : constantCoeff z = 0)
    (hz1 : coeff (Finsupp.single 0 1) z = 1) :
    ∃ c : MvPowerSeries (Fin (m + 1)) k, constantCoeff c = 0 ∧
      ∃ U : (MvPowerSeries (Fin (m + 2)) k)ˣ,
        z = (U : MvPowerSeries (Fin (m + 2)) k) * (X 0 - tailEmb k (m + 1) c) := by
  classical
  set Y : Fin (m + 2) → MvPowerSeries (Fin (m + 2)) k := Fin.cons z fun j => X j.succ with hY
  have hpar : IsParameters Y := by
    refine ⟨fun s => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) s
      · simpa [hY] using mem_seriesMaximalIdeal.2 hz0
      · simpa [hY] using X_mem_seriesMaximalIdeal (σ := Fin (m + 2)) (k := k) j.succ
    · have hfun : (fun s => linearPart (Y s)) =
          Fin.cons (linearPart z) (fun j => (Pi.basisFun k (Fin (m + 2))) j.succ) := by
        funext s
        refine Fin.cases ?_ (fun j => ?_) s
        · simp [hY]
        · simp only [hY, Fin.cons_succ, Pi.basisFun_apply, linearPart_X]
      rw [hfun, linearIndependent_finCons]
      refine ⟨(Pi.basisFun k (Fin (m + 2))).linearIndependent.comp _ (Fin.succ_injective _), ?_⟩
      intro hmem
      have h1 : ∀ v ∈ Submodule.span k (Set.range fun j : Fin (m + 1) =>
          (Pi.basisFun k (Fin (m + 2))) j.succ), v 0 = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          simp [Pi.basisFun_apply, Fin.succ_ne_zero]
        | zero => rfl
        | add x y _ _ hx hy => simp [hx, hy]
        | smul c x _ hx => simp [hx]
      have h2 := h1 _ hmem
      rw [linearPart] at h2
      rw [hz1] at h2
      exact one_ne_zero h2
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable Y).1 hpar
  set ψ := φ.symm with hψdef
  have hψ0 : ψ (X 0) = z := by
    rw [hψdef, AlgEquiv.symm_apply_eq, ← hφ 0]
    simp [hY]
  have hψs : ∀ j : Fin (m + 1), ψ (X j.succ) = X j.succ := fun j => by
    rw [hψdef, AlgEquiv.symm_apply_eq]
    have := hφ j.succ
    simp only [hY, Fin.cons_succ] at this
    exact this.symm

  set h := φ (X 0) with hh
  set h₀ : MvPowerSeries (Fin (m + 1)) k := fun β =>
    coeff (Finsupp.embDomain (Fin.succEmb (m + 1)) β) h with hh₀
  set h₁ : MvPowerSeries (Fin (m + 2)) k := fun d => coeff (d + Finsupp.single 0 1) h with hh₁
  have hsplit : h = X 0 * h₁ + tailEmb k (m + 1) h₀ := by
    ext d
    rw [map_add]
    by_cases hd : d 0 = 0
    ·
      have hdr : d ∈ Set.range (Finsupp.mapDomain (Fin.succ : Fin (m + 1) → Fin (m + 2))) := by
        refine ⟨Finsupp.comapDomain Fin.succ d (Fin.succ_injective _).injOn, ?_⟩
        ext t
        refine Fin.cases ?_ (fun j => ?_) t
        · rw [Finsupp.mapDomain_of_notMem_range, hd]
          rintro ⟨j, hj⟩
          exact Fin.succ_ne_zero j hj
        · rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective _), Finsupp.comapDomain_apply]
      obtain ⟨β, rfl⟩ := hdr
      have hβ : Finsupp.mapDomain Fin.succ β = Finsupp.embDomain (Fin.succEmb (m + 1)) β := by
        rw [Finsupp.embDomain_eq_mapDomain]
        rfl
      rw [hβ]
      have hX : coeff (Finsupp.embDomain (Fin.succEmb (m + 1)) β) (X 0 * h₁) = 0 := by
        rw [X, coeff_monomial_mul, if_neg]
        intro hle
        have := hle 0
        rw [Finsupp.single_eq_same] at this
        rw [← hβ, Finsupp.mapDomain_of_notMem_range] at this
        · omega
        · rintro ⟨j, hj⟩
          exact Fin.succ_ne_zero j hj
      rw [hX, zero_add]
      exact (coeff_embDomain_rename (Fin.succEmb (m + 1)) h₀ β).symm
    · have hX : coeff d (X 0 * h₁) = coeff d h := by
        rw [X, coeff_monomial_mul, if_pos, one_mul]
        · show coeff (d - Finsupp.single 0 1 + Finsupp.single 0 1) h = _
          rw [tsub_add_cancel_of_le]
          intro t
          refine Fin.cases ?_ (fun j => ?_) t
          · simp only [Finsupp.single_eq_same]
            omega
          · simp [Fin.succ_ne_zero]
        · intro t
          refine Fin.cases ?_ (fun j => ?_) t
          · simp only [Finsupp.single_eq_same]
            omega
          · simp [Fin.succ_ne_zero]
      have hT : coeff d (tailEmb k (m + 1) h₀) = 0 := by
        refine coeff_rename_eq_zero _ _ ?_
        rintro ⟨x, hx⟩
        apply hd
        rw [← hx, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j hj
      rw [hX, hT, add_zero]
  have hkey : X 0 - tailEmb k (m + 1) h₀ = z * ψ h₁ := by
    have h1 : ψ h = X 0 := by rw [hh, hψdef, AlgEquiv.symm_apply_apply]
    rw [hsplit, map_add, map_mul, hψ0, reductionLift_fix_tailEmb ψ hψs] at h1
    rw [← h1]
    ring
  have hu : constantCoeff (ψ h₁) = 1 := by
    have h1 := congrArg (coeff (Finsupp.single 0 1)) hkey
    rw [reductionLift_coeff_single_mul hz0, hz1, one_mul, map_sub, coeff_X, if_pos rfl] at h1
    have h2 : coeff (Finsupp.single 0 1) (tailEmb k (m + 1) h₀) = 0 := by
      refine coeff_rename_eq_zero _ _ ?_
      rintro ⟨x, hx⟩
      have h3 : (Finsupp.mapDomain Fin.succ x : Fin (m + 2) →₀ ℕ) 0 =
          (Finsupp.single (0 : Fin (m + 2)) 1 : Fin (m + 2) →₀ ℕ) 0 := by rw [hx]
      rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_same] at h3
      · exact zero_ne_one h3
      · rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j hj
    rw [h2, sub_zero] at h1
    exact h1.symm
  have hunit : IsUnit (ψ h₁) := by
    rw [isUnit_iff_constantCoeff, hu]
    exact isUnit_one
  refine ⟨h₀, ?_, hunit.unit⁻¹, ?_⟩
  · have h1 := congrArg constantCoeff hkey
    rw [map_sub, map_mul, hz0, zero_mul, constantCoeff_X] at h1
    have h2 : constantCoeff (tailEmb k (m + 1) h₀) = constantCoeff h₀ :=
      constantCoeff_rename _ _
    rw [h2] at h1
    linear_combination -h1
  · rw [hkey, mul_comm z (ψ h₁), ← mul_assoc, hunit.val_inv_mul, one_mul]

end Series

section Centres

variable {k : Type*} [Field k] {m : ℕ}

def reductionLiftCentre (C : Centre (Fin (m + 1)) k) (a : MvPowerSeries (Fin (m + 1)) k)
    (ha : constantCoeff a = 0) (s₀ : ℝ) (hs₀ : 0 ≤ s₀) : Centre (Fin (m + 2)) k :=
  ⟨Fin.cons (X 0 - tailEmb k (m + 1) a) (fun l => tailEmb k (m + 1) (C.Y l)), Fin.cons s₀ C.w,
    isParameters_cons_sub C.isParameters ha, by
      intro s
      refine Fin.cases ?_ (fun j => ?_) s
      · simpa using hs₀
      · simpa using C.nonneg j⟩

def reductionLiftEval (a : MvPowerSeries (Fin (m + 1)) k) (ha : constantCoeff a = 0) :
    MvPowerSeries (Fin (m + 2)) k →ₐ[k] MvPowerSeries (Fin (m + 1)) k :=
  substAlgHom (a := (Fin.cons a X : Fin (m + 2) → MvPowerSeries (Fin (m + 1)) k))
    (hasSubst_of_constantCoeff_zero fun s => by
      refine Fin.cases ?_ (fun j => ?_) s
      · simpa using ha
      · simp)

theorem reductionLiftEval_hasSubst (a : MvPowerSeries (Fin (m + 1)) k) (ha : constantCoeff a = 0) :
    HasSubst (Fin.cons a X : Fin (m + 2) → MvPowerSeries (Fin (m + 1)) k) :=
  hasSubst_of_constantCoeff_zero fun s => by
    refine Fin.cases ?_ (fun j => ?_) s
    · simpa using ha
    · simp

theorem reductionLiftEval_tailEmb (a : MvPowerSeries (Fin (m + 1)) k) (ha : constantCoeff a = 0)
    (g : MvPowerSeries (Fin (m + 1)) k) : reductionLiftEval a ha (tailEmb k (m + 1) g) = g := by
  simp only [reductionLiftEval, coe_substAlgHom]
  change subst _ (MvPowerSeries.rename Fin.succ g) = g
  rw [MvPowerSeries.rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp Fin.succ) (reductionLiftEval_hasSubst a ha)]
  have : (fun s => subst (Fin.cons a X : Fin (m + 2) → MvPowerSeries (Fin (m + 1)) k)
      ((X ∘ Fin.succ : Fin (m + 1) → MvPowerSeries (Fin (m + 2)) k) s)) = X := by
    funext s
    simp [subst_X (reductionLiftEval_hasSubst a ha)]
  rw [this, subst_self]
  rfl

theorem reductionLiftEval_X0 (a : MvPowerSeries (Fin (m + 1)) k) (ha : constantCoeff a = 0) :
    reductionLiftEval a ha (X 0) = a := by
  simp only [reductionLiftEval, coe_substAlgHom]
  rw [subst_X (reductionLiftEval_hasSubst a ha)]
  rfl

theorem reductionLiftCentre_value_tailEmb (C : Centre (Fin (m + 1)) k)
    (a : MvPowerSeries (Fin (m + 1)) k) (ha : constantCoeff a = 0) (s₀ : ℝ) (hs₀ : 0 ≤ s₀)
    (g : MvPowerSeries (Fin (m + 1)) k) :
    (reductionLiftCentre C a ha s₀ hs₀).value (tailEmb k (m + 1) g) = C.value g := by
  classical
  set V0 := reductionLiftCentre C a ha s₀ hs₀ with hV0
  apply le_antisymm
  ·
    have hmap : ∀ c : ℝ, Ideal.map (reductionLiftEval a ha) (V0.ideal c) ≤ C.ideal c := by
      intro c
      rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      have hprod : reductionLiftEval a ha (familyMonomial V0.Y d) =
          (reductionLiftEval a ha (V0.Y 0)) ^ d 0 *
            ∏ l : Fin (m + 1), (C.Y l) ^ d l.succ := by
        rw [familyMonomial, map_prod, Fin.prod_univ_succ]
        congr 1
        · rw [map_pow]
        · refine Finset.prod_congr rfl fun l _ => ?_
          rw [map_pow]
          congr 1
          show reductionLiftEval a ha (tailEmb k (m + 1) (C.Y l)) = C.Y l
          exact reductionLiftEval_tailEmb a ha _
      have hY0 : reductionLiftEval a ha (V0.Y 0) = 0 := by
        show reductionLiftEval a ha (X 0 - tailEmb k (m + 1) a) = 0
        rw [map_sub, reductionLiftEval_X0, reductionLiftEval_tailEmb, sub_self]
      rw [SetLike.mem_coe, hprod, hY0]
      by_cases hd0 : d 0 = 0
      · rw [hd0, pow_zero, one_mul]
        have h1 : ∏ l : Fin (m + 1), C.Y l ^ d l.succ =
            familyMonomial C.Y (Finsupp.comapDomain Fin.succ d (Fin.succ_injective _).injOn) := by
          rw [familyMonomial]
          rfl
        rw [h1]
        refine C.familyMonomial_mem_ideal (le_trans hd (le_of_eq ?_))
        rw [exponentWeight, exponentWeight, Fin.sum_univ_succ, hd0]
        simp [hV0, reductionLiftCentre]
      · rw [zero_pow hd0, zero_mul]
        exact Ideal.zero_mem _
    refine iSup₂_le fun c hc => C.le_value ?_
    have := hmap c (Ideal.mem_map_of_mem _ hc)
    rwa [reductionLiftEval_tailEmb] at this
  · have hmap : ∀ c : ℝ, Ideal.map (tailEmb k (m + 1)) (C.ideal c) ≤ V0.ideal c := by
      intro c
      rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      have h1 : tailEmb k (m + 1) (familyMonomial C.Y β) =
          familyMonomial V0.Y (Finsupp.embDomain (Fin.succEmb (m + 1)) β) := by
        rw [familyMonomial, familyMonomial, map_prod]
        have h0 : Finsupp.embDomain (Fin.succEmb (m + 1)) β 0 = 0 := by
          refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
          rintro ⟨j, hj⟩
          exact Fin.succ_ne_zero j hj
        conv_rhs => rw [Fin.prod_univ_succ]
        rw [h0, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun l _ => ?_
        have hs : Finsupp.embDomain (Fin.succEmb (m + 1)) β l.succ = β l :=
          Finsupp.embDomain_apply_self (Fin.succEmb (m + 1)) β l
        rw [map_pow, hs]
        rfl
      rw [SetLike.mem_coe, h1]
      refine V0.familyMonomial_mem_ideal (le_trans hβ (le_of_eq ?_))
      rw [exponentWeight, exponentWeight]
      conv_rhs => rw [Fin.sum_univ_succ]
      have h0 : Finsupp.embDomain (Fin.succEmb (m + 1)) β 0 = 0 := by
        refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
        rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j hj
      simp only [h0, Nat.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hs : Finsupp.embDomain (Fin.succEmb (m + 1)) β l.succ = β l :=
        Finsupp.embDomain_apply_self (Fin.succEmb (m + 1)) β l
      rw [hs]
      rfl
    refine iSup₂_le fun c hc => V0.le_value ?_
    exact hmap c (Ideal.mem_map_of_mem _ hc)

theorem reductionLift_mem_span_of_mem {n : ℕ} (C : Centre (Fin n) k) {g : MvPowerSeries (Fin n) k}
    (hg : g ∈ seriesMaximalIdeal (Fin n) k) : g ∈ Ideal.span (Set.range C.Y) := by
  classical
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  set O := reductionRoots_ordCentre C with hO
  have hφO : ∀ s, φ (O.Y s) = X s := hφ
  have h1 : g ∈ O.ideal 1 := by
    rw [O.mem_ideal_iff hφO]
    intro b hb
    have hcc : constantCoeff (φ g) = 0 := by
      have h2 := FormalInverseFunction.algEquiv_mem_pow φ (n := 1) (by rw [pow_one]; exact hg)
      rw [pow_one, mem_seriesMaximalIdeal] at h2
      exact h2
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hb (by rw [coeff_zero_eq_constantCoeff_apply, hcc])
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
      by_contra h
      push Not at h
      exact hb0 (Finsupp.ext h)
    have h3 : (1 : ℝ) ≤ (b s : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hs
    refine le_trans h3 ?_
    rw [exponentWeight]
    have := Finset.single_le_sum (f := fun t => (b t : ℝ) * O.w t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (O.nonneg t)) (Finset.mem_univ s)
    simpa [hO, reductionRoots_ordCentre] using this
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨b, hb, rfl⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp [exponentWeight] at hb
    linarith
  obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
    by_contra h
    push Not at h
    exact hb0 (Finsupp.ext h)
  have hsplit : b = Finsupp.single s 1 + (b - Finsupp.single s 1) := by
    ext t
    by_cases hts : t = s
    · subst hts
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [Ne.symm hts]
  rw [SetLike.mem_coe, hsplit, familyMonomial_add, familyMonomial_single]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, rfl⟩)

end Centres

section PureIdeal

variable {k : Type*} [Field k] {m : ℕ}

def reductionLiftPure : Ideal (MvPowerSeries (Fin (m + 2)) k) where
  carrier := {h | ∀ j : ℕ, coeff (Finsupp.single 0 j) h = 0}
  add_mem' ha hb j := by simp [ha j, hb j]
  zero_mem' j := by simp
  smul_mem' c h hh j := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h2 : q.2 = Finsupp.single 0 (q.2 0) := by
      ext t
      refine Fin.cases ?_ (fun l => ?_) t
      · simp
      · have := congrArg (fun d : Fin (m + 2) →₀ ℕ => d l.succ) hq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          (Fin.succ_ne_zero l).symm, if_false] at this
        simp only [Finsupp.single_apply, (Fin.succ_ne_zero l).symm, if_false]
        omega
    rw [h2, hh, mul_zero]

theorem reductionLift_X_succ_mem_pure (l : Fin (m + 1)) :
    (X l.succ : MvPowerSeries (Fin (m + 2)) k) ∈ reductionLiftPure (k := k) := by
  intro j
  rw [coeff_X, if_neg]
  intro h
  have := congrArg (fun d : Fin (m + 2) →₀ ℕ => d l.succ) h
  simp at this

end PureIdeal

section Values

variable {σ k : Type*} [Fintype σ] [Field k]

theorem reductionLift_value_pow (C : Centre σ k) (g : MvPowerSeries σ k) (n : ℕ) :
    C.value (g ^ n) = n * C.value g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, C.value_mul, ih]
    push_cast
    ring

theorem reductionLift_value_prod (C : Centre σ k) {ι : Type*} (s : Finset ι)
    (g : ι → MvPowerSeries σ k) : C.value (∏ j ∈ s, g j) = ∑ j ∈ s, C.value (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, C.value_mul, ih, Finset.sum_insert ha]

theorem reductionLift_le_value_sum (C : Centre σ k) {ι : Type*} (s : Finset ι)
    (g : ι → MvPowerSeries σ k) (c : ℝ≥0∞) (h : ∀ j ∈ s, c ≤ C.value (g j)) :
    c ≤ C.value (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (C.min_value_le_value_add _ _)

theorem reductionLift_value_neg (C : Centre σ k) (g : MvPowerSeries σ k) :
    C.value (-g) = C.value g := by
  have h1 : C.value (-1 : MvPowerSeries σ k) = 0 := by
    have h2 : C.value ((-1 : MvPowerSeries σ k) * -1) = 0 := by rw [neg_one_mul, neg_neg, C.value_one]
    rw [C.value_mul] at h2
    exact (add_eq_zero.1 h2).1
  rw [neg_eq_neg_one_mul, C.value_mul, h1, zero_add]

theorem reductionLift_value_unit (C : Centre σ k) (U : (MvPowerSeries σ k)ˣ) (g : MvPowerSeries σ k) :
    C.value g ≤ C.value ((U : MvPowerSeries σ k) * g) := by
  rw [C.value_mul]
  exact le_add_self

end Values

section UbarProducts

variable {p n : ℕ}

universe u

theorem reductionLift_ubar_pow (S : Setting.{u} p n) (hw : ∀ i, 0 < S.centre.w i) (g : S.Ser)
    (N : ℕ) : N * S.ubar g ≤ S.ubar (g ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    refine le_trans ?_ (S.ubar_add_ubar_le_ubar_mul hw _ _)
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add ih le_rfl

theorem reductionLift_ubar_prod (S : Setting.{u} p n) (hw : ∀ i, 0 < S.centre.w i) {ι : Type*}
    (s : Finset ι) (g : ι → S.Ser) : ∑ j ∈ s, S.ubar (g j) ≤ S.ubar (∏ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (add_le_add le_rfl ih) (S.ubar_add_ubar_le_ubar_mul hw _ _)

theorem reductionLift_ubar_unit (S : Setting.{u} p n) (hw : ∀ i, 0 < S.centre.w i)
    (U : (S.Ser)ˣ) (g : S.Ser) : S.ubar g ≤ S.ubar ((U : S.Ser) * g) :=
  le_trans (le_add_self) (S.ubar_add_ubar_le_ubar_mul hw _ _)

end UbarProducts

section LinearCoefficient

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]

theorem reductionLift_coeff_single_algEquiv (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k)
    {z : MvPowerSeries σ k} (hz : constantCoeff z = 0) (t : σ) :
    coeff (Finsupp.single t 1) (ψ z) =
      ∑ s, linearPart z s * coeff (Finsupp.single t 1) (ψ (X s)) := by
  classical
  set L : MvPowerSeries σ k := ∑ s, C (linearPart z s) * X s with hL
  have hLlin : linearPart L = linearPart z := by
    funext u
    simp only [hL, linearPart, map_sum, coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (Finsupp.single_left_injective one_ne_zero h).symm), mul_zero]
    · simp
  have hr : z - L ∈ seriesMaximalIdeal σ k ^ 2 := by
    refine FormalInverseFunction.mem_sq_of_linearPart_eq_zero ?_ ?_
    · refine Ideal.sub_mem _ (mem_seriesMaximalIdeal.2 hz) (Ideal.sum_mem _ fun s _ => ?_)
      exact Ideal.mul_mem_left _ _ (X_mem_seriesMaximalIdeal s)
    · have e : linearPart (z - L) = linearPart z - linearPart L :=
        map_sub (linearPartMap σ k) _ _
      rw [e, hLlin, sub_self]
  have hr' := FormalInverseFunction.algEquiv_mem_pow ψ hr
  have h0 := SeriesDescent.coeff_eq_zero_of_mem_pow hr'
    (e := Finsupp.single t 1) (by simp [Finsupp.degree_single])
  rw [map_sub, map_sub, sub_eq_zero] at h0
  rw [h0, hL, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hC : ψ (C (linearPart z s)) = C (linearPart z s) := ψ.commutes _
  rw [map_mul, hC, coeff_C_mul]

end LinearCoefficient

section Arithmetic

theorem reductionLift_ofReal_div (L c : ℝ) (hc : 0 ≤ c) (Q : ℕ) (hQ : 0 < Q) (x : ℝ≥0∞)
    (h : ENNReal.ofReal L ≤ (Q : ℝ≥0∞) * x + ENNReal.ofReal c) :
    ENNReal.ofReal ((L - c) / Q) ≤ x := by
  by_cases htop : x = ⊤
  · rw [htop]
    exact le_top
  have hx : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal htop).symm
  have hu0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [hx, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) hc,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [hx]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hQr]
  linarith

variable {σ k : Type*} [Fintype σ] [Field k]

theorem reductionLift_value_H (V0 : Centre σ k) {ι : Type*} [Fintype ι]
    (y fP : MvPowerSeries σ k) (T : ι → MvPowerSeries σ k) (s Q N : ℕ) (α γ : ℝ) (β : ι → ℝ)
    (hα : 0 ≤ α) (hβ : ∀ l, 0 ≤ β l) (hγ : 0 ≤ γ)
    (hy : ENNReal.ofReal α ≤ V0.value y) (hT : ∀ l, ENNReal.ofReal (β l) ≤ V0.value (T l))
    (hf : ENNReal.ofReal γ ≤ V0.value fP) :
    ENNReal.ofReal ((s : ℝ) * α + ((Q - 1 : ℕ) : ℝ) * ∑ l, β l + (N : ℝ) * γ) ≤
      V0.value (y ^ s * (∏ l, T l ^ (Q - 1)) * fP ^ N) := by
  have hsum0 : 0 ≤ ∑ l, β l := Finset.sum_nonneg fun l _ => hβ l
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun l _ => hβ l), Finset.mul_sum,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [V0.value_mul, V0.value_mul, reductionLift_value_pow, reductionLift_value_prod,
    reductionLift_value_pow]
  refine add_le_add (add_le_add (by gcongr) (Finset.sum_le_sum fun l _ => ?_)) (by gcongr)
  rw [reductionLift_value_pow]
  gcongr
  exact hT l

end Arithmetic

theorem reductionLift_coeff_single_zero_tailEmb {k : Type*} [Field k] {m : ℕ}
    (x : MvPowerSeries (Fin (m + 1)) k) :
    coeff (Finsupp.single 0 1) (tailEmb k (m + 1) x) = 0 := by
  refine coeff_rename_eq_zero _ _ ?_
  rintro ⟨d, hd⟩
  have h3 : (Finsupp.mapDomain Fin.succ d : Fin (m + 2) →₀ ℕ) 0 =
      (Finsupp.single (0 : Fin (m + 2)) 1 : Fin (m + 2) →₀ ℕ) 0 := by rw [hd]
  rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_same] at h3
  · exact zero_ne_one h3
  · rintro ⟨j, hj⟩
    exact Fin.succ_ne_zero j hj

variable {p : ℕ} [Fact p.Prime]

universe u

theorem reductionLift_eval₂_taylor {m : ℕ} {k : Type*} [Field k]
    (f₀ : Polynomial (MvPowerSeries (Fin (m + 1)) k)) (a : MvPowerSeries (Fin (m + 1)) k) :
    f₀.eval₂ (tailEmb k (m + 1)).toRingHom (X 0) =
      (Polynomial.taylor a f₀).eval₂ (tailEmb k (m + 1)).toRingHom (X 0 - tailEmb k (m + 1) a) := by
  rw [← Polynomial.eval_map, ← Polynomial.eval_map, Polynomial.map_taylor, Polynomial.taylor_eval]
  congr 1
  show _ = X 0 - tailEmb k (m + 1) a + tailEmb k (m + 1) a
  ring

theorem reductionLift_exists {m : ℕ} {ι : Type*} (S : Setting.{u} p (m + 1))
    (hw : ∀ s, 0 < S.centre.w s) (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass)
    (i : ι) (ct : S.BB) (hint : IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → MvPowerSeries.constantCoeff ct * y ≠ 1)
    (hnuK : (F.deg : ℝ≥0∞) ≤ (plusSetting S ct hint hnu).nuK
      (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (MvPowerSeries.X 0) (F.f i)))
    (hub : ∀ h : S.Ser, S.ubar h ≤ (plusSetting S ct hint hnu).ubar (tailEmb S.k (m + 1) h))
    (V : Centre (Fin (m + 1)) S.k) (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (a : S.Ser) (ha0 : MvPowerSeries.constantCoeff a = 0) (s₀ : ℝ) (hs₀ : 0 < s₀)
    (hroots : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      (s₀ : WithTop ℝ) ≤ ν (θ - algebraMap S.Ser (RootClosure S.Ser) a))
    (e : ℕ) (he : F.deg ≤ p ^ e) :
    ∃ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 ∧
      (s₀ : WithTop ℝ) ≤ centreValuation (reductionShift V Z hZ) a' ∧
      ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
        (plusSetting S ct hint hnu).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) (a + a')) := by
  classical
  have hpr : p.Prime := Fact.out
  set Sp := plusSetting S ct hint hnu with hSp
  have hwSp : ∀ s, 0 < Sp.centre.w s := by
    intro s
    refine Fin.cases ?_ (fun j => ?_) s
    · show (0 : ℝ) < (Fin.cons (1 : ℝ) S.centre.w : Fin (m + 2) → ℝ) 0
      simp
    · show (0 : ℝ) < (Fin.cons (1 : ℝ) S.centre.w : Fin (m + 2) → ℝ) j.succ
      simpa using hw j
  set Q := p ^ e with hQ
  have hQpos : 0 < Q := pow_pos hpr.pos e
  set μ := F.deg with hμ
  have hμpos : 0 < μ := F.deg_pos
  set N := (2 * Q - 1) / μ with hN
  set s := (2 * Q - 1) % μ with hs
  have hsμ : s < μ := Nat.mod_lt _ hμpos
  have hsN : s + N * μ = 2 * Q - 1 := by
    rw [hs, hN, Nat.mul_comm ((2 * Q - 1) / μ) μ]
    exact Nat.mod_add_div _ _
  set f₀ := (F.f i).map S.red with hf₀
  set fP := f₀.eval₂ (tailEmb S.k (m + 1)).toRingHom (X 0) with hfP
  set y : MvPowerSeries (Fin (m + 2)) S.k := X 0 - tailEmb S.k (m + 1) a with hy
  set T : Fin (m + 1) → MvPowerSeries (Fin (m + 2)) S.k := fun l => tailEmb S.k (m + 1) (V.Y l)
    with hT
  set Ypar : Fin (m + 2) → MvPowerSeries (Fin (m + 2)) S.k := Fin.cons y T with hYpar
  have hpar : IsParameters Ypar := isParameters_cons_sub V.isParameters ha0
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable Ypar).1 hpar
  set ψ := φ.symm with hψdef
  have hψ : ∀ s, ψ (X s) = Ypar s := fun s => by
    rw [hψdef, AlgEquiv.symm_apply_eq, hφ]
  set H := y ^ s * (∏ l, T l ^ (Q - 1)) * fP ^ N with hH
  obtain ⟨ℓ₀, hℓ₀, hℓ₀1⟩ := exists_traceFunctional_ne_zero (k := S.k) e (one_ne_zero)
  set ℓ : S.k →+ S.k := (AddMonoidHom.mulLeft (ℓ₀ 1)⁻¹).comp ℓ₀ with hℓdef
  have hℓ : ∀ x c : S.k, ℓ (x ^ (p ^ e) * c) = x * ℓ c := by
    intro x c
    simp only [hℓdef, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft, hℓ₀]
    ring
  have hℓ1 : ℓ 1 = 1 := by
    simp only [hℓdef, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]
    exact inv_mul_cancel₀ hℓ₀1
  set y₁ := traceMap Q ℓ ψ H with hy₁

  have hufP : (μ : ℝ≥0∞) ≤ Sp.ubar fP := by
    set g := Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (MvPowerSeries.X 0)
      (F.f i) with hg
    have hred : Sp.red g = fP := by
      show MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) g = fP
      rw [hg, Polynomial.hom_eval₂, hfP, hf₀, Polynomial.eval₂_map]
      have hcomp : (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) :
          MvPowerSeries (Fin (m + 2)) (PowerSeries S.k) →+* MvPowerSeries (Fin (m + 2)) S.k).comp
            (tailEmb (PowerSeries S.k) (m + 1)).toRingHom =
          (tailEmb S.k (m + 1)).toRingHom.comp S.red := by
        ext1 x
        show MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k))
            (MvPowerSeries.rename Fin.succ x) =
          MvPowerSeries.rename Fin.succ (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) x)
        exact (MvPowerSeries.rename_map _ _ _).symm
      have hX : (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) :
          MvPowerSeries (Fin (m + 2)) (PowerSeries S.k) →+* MvPowerSeries (Fin (m + 2)) S.k)
            (MvPowerSeries.X 0) = X 0 := MvPowerSeries.map_X _ _
      rw [hcomp, hX]
    have hmem : Sp.io g ∈ Sp.centre.ideal μ :=
      SeriesDescent.mem_ideal_of_le_value _ (by rw [ENNReal.ofReal_natCast]; exact hnuK)
    have hF : Sp.red g ∈ Sp.Fbar (μ : ℝ≥0) := Ideal.mem_map_of_mem _ hmem
    rw [← hred]
    exact le_iSup₂ (f := fun (c : ℝ≥0) (_ : Sp.red g ∈ Sp.Fbar c) => (c : ℝ≥0∞)) (μ : ℝ≥0) hF

  set be : Fin (m + 1) → ℝ := fun l => (S.ubar (V.Y l)).toReal with hbedef
  have hVY0 : ∀ l, V.Y l ≠ 0 := by
    intro l h0
    have h1 := V.isParameters.linearIndependent.ne_zero l
    apply h1
    rw [h0]
    funext t
    simp [linearPart]
  have hbe : ∀ l, S.ubar (V.Y l) = ENNReal.ofReal (be l) := fun l => by
    rw [hbedef, ENNReal.ofReal_toReal (S.ubar_ne_top (hVY0 l))]
  have hbe0 : ∀ l, 0 ≤ be l := fun l => ENNReal.toReal_nonneg
  have hQ1 : 1 ≤ Q := hQpos
  have hubH : ENNReal.ofReal (((Q : ℝ) - 1) * ∑ l, be l + (N : ℝ) * μ) ≤ Sp.ubar H := by
    have hL : ENNReal.ofReal (((Q : ℝ) - 1) * ∑ l, be l + (N : ℝ) * μ) =
        ∑ l, ((Q - 1 : ℕ) : ℝ≥0∞) * S.ubar (V.Y l) + (N : ℝ≥0∞) * μ := by
      have h1 : ((Q : ℝ) - 1) = ((Q - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hQ1, Nat.cast_one]
      rw [ENNReal.ofReal_add (by rw [h1]; positivity) (by positivity), h1,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun l _ => hbe0 l), Finset.mul_sum,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hbe l]
    rw [hL]
    have h1 : ∑ l, ((Q - 1 : ℕ) : ℝ≥0∞) * S.ubar (V.Y l) ≤ Sp.ubar (∏ l, T l ^ (Q - 1)) := by
      refine le_trans (Finset.sum_le_sum fun l _ => ?_) (reductionLift_ubar_prod Sp hwSp _ _)
      refine le_trans ?_ (reductionLift_ubar_pow Sp hwSp _ _)
      gcongr
      exact hub (V.Y l)
    have h2 : (N : ℝ≥0∞) * μ ≤ Sp.ubar (fP ^ N) :=
      le_trans (by gcongr) (reductionLift_ubar_pow Sp hwSp _ _)
    have h3 : Sp.ubar (∏ l, T l ^ (Q - 1)) ≤ Sp.ubar (y ^ s * ∏ l, T l ^ (Q - 1)) :=
      le_trans le_add_self (Sp.ubar_add_ubar_le_ubar_mul hwSp _ _)
    rw [hH]
    exact le_trans (add_le_add (h1.trans h3) h2) (Sp.ubar_add_ubar_le_ubar_mul hwSp _ _)
  have htr : Sp.ubar H ≤ (Q : ℝ≥0∞) * Sp.ubar y₁ +
      ENNReal.ofReal (((Q : ℝ) - 1) * ∑ j, Sp.centre.w j) :=
    Sp.ubar_le_traceMap hwSp e ℓ hℓ hpar ψ hψ H
  have hsumSp : ∑ j, Sp.centre.w j = 1 + ∑ l, S.centre.w l := by
    show ∑ j, (Fin.cons (1 : ℝ) S.centre.w : Fin (m + 2) → ℝ) j = _
    rw [Fin.sum_univ_succ]
    simp
  rw [hsumSp] at htr
  have hA : ENNReal.ofReal (1 - S.defect V.Y - (μ : ℝ) / (Q : ℝ)) ≤ Sp.ubar y₁ := by
    by_cases htop : Sp.ubar y₁ = ⊤
    · rw [htop]
      exact le_top
    set u := (Sp.ubar y₁).toReal with hu
    have hu' : Sp.ubar y₁ = ENNReal.ofReal u := by rw [hu, ENNReal.ofReal_toReal htop]
    have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
    have hc0 : 0 ≤ ((Q : ℝ) - 1) * (1 + ∑ l, S.centre.w l) := by
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
      have : 0 ≤ ∑ l, S.centre.w l := Finset.sum_nonneg fun l _ => (hw l).le
      positivity
    have h1 := hubH.trans htr
    rw [hu', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) hc0,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    rw [hu']
    refine ENNReal.ofReal_le_ofReal ?_
    have hNμ : (2 * Q : ℝ) ≤ (N : ℝ) * μ + μ := by
      have : 2 * Q ≤ N * μ + μ := by omega
      exact_mod_cast this
    have hdef : S.defect V.Y = ∑ l, S.centre.w l - ∑ l, be l := rfl
    have key : (Q : ℝ) * (1 - S.defect V.Y - (μ : ℝ) / Q) ≤ Q * u := by
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hQr.ne', hdef]
      nlinarith
    exact le_of_mul_le_mul_left key hQr

  set C' := reductionShift V Z hZ with hC'
  set V0 := reductionLiftCentre C' a ha0 s₀ hs₀.le with hV0
  have hψV0 : ∀ s, ψ (X s) = V0.Y s := hψ
  set alg := algebraMap S.Ser (RootClosure S.Ser) with halg
  set g := Polynomial.taylor a f₀ with hgdef
  have hf₀m : f₀.Monic := (F.monic i).map _
  have hf₀deg : f₀.natDegree = μ := by rw [hf₀, (F.monic i).natDegree_map, F.natDegree_eq i]
  have hgdeg : g.natDegree = μ := by rw [hgdef, Polynomial.natDegree_taylor, hf₀deg]
  have hgmonic : g.Monic := by
    rw [Polynomial.Monic, hgdef, Polynomial.leadingCoeff_taylor]
    exact hf₀m
  set rts := (f₀.map alg).roots with hrts
  have hcard : Multiset.card rts = μ := by
    rw [hrts, IsAlgClosed.card_roots_eq_natDegree, hf₀m.natDegree_map, hf₀deg]
  have hsplit : f₀.map alg = (rts.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hf₀m.map alg)
      IsAlgClosed.card_roots_eq_natDegree).symm
  have hgmap : g.map alg = ((rts.map fun x => x - alg a).map
      fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [hgdef, Polynomial.map_taylor, hsplit, reductionInit_taylor_prod]
  have hgcoeff : ∀ j, j ≤ μ → ENNReal.ofReal (((μ - j : ℕ) : ℝ) * s₀) ≤ C'.value (g.coeff j) := by
    intro j hj
    have hc : Multiset.card (rts.map fun x => x - alg a) = μ := by rw [Multiset.card_map, hcard]
    have h1 := reductionInit_le_coeff_prod ν (rts.map fun x => x - alg a) s₀
      (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
        exact hroots z hz) (j := j) (by rw [hc]; exact hj)
    rw [hc, ← hgmap, Polynomial.coeff_map, hν, centreValuation_apply,
      reductionRoots_le_toWithTop_iff (by positivity)] at h1
    exact h1
  have hVy : ENNReal.ofReal s₀ ≤ V0.value y := V0.value_Y_ge 0
  have hVT : ∀ l, ENNReal.ofReal (V.w l + Z) ≤ V0.value (T l) := fun l => V0.value_Y_ge l.succ
  have hVf : ENNReal.ofReal ((μ : ℝ) * s₀) ≤ V0.value fP := by
    rw [hfP, reductionLift_eval₂_taylor f₀ a, ← hgdef, Polynomial.eval₂_eq_sum_range]
    refine reductionLift_le_value_sum V0 _ _ _ fun j hj => ?_
    rw [Finset.mem_range, hgdeg] at hj
    rw [V0.value_mul, reductionLift_value_pow]
    have h1 : V0.value ((tailEmb S.k (m + 1)).toRingHom (g.coeff j)) = C'.value (g.coeff j) :=
      reductionLiftCentre_value_tailEmb C' a ha0 s₀ hs₀.le (g.coeff j)
    rw [h1]
    have hj' : j ≤ μ := by omega
    refine le_trans ?_ (add_le_add (hgcoeff j hj') (by gcongr : (j : ℝ≥0∞) * ENNReal.ofReal s₀ ≤ j * V0.value y))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Nat.cast_sub hj']
    ring

  have hQ1' : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by rw [Nat.cast_sub hQ1, Nat.cast_one]
  have hwZ : ∀ l, 0 ≤ V.w l + Z := fun l => add_nonneg (hVw l).1.le hZ
  have hVH := reductionLift_value_H V0 y fP T s Q N s₀ ((μ : ℝ) * s₀) (fun l => V.w l + Z)
    hs₀.le hwZ (by positivity) hVy hVT hVf
  have hval := value_le_traceMap e ℓ hℓ V0 ψ hψV0 H
  have hsumV0 : ∑ j, V0.w j = s₀ + ∑ l, (V.w l + Z) := by
    show ∑ j, (Fin.cons s₀ C'.w : Fin (m + 2) → ℝ) j = _
    rw [Fin.sum_univ_succ]
    simp [hC', reductionShift]
  rw [hsumV0, ← hQ] at hval
  have hc0 : 0 ≤ ((Q : ℝ) - 1) * (s₀ + ∑ l, (V.w l + Z)) := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    have : 0 ≤ ∑ l, (V.w l + Z) := Finset.sum_nonneg fun l _ => hwZ l
    have : 0 ≤ s₀ := hs₀.le
    positivity
  have hB0 := reductionLift_ofReal_div _ _ hc0 Q hQpos _ (hVH.trans hval)
  have hB : ENNReal.ofReal s₀ ≤ V0.value y₁ := by
    refine le_trans (le_of_eq ?_) hB0
    congr 1
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
    have hsN' : (s : ℝ) + (N : ℝ) * μ = 2 * Q - 1 := by
      have : s + N * μ + 1 = 2 * Q := by omega
      have h2 : ((s + N * μ + 1 : ℕ) : ℝ) = ((2 * Q : ℕ) : ℝ) := by rw [this]
      push_cast at h2
      linarith
    rw [hQ1', eq_div_iff hQr.ne']
    linear_combination (-s₀) * hsN'

  have hφψ : ψ.symm = φ := by rw [hψdef, AlgEquiv.symm_symm]
  have hψy : ψ.symm y = X 0 := by
    rw [hφψ]
    have := hφ 0
    simpa [hYpar] using this
  have hψT : ∀ l, ψ.symm (T l) = X l.succ := fun l => by
    rw [hφψ]
    have := hφ l.succ
    simpa [hYpar] using this
  have hPureT : ∀ x ∈ Ideal.span (Set.range V.Y),
      ψ.symm (tailEmb S.k (m + 1) x) ∈ reductionLiftPure (k := S.k) (m := m) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rw [show tailEmb S.k (m + 1) (V.Y l) = T l from rfl, hψT]
      exact reductionLift_X_succ_mem_pure l
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact Ideal.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hx
  have hccg : ∀ j, j ≠ μ → MvPowerSeries.constantCoeff (g.coeff j) = 0 := by
    intro j hj
    have h1 : g.map MvPowerSeries.constantCoeff = Polynomial.X ^ μ := by
      rw [hgdef, Polynomial.map_taylor, ha0]
      have h2 := hW i
      simp only [MonicSystem.map_f, MonicSystem.map_deg] at h2
      rw [← hf₀] at h2
      rw [h2, Polynomial.taylor_zero]
    have h3 := congrArg (fun P => Polynomial.coeff P j) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg hj] at h3
    exact h3
  have hFP : ψ.symm fP - X 0 ^ μ ∈ reductionLiftPure (k := S.k) (m := m) := by
    have h1 : ψ.symm fP = ∑ j ∈ Finset.range (μ + 1),
        ψ.symm (tailEmb S.k (m + 1) (g.coeff j)) * X 0 ^ j := by
      rw [hfP, reductionLift_eval₂_taylor f₀ a, ← hgdef, ← hy, Polynomial.eval₂_eq_sum_range,
        hgdeg, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hψy]
      rfl
    rw [h1, Finset.sum_range_succ, ← hgdeg, hgmonic.coeff_natDegree, hgdeg, map_one, map_one,
      one_mul, add_sub_cancel_right]
    refine Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ (hPureT _ ?_)
    rw [Finset.mem_range] at hj
    exact reductionLift_mem_span_of_mem V (mem_seriesMaximalIdeal.2 (hccg j hj.ne))
  have hFPN : ψ.symm fP ^ N - X 0 ^ (μ * N) ∈ reductionLiftPure (k := S.k) (m := m) := by
    rw [← Ideal.Quotient.eq] at hFP ⊢
    rw [map_pow, hFP, ← map_pow, ← pow_mul]
  have hsN2 : s + μ * N = 2 * Q - 1 := by rw [Nat.mul_comm]; exact hsN
  set M : Fin (m + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun _ => Q - 1) + Q • Finsupp.single 0 1 with hM
  set d₀ : Fin (m + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.cons s (fun _ => Q - 1)) with hd₀
  have hmono : X 0 ^ s * ∏ l : Fin (m + 1), (X l.succ : MvPowerSeries (Fin (m + 2)) S.k) ^ (Q - 1) =
      monomial d₀ 1 := by
    rw [← centreIdeal_prod_X_pow]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp [hd₀]
  have hd₀M : d₀ ≤ M := by
    intro t
    refine Fin.cases ?_ (fun l => ?_) t
    · simp [hd₀, hM]
      omega
    · simp [hd₀, hM, Fin.succ_ne_zero]
  have hMd : M - d₀ = Finsupp.single 0 (μ * N) := by
    ext t
    refine Fin.cases ?_ (fun l => ?_) t
    · simp [hd₀, hM]
      omega
    · simp [hd₀, hM, Fin.succ_ne_zero]
  have hHcoeff : coeff M (ψ.symm H) = 1 := by
    have h1 : ψ.symm H = monomial d₀ 1 * ψ.symm fP ^ N := by
      rw [← hmono, hH]
      simp only [map_mul, map_pow, map_prod, hψy, hψT]
    rw [h1, coeff_monomial_mul, if_pos hd₀M, one_mul, hMd]
    have h2 := hFPN (μ * N)
    rw [map_sub, coeff_X_pow, if_pos rfl, sub_eq_zero] at h2
    exact h2
  have hcoefz : coeff (Finsupp.single 0 1) (ψ.symm y₁) = 1 :=
    coeff_traceMap_single ℓ hℓ1 ψ H 0 (by rw [← hM]; exact hHcoeff)

  have hy₁m : y₁ ∈ seriesMaximalIdeal (Fin (m + 2)) S.k := by
    have h1 : y₁ ∈ V0.ideal s₀ := SeriesDescent.mem_ideal_of_le_value V0 hB
    exact V0.ideal_le_seriesMaximalIdeal hs₀ h1
  have hz0 : constantCoeff (ψ.symm y₁) = 0 := by
    have h1 := FormalInverseFunction.algEquiv_mem_pow ψ.symm (n := 1) (by rw [pow_one]; exact hy₁m)
    rw [pow_one, mem_seriesMaximalIdeal] at h1
    exact h1
  have hy₁c : constantCoeff y₁ = 0 := mem_seriesMaximalIdeal.1 hy₁m
  have hy₁x : coeff (Finsupp.single 0 1) y₁ = 1 := by
    have h1 := reductionLift_coeff_single_algEquiv ψ hz0 0
    rw [AlgEquiv.apply_symm_apply] at h1
    rw [h1, Fin.sum_univ_succ]
    have h2 : ∀ l : Fin (m + 1), coeff (Finsupp.single 0 1) (ψ (X l.succ)) = 0 := fun l => by
      rw [hψ, hYpar, Fin.cons_succ]
      exact reductionLift_coeff_single_zero_tailEmb _
    have h3 : coeff (Finsupp.single 0 1) (ψ (X 0)) = 1 := by
      rw [hψ, hYpar, Fin.cons_zero, hy, map_sub, coeff_X, if_pos rfl,
        reductionLift_coeff_single_zero_tailEmb, sub_zero]
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero, h3, mul_one]
    exact hcoefz
  obtain ⟨c'', hc''0, U, hU⟩ := reductionLift_factor y₁ hy₁c hy₁x
  refine ⟨c'' - a, by rw [map_sub, hc''0, ha0, sub_zero], ?_, ?_⟩
  ·
    have h1 : X 0 - tailEmb S.k (m + 1) c'' = ((U⁻¹ : (MvPowerSeries (Fin (m + 2)) S.k)ˣ) :
        MvPowerSeries (Fin (m + 2)) S.k) * y₁ := by
      rw [hU, ← mul_assoc, Units.inv_mul, one_mul]
    have h2 : tailEmb S.k (m + 1) (c'' - a) =
        y + -(((U⁻¹ : (MvPowerSeries (Fin (m + 2)) S.k)ˣ) : MvPowerSeries (Fin (m + 2)) S.k) * y₁) := by
      rw [← h1, hy, map_sub]
      ring
    have h3 : ENNReal.ofReal s₀ ≤ V0.value (tailEmb S.k (m + 1) (c'' - a)) := by
      rw [h2]
      refine le_trans (le_min hVy ?_) (V0.min_value_le_value_add _ _)
      rw [reductionLift_value_neg]
      exact hB.trans (reductionLift_value_unit V0 _ _)
    rw [reductionLiftCentre_value_tailEmb] at h3
    rw [centreValuation_apply, reductionRoots_le_toWithTop_iff hs₀.le]
    exact h3
  ·
    have h1 : X 0 - tailEmb S.k (m + 1) (a + (c'' - a)) =
        ((U⁻¹ : (MvPowerSeries (Fin (m + 2)) S.k)ˣ) : MvPowerSeries (Fin (m + 2)) S.k) * y₁ := by
      rw [add_sub_cancel, hU, ← mul_assoc, Units.inv_mul, one_mul]
    exact (hA.trans (reductionLift_ubar_unit Sp hwSp U⁻¹ y₁)).trans
      (le_of_eq (congrArg Sp.ubar h1.symm))

end MonicSystem

end LargeCharacteristic

end
