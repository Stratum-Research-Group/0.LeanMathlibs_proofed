import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {σ k : Type*} [Fintype σ] [Field k]

namespace FormalInverseFunction

private def Close (p : ℕ) (x y : MvPowerSeries σ k) : Prop :=
  x ∈ seriesMaximalIdeal σ k ^ p ∧ y ∈ seriesMaximalIdeal σ k ^ p ∧
    x - y ∈ seriesMaximalIdeal σ k ^ (p + 1)

private theorem Close.mul {p q : ℕ} {x y u v : MvPowerSeries σ k} (h : Close p x y)
    (h' : Close q u v) : Close (p + q) (x * u) (y * v) := by
  obtain ⟨hx, hy, hxy⟩ := h
  obtain ⟨hu, hv, huv⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_add]
    exact Ideal.mul_mem_mul hx hu
  · rw [pow_add]
    exact Ideal.mul_mem_mul hy hv
  · have e : x * u - y * v = (x - y) * u + y * (u - v) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have := Ideal.mul_mem_mul hxy hu
      rwa [← pow_add, show p + 1 + q = p + q + 1 by omega] at this
    · have := Ideal.mul_mem_mul hy huv
      rwa [← pow_add, show p + (q + 1) = p + q + 1 by omega] at this

private theorem close_one : Close (σ := σ) (k := k) 0 1 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

private theorem Close.pow {x y : MvPowerSeries σ k} (h : Close 1 x y) (n : ℕ) :
    Close n (x ^ n) (y ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact close_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

private theorem close_prod {a : σ → MvPowerSeries σ k} (ha : ∀ s, Close 1 (a s) (X s))
    (d : σ →₀ ℕ) :
    Close d.degree (d.prod fun s e => a s ^ e) (d.prod fun s e => X s ^ e) := by
  classical
  have key : ∀ S : Finset σ,
      Close (∑ i ∈ S, d i) (∏ i ∈ S, a i ^ d i) (∏ i ∈ S, X i ^ d i) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty]
      exact close_one
    · intro s S hs ih
      rw [Finset.sum_insert hs, Finset.prod_insert hs, Finset.prod_insert hs]
      exact ((ha s).pow (d s)).mul ih
  have hdeg : d.degree = ∑ i ∈ d.support, d i := rfl
  rw [hdeg]
  exact key d.support

private theorem close_of {a : σ → MvPowerSeries σ k}
    (ham : ∀ s, a s ∈ seriesMaximalIdeal σ k)
    (hax : ∀ s, a s - X s ∈ seriesMaximalIdeal σ k ^ 2) (s : σ) : Close 1 (a s) (X s) :=
  ⟨by rw [pow_one]; exact ham s, by rw [pow_one]; exact X_mem_seriesMaximalIdeal s, hax s⟩

private theorem mem_pow_of_order_eq {h : MvPowerSeries σ k} {N : ℕ} (hN : h.order = N) :
    h ∈ seriesMaximalIdeal σ k ^ N :=
  (le_seriesOrder_iff_mem_pow h N).1 (le_of_eq hN.symm)

private theorem notMem_pow_of_order_eq {h : MvPowerSeries σ k} {N : ℕ} (hN : h.order = N) :
    h ∉ seriesMaximalIdeal σ k ^ (N + 1) := by
  intro hmem
  have h3 : ((N + 1 : ℕ) : ℕ∞) ≤ h.order := (le_seriesOrder_iff_mem_pow h _).2 hmem
  rw [hN, Nat.cast_le] at h3
  omega

private theorem exists_order_eq {h : MvPowerSeries σ k} (hne : h ≠ 0) :
    ∃ N : ℕ, h.order = N :=
  ⟨_, (ne_zero_iff_order_finite.1 hne).symm⟩

theorem eq_zero_of_forall_mem_pow {g : MvPowerSeries σ k}
    (h : ∀ n, g ∈ seriesMaximalIdeal σ k ^ n) : g = 0 := by
  by_contra hne
  obtain ⟨N, hN⟩ := exists_order_eq hne
  exact notMem_pow_of_order_eq hN (h _)

section NearIdentity

variable {a : σ → MvPowerSeries σ k} (ham : ∀ s, a s ∈ seriesMaximalIdeal σ k)
  (hax : ∀ s, a s - X s ∈ seriesMaximalIdeal σ k ^ 2)
include ham hax

theorem hasSubst_of_mem : HasSubst a :=
  hasSubst_of_constantCoeff_zero fun s => mem_seriesMaximalIdeal.1 (ham s)

theorem subst_sub_mem_pow {f : MvPowerSeries σ k} {n : ℕ}
    (hf : f ∈ seriesMaximalIdeal σ k ^ n) :
    subst a f - f ∈ seriesMaximalIdeal σ k ^ (n + 1) := by
  have ha : HasSubst a := hasSubst_of_mem ham hax
  have hX : HasSubst (X : σ → MvPowerSeries σ k) :=
    hasSubst_of_constantCoeff_zero fun s => constantCoeff_X s
  have hfo : (n : ℕ∞) ≤ f.order := (le_seriesOrder_iff_mem_pow f n).2 hf
  have hself : f = subst X f := by rw [subst_self]; rfl
  rw [← le_seriesOrder_iff_mem_pow]
  refine nat_le_order fun e he => ?_
  rw [map_sub, sub_eq_zero]
  conv_rhs => rw [hself]
  rw [coeff_subst ha, coeff_subst hX]
  refine finsum_congr fun d => ?_
  by_cases hd : coeff d f = 0
  · simp [hd]
  · congr 1
    have hdeg : n ≤ d.degree := by
      have := hfo.trans (order_le hd)
      exact_mod_cast this
    obtain ⟨-, -, hdiff⟩ := close_prod (close_of ham hax) d
    have hmem : (d.prod fun s e => a s ^ e) - (d.prod fun s e => X s ^ e) ∈
        seriesMaximalIdeal σ k ^ (n + 1) :=
      Ideal.pow_le_pow_right (by omega : n + 1 ≤ d.degree + 1) hdiff
    have ho : ((n + 1 : ℕ) : ℕ∞) ≤
        ((d.prod fun s e => a s ^ e) - (d.prod fun s e => X s ^ e)).order :=
      (le_seriesOrder_iff_mem_pow _ _).2 hmem
    have hlt : (e.degree : ℕ∞) <
        ((d.prod fun s e => a s ^ e) - (d.prod fun s e => X s ^ e)).order :=
      lt_of_lt_of_le (by exact_mod_cast he) ho
    have h0 := coeff_of_lt_order hlt
    rwa [map_sub, sub_eq_zero] at h0

theorem subst_mem_pow {f : MvPowerSeries σ k} {n : ℕ}
    (hf : f ∈ seriesMaximalIdeal σ k ^ n) : subst a f ∈ seriesMaximalIdeal σ k ^ n := by
  have h := subst_sub_mem_pow ham hax hf
  have e : subst a f = (subst a f - f) + f := by ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ n) h) hf

theorem subst_injective :
    Function.Injective (subst a : MvPowerSeries σ k → MvPowerSeries σ k) := by
  have ha : HasSubst a := hasSubst_of_mem ham hax
  intro f g hfg
  rw [← sub_eq_zero]
  by_contra hne
  obtain ⟨N, hN⟩ := exists_order_eq hne
  have h2 := subst_sub_mem_pow ham hax (mem_pow_of_order_eq hN)
  rw [subst_sub ha, hfg, sub_self, zero_sub, neg_mem_iff] at h2
  exact notMem_pow_of_order_eq hN h2

theorem subst_surjective :
    Function.Surjective (subst a : MvPowerSeries σ k → MvPowerSeries σ k) := by
  have ha : HasSubst a := hasSubst_of_mem ham hax
  intro g
  let f : ℕ → MvPowerSeries σ k := fun n => Nat.rec 0 (fun _ F => F + (g - subst a F)) n
  have hfs : ∀ n, f (n + 1) = f n + (g - subst a (f n)) := fun n => rfl
  have hr : ∀ n, g - subst a (f n) ∈ seriesMaximalIdeal σ k ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      have h := subst_sub_mem_pow ham hax ih
      have e : g - subst a (f (n + 1)) =
          -(subst a (g - subst a (f n)) - (g - subst a (f n))) := by
        rw [hfs, subst_add ha]
        ring
      rw [e]
      exact neg_mem h
  have hstep : ∀ n, f (n + 1) - f n ∈ seriesMaximalIdeal σ k ^ n := by
    intro n
    rw [hfs, add_sub_cancel_left]
    exact hr n
  have hstab : ∀ e : σ →₀ ℕ, ∀ j, e.degree < j → coeff e (f j) = coeff e (f (e.degree + 1)) := by
    intro e j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases lt_or_eq_of_le (Nat.lt_add_one_iff.1 hj) with h | h
      · rw [← ih h]
        have ho : (j : ℕ∞) ≤ (f (j + 1) - f j).order :=
          (le_seriesOrder_iff_mem_pow _ j).2 (hstep j)
        have hlt : (e.degree : ℕ∞) < (f (j + 1) - f j).order :=
          lt_of_lt_of_le (by exact_mod_cast h) ho
        have h0 := coeff_of_lt_order hlt
        rwa [map_sub, sub_eq_zero] at h0
      · rw [h]
  let F : MvPowerSeries σ k := fun e => coeff e (f (e.degree + 1))
  have hcF : ∀ e, coeff e F = coeff e (f (e.degree + 1)) := fun e => rfl
  have hF : ∀ n, F - f n ∈ seriesMaximalIdeal σ k ^ n := by
    intro n
    rw [← le_seriesOrder_iff_mem_pow]
    refine nat_le_order fun e he => ?_
    rw [map_sub, sub_eq_zero, hcF]
    exact (hstab e n he).symm
  refine ⟨F, eq_of_sub_eq_zero (eq_zero_of_forall_mem_pow fun n => ?_)⟩
  have e : subst a F - g = subst a (F - f n) - (g - subst a (f n)) := by
    rw [subst_sub ha]
    ring
  rw [e]
  exact Ideal.sub_mem _ (subst_mem_pow ham hax (hF n)) (hr n)

end NearIdentity

section Linear

def linearFamily (P : Matrix σ σ k) : σ → MvPowerSeries σ k :=
  fun s => ∑ t, P s t • X t

theorem hasSubst_linearFamily (P : Matrix σ σ k) : HasSubst (linearFamily P) :=
  hasSubst_of_constantCoeff_zero fun s => by
    simp [linearFamily, constantCoeff_smul]

theorem subst_linearFamily {a : σ → MvPowerSeries σ k} (ha : HasSubst a) (P : Matrix σ σ k)
    (s : σ) : subst a (linearFamily P s) = ∑ t, P s t • a t := by
  rw [← coe_substAlgHom ha, linearFamily, map_sum]
  simp only [map_smul, substAlgHom_X]

private theorem sum_smul_sum_smul [DecidableEq σ] (P Q : Matrix σ σ k) (hPQ : P * Q = 1)
    (Z : σ → MvPowerSeries σ k) (s : σ) :
    ∑ t, P s t • ∑ u, Q t u • Z u = Z s := by
  classical
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ u, ∑ t, P s t * Q t u = (1 : Matrix σ σ k) s u := fun u => by
    rw [← hPQ, Matrix.mul_apply]
  simp [h, Matrix.one_apply]

theorem subst_linearFamily_subst_linearFamily [DecidableEq σ] (P Q : Matrix σ σ k) (hQP : Q * P = 1)
    (f : MvPowerSeries σ k) :
    subst (linearFamily P) (subst (linearFamily Q) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_linearFamily Q) (hasSubst_linearFamily P)]
  have h : (fun s => subst (linearFamily P) (linearFamily Q s)) = X := by
    funext s
    rw [subst_linearFamily (hasSubst_linearFamily P)]
    exact sum_smul_sum_smul Q P hQP X s
  rw [h, subst_self]
  rfl

end Linear

private theorem eq_single_of_degree_eq_one {e : σ →₀ ℕ} (he : e.degree = 1) :
    ∃ u, e = Finsupp.single u 1 := by
  classical
  rw [Finsupp.degree_eq_sum] at he
  obtain ⟨u, hu⟩ : ∃ u, e u ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at he
  have hle : ∀ t, e t ≤ 1 := fun t => he ▸
    Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  refine ⟨u, Finsupp.ext fun t => ?_⟩
  by_cases ht : t = u
  · subst ht
    rw [Finsupp.single_apply, if_pos rfl]
    have := hle t
    omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm ht)]
    have h2 : e u + e t ≤ ∑ i, e i := by
      have := Finset.sum_le_sum_of_subset (f := fun i => e i) (Finset.subset_univ {u, t})
      rwa [Finset.sum_pair (Ne.symm ht)] at this
    omega

theorem mem_sq_of_linearPart_eq_zero {g : MvPowerSeries σ k}
    (h0 : g ∈ seriesMaximalIdeal σ k) (h1 : linearPart g = 0) :
    g ∈ seriesMaximalIdeal σ k ^ 2 := by
  rw [← le_seriesOrder_iff_mem_pow]
  refine nat_le_order fun e he => ?_
  rcases lt_or_eq_of_le (Nat.lt_add_one_iff.1 he) with h | h
  · have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
    subst he0
    rw [coeff_zero_eq_constantCoeff_apply]
    exact mem_seriesMaximalIdeal.1 h0
  · obtain ⟨u, rfl⟩ := eq_single_of_degree_eq_one h
    exact congrFun h1 u

theorem algEquiv_mem_pow (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k)
    {g : MvPowerSeries σ k} {n : ℕ} (hg : g ∈ seriesMaximalIdeal σ k ^ n) :
    ψ g ∈ seriesMaximalIdeal σ k ^ n := by
  have hmap : ∀ x, x ∈ seriesMaximalIdeal σ k → ψ x ∈ seriesMaximalIdeal σ k := by
    intro x hx
    rw [seriesMaximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    exact fun hu => hx ((isUnit_map_iff ψ x).1 hu)
  have hle : Ideal.map ψ (seriesMaximalIdeal σ k ^ n) ≤ seriesMaximalIdeal σ k ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (hmap x hx)) n
  exact hle (Ideal.mem_map_of_mem ψ hg)

theorem isParameters_of_isStraightenable {Y : σ → MvPowerSeries σ k}
    (hY : IsStraightenable Y) : IsParameters Y := by
  classical
  obtain ⟨φ, hφ⟩ := hY
  have hYm : ∀ s, Y s ∈ seriesMaximalIdeal σ k := by
    intro s
    have h := algEquiv_mem_pow φ.symm (n := 1) (g := X s)
      (by rw [pow_one]; exact X_mem_seriesMaximalIdeal s)
    rwa [← hφ s, AlgEquiv.symm_apply_apply, pow_one] at h
  refine ⟨hYm, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have hy1 : ∑ s, c s • Y s ∈ seriesMaximalIdeal σ k :=
    Ideal.sum_mem _ fun s _ => Submodule.smul_of_tower_mem _ _ (hYm s)
  have hylin : linearPart (∑ s, c s • Y s) = 0 := by
    rw [← linearPartMap_apply, map_sum]
    simp_rw [map_smul, linearPartMap_apply]
    exact hc
  have hφy := algEquiv_mem_pow φ (mem_sq_of_linearPart_eq_zero hy1 hylin)
  have himg : φ (∑ s, c s • Y s) = ∑ s, c s • X s := by
    simp only [map_sum, map_smul, hφ]
  rw [himg] at hφy
  have ho : ((2 : ℕ) : ℕ∞) ≤ (∑ s, c s • (X s : MvPowerSeries σ k)).order :=
    (le_seriesOrder_iff_mem_pow _ 2).2 hφy
  have hlt : (((Finsupp.single t 1 : σ →₀ ℕ)).degree : ℕ∞) < (∑ s, c s • (X s : MvPowerSeries σ k)).order :=
    lt_of_lt_of_le (by simp) ho
  have h0 := coeff_of_lt_order hlt
  simpa [coeff_X, Finsupp.single_left_inj one_ne_zero] using h0

theorem isStraightenable_of_isParameters {Y : σ → MvPowerSeries σ k}
    (hY : IsParameters Y) : IsStraightenable Y := by
  classical
  let A : Matrix σ σ k := Matrix.of fun s t => linearPart (Y s) t
  have hA : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hY.linearIndependent
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  set B : Matrix σ σ k := A⁻¹ with hB
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hdet
  have hYsub : HasSubst Y :=
    hasSubst_of_constantCoeff_zero fun s => mem_seriesMaximalIdeal.1 (hY.mem_maximalIdeal s)
  let Y' : σ → MvPowerSeries σ k := fun s => ∑ t, B s t • Y t
  have hY'm : ∀ s, Y' s ∈ seriesMaximalIdeal σ k := fun s =>
    Ideal.sum_mem _ fun t _ => Submodule.smul_of_tower_mem _ _ (hY.mem_maximalIdeal t)
  have hlin : ∀ s, linearPart (Y' s) = linearPart (X s : MvPowerSeries σ k) := by
    intro s
    funext u
    have h1 : linearPart (Y' s) u = ∑ t, B s t * A t u := by
      simp only [Y', linearPart, map_sum, map_smul, smul_eq_mul, A, Matrix.of_apply]
    rw [h1, linearPart_X, ← Matrix.mul_apply, hBA, Matrix.one_apply, Pi.single_apply]
    by_cases hsu : s = u
    · simp [hsu]
    · simp [hsu, Ne.symm hsu]
  have hY'x : ∀ s, Y' s - X s ∈ seriesMaximalIdeal σ k ^ 2 := by
    intro s
    refine mem_sq_of_linearPart_eq_zero
      (Ideal.sub_mem _ (hY'm s) (X_mem_seriesMaximalIdeal s)) ?_
    have e : linearPart (Y' s - X s) = linearPart (Y' s) - linearPart (X s) :=
      map_sub (linearPartMap σ k) _ _
    rw [e, hlin s, sub_self]
  have hcomp : ∀ f : MvPowerSeries σ k, subst Y f = subst Y' (subst (linearFamily A) f) := by
    intro f
    rw [subst_comp_subst_apply (hasSubst_linearFamily A) (hasSubst_of_mem hY'm hY'x)]
    congr 1
    funext s
    rw [subst_linearFamily (hasSubst_of_mem hY'm hY'x)]
    exact (sum_smul_sum_smul A B hAB Y s).symm
  have hbijA : Function.Bijective (subst (linearFamily A) : MvPowerSeries σ k → _) := by
    refine ⟨Function.LeftInverse.injective (g := subst (linearFamily B)) fun f => ?_,
      Function.RightInverse.surjective (g := subst (linearFamily B)) fun f => ?_⟩
    · exact subst_linearFamily_subst_linearFamily B A hAB f
    · exact subst_linearFamily_subst_linearFamily A B hBA f
  have hbij : Function.Bijective (substAlgHom (R := k) hYsub) := by
    rw [coe_substAlgHom]
    have h : (subst Y : MvPowerSeries σ k → MvPowerSeries σ k) =
        subst Y' ∘ subst (linearFamily A) := funext hcomp
    rw [h]
    exact ⟨(subst_injective hY'm hY'x).comp hbijA.1, (subst_surjective hY'm hY'x).comp hbijA.2⟩
  refine ⟨(AlgEquiv.ofBijective (substAlgHom (R := k) hYsub) hbij).symm, fun s => ?_⟩
  rw [AlgEquiv.symm_apply_eq, AlgEquiv.ofBijective_apply, substAlgHom_X]

end FormalInverseFunction

end LargeCharacteristic

end
