import Mathlib
import Foliation.AllRanks.Local.GoodLocus.ArcMonomialValuation
import Foliation.AllRanks.Local.GoodLocus.NilpotentTriangularBasis

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries

variable {K : Type u} [Field K] {n : ℕ}

noncomputable def restrictXZeroFamily (K : Type u) [Field K] (n : ℕ) : Option (Fin n) → PowerSeries K :=
  fun v => v.elim (PowerSeries.X : PowerSeries K) (fun _ => 0)

theorem hasSubst_restrictXZeroFamily : HasSubst (restrictXZeroFamily K n) :=
  hasSubst_of_constantCoeff_zero fun v => by
    cases v <;> simp [restrictXZeroFamily, show (PowerSeries.X : PowerSeries K) = MvPowerSeries.X () from rfl]

noncomputable def restrictXZero (K : Type u) [Field K] (n : ℕ) : MvPowerSeries (Option (Fin n)) K →ₐ[K] PowerSeries K :=
  substAlgHom (hasSubst_restrictXZeroFamily (K := K) (n := n))

theorem hasSubst_includeTVariableFamily : HasSubst (fun _ : Unit => (X none : MvPowerSeries (Option (Fin n)) K)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

noncomputable def includeTVariable (K : Type u) [Field K] (n : ℕ) : PowerSeries K →ₐ[K] MvPowerSeries (Option (Fin n)) K :=
  substAlgHom (hasSubst_includeTVariableFamily (K := K) (n := n))

theorem restrictXZero_X_none : restrictXZero K n (X none) = PowerSeries.X := by
  rw [restrictXZero, substAlgHom_X]; rfl

theorem restrictXZero_X_some (i : Fin n) : restrictXZero K n (X (some i)) = 0 := by
  rw [restrictXZero, substAlgHom_X]; rfl

theorem includeTVariable_X : includeTVariable K n PowerSeries.X = X none := by
  rw [includeTVariable, show (PowerSeries.X : PowerSeries K) = MvPowerSeries.X () from rfl, substAlgHom_X]

theorem restrictXZero_includeTVariable (f : PowerSeries K) : restrictXZero K n (includeTVariable K n f) = f := by
  rw [restrictXZero, includeTVariable, coe_substAlgHom, coe_substAlgHom, subst_comp_subst_apply hasSubst_includeTVariableFamily hasSubst_restrictXZeroFamily]
  have : (fun _ : Unit => subst (restrictXZeroFamily K n) (X none : MvPowerSeries (Option (Fin n)) K)) = (MvPowerSeries.X : Unit → PowerSeries K) := by
    funext u; rw [← coe_substAlgHom hasSubst_restrictXZeroFamily, substAlgHom_X]; rfl
  rw [this, subst_self]; rfl

theorem coeff_restrictXZero (g : MvPowerSeries (Option (Fin n)) K) (b : ℕ) :
    PowerSeries.coeff b (restrictXZero K n g) = coeff (Finsupp.single none b) g := by
  classical
  rw [show PowerSeries.coeff b (restrictXZero K n g) = coeff (Finsupp.single () b) (restrictXZero K n g) from rfl, restrictXZero, coe_substAlgHom,
    coeff_subst hasSubst_restrictXZeroFamily]
  rw [finsum_eq_single _ (Finsupp.single none b)]
  · rw [Finsupp.prod_single_index (by simp)]
    simp [restrictXZeroFamily]
  · intro d hd
    by_cases hx : ∃ i, d (some i) ≠ 0
    · obtain ⟨i, hi⟩ := hx
      have : d.prod (fun s e => restrictXZeroFamily K n s ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (i := some i) (Finsupp.mem_support_iff.2 hi) (by simp [restrictXZeroFamily, zero_pow hi])
      rw [this, map_zero, smul_zero]
    · push Not at hx
      have hd' : d = Finsupp.single none (d none) := by
        ext v; cases v with
        | none => simp
        | some i => simp [hx i]
      have : d.prod (fun s e => restrictXZeroFamily K n s ^ e) = (PowerSeries.X : PowerSeries K) ^ (d none) := by
        rw [hd', Finsupp.prod_single_index (by simp)]; simp [restrictXZeroFamily]
      rw [this, show (PowerSeries.X : PowerSeries K) = MvPowerSeries.X () from rfl, X_pow_eq, coeff_monomial, if_neg, smul_zero]
      intro h
      apply hd
      have hb : b = d none := by simpa using congrArg (fun f => f ()) h
      rw [hd', hb]

theorem mem_curveIdeal_of_restrictXZero_eq_zero (g : MvPowerSeries (Option (Fin n)) K) (h : restrictXZero K n g = 0) : g ∈ curveIdeal K n := by
  by_contra hg
  obtain ⟨d, hd, hc⟩ := exists_coeff_ne_zero_of_notMem_curveIdeal g hg
  have hd' : d = Finsupp.single none (d none) := by
    ext v; cases v with
    | none => simp
    | some i => simp [hd i]
  apply hc
  rw [hd', ← coeff_restrictXZero, h, map_zero]

theorem restrictXZero_eq_zero_of_mem_curveIdeal {g : MvPowerSeries (Option (Fin n)) K} (h : g ∈ curveIdeal K n) : restrictXZero K n g = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact restrictXZero_X_some i
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, MulZeroClass.mul_zero]

theorem coeff_includeTVariable (f : PowerSeries K) (e : Option (Fin n) →₀ ℕ) :
    coeff e (includeTVariable K n f) = if ∀ i, e (some i) = 0 then PowerSeries.coeff (e none) f else 0 := by
  classical
  rw [includeTVariable, coe_substAlgHom, coeff_subst hasSubst_includeTVariableFamily]
  have hp : ∀ d : Unit →₀ ℕ, d.prod (fun _ k => (X none : MvPowerSeries (Option (Fin n)) K) ^ k) = X none ^ (d ()) := by
    intro d
    rw [show d = Finsupp.single () (d ()) by ext u; simp, Finsupp.prod_single_index (by simp)]
    simp
  have hcx : ∀ m : ℕ, coeff e ((X none : MvPowerSeries (Option (Fin n)) K) ^ m) = if e = Finsupp.single none m then 1 else 0 :=
    fun m => by rw [X_pow_eq, coeff_monomial]
  simp_rw [hp, hcx]
  split_ifs with hx
  · rw [finsum_eq_single _ (Finsupp.single () (e none))]
    · simp only [Finsupp.single_eq_same]
      rw [if_pos (by ext v; cases v with | none => simp | some i => simp [hx i]), smul_eq_mul, _root_.mul_one]; rfl
    · intro d hd
      rw [if_neg, smul_zero]
      intro he; apply hd; ext u
      have := congrArg (fun f => f none) he
      simp only [Finsupp.single_eq_same] at this
      simp [this]
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    rw [if_neg, smul_zero]
    intro he; apply hi; rw [he]; simp

theorem pderiv_some_includeTVariable (i : Fin n) (f : PowerSeries K) : MvPowerSeries.pderiv (R := K) (some i) (includeTVariable K n f) = 0 := by
  ext d
  rw [coeff_pderiv, coeff_includeTVariable, if_neg]
  · simp
  · push Not
    exact ⟨i, by simp⟩

end Foliation.AllRanks.Local.GoodLocus
