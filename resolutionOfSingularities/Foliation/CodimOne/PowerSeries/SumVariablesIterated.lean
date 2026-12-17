import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

variable {K : Type u} [Field K] {σ : Type v} {τ : Type w}

lemma coeff_coeff_splitVariables (f : MvPowerSeries (σ ⊕ τ) K) (e : τ →₀ ℕ) (d : σ →₀ ℕ) :
    coeff d (coeff e (splitVariables f)) = coeff (Finsupp.sumElim d e) f := rfl

lemma sumElim_inj {d d' : σ →₀ ℕ} {e e' : τ →₀ ℕ} :
    Finsupp.sumElim d e = Finsupp.sumElim d' e' ↔ d = d' ∧ e = e' := by
  constructor
  · intro h
    have h' : Finsupp.sumFinsuppEquivProdFinsupp.symm (d, e) = Finsupp.sumFinsuppEquivProdFinsupp.symm (d', e') := h
    exact Prod.ext_iff.mp (Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h')
  · rintro ⟨rfl, rfl⟩; rfl

lemma sumElim_eq_zero {d : σ →₀ ℕ} {e : τ →₀ ℕ} : Finsupp.sumElim d e = 0 ↔ d = 0 ∧ e = 0 := by
  rw [← Finsupp.sumElim_zero_zero, sumElim_inj]

lemma sumElim_eq_single_inl {d : σ →₀ ℕ} {e : τ →₀ ℕ} (s : σ) :
    Finsupp.sumElim d e = Finsupp.single (Sum.inl s) 1 ↔ d = Finsupp.single s 1 ∧ e = 0 := by
  rw [← Finsupp.sumElim_single_zero, sumElim_inj]

lemma sumElim_eq_single_inr {d : σ →₀ ℕ} {e : τ →₀ ℕ} (t : τ) :
    Finsupp.sumElim d e = Finsupp.single (Sum.inr t) 1 ↔ d = 0 ∧ e = Finsupp.single t 1 := by
  rw [← Finsupp.sumElim_zero_single, sumElim_inj]

lemma sumElim_sumFinsuppEquivProdFinsupp (n : (σ ⊕ τ) →₀ ℕ) :
    Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp n).1 (Finsupp.sumFinsuppEquivProdFinsupp n).2 = n := by
  ext (y | y) <;> rfl

lemma sumFinsuppEquivProdFinsupp_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumElim a b) = (a, b) :=
  Prod.ext (Finsupp.ext fun _ => rfl) (Finsupp.ext fun _ => rfl)

noncomputable def ofIteratedPowerSeries (g : MvPowerSeries τ (MvPowerSeries σ K)) : MvPowerSeries (σ ⊕ τ) K :=
  fun n => coeff (Finsupp.sumFinsuppEquivProdFinsupp n).1 (coeff (Finsupp.sumFinsuppEquivProdFinsupp n).2 g)

lemma ofIteratedPowerSeries_splitVariables (f : MvPowerSeries (σ ⊕ τ) K) : ofIteratedPowerSeries (splitVariables f) = f := by
  ext n
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.sumFinsuppEquivProdFinsupp n)) f = coeff n f
  rw [Equiv.symm_apply_apply]

lemma splitVariables_ofIteratedPowerSeries (g : MvPowerSeries τ (MvPowerSeries σ K)) : splitVariables (ofIteratedPowerSeries g) = g := by
  ext e d
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, e))).1
    (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, e))).2 g) = coeff d (coeff e g)
  rw [Equiv.apply_symm_apply]

lemma splitVariables_add (f g : MvPowerSeries (σ ⊕ τ) K) : splitVariables (f + g) = splitVariables f + splitVariables g := by
  ext e d
  rw [map_add, map_add, coeff_coeff_splitVariables, coeff_coeff_splitVariables, coeff_coeff_splitVariables, map_add]

lemma splitVariables_mul (f g : MvPowerSeries (σ ⊕ τ) K) : splitVariables (f * g) = splitVariables f * splitVariables g := by
  classical
  ext e d
  rw [coeff_coeff_splitVariables, coeff_mul, coeff_mul, map_sum]
  simp_rw [coeff_mul, coeff_coeff_splitVariables]
  rw [← Finset.sum_product']
  set P := (Finsupp.sumFinsuppEquivProdFinsupp : ((σ ⊕ τ) →₀ ℕ) ≃ (σ →₀ ℕ) × (τ →₀ ℕ)) with hP
  refine Finset.sum_nbij' (fun r => (((P r.1).2, (P r.2).2), ((P r.1).1, (P r.2).1)))
    (fun x => (Finsupp.sumElim x.2.1 x.1.1, Finsupp.sumElim x.2.2 x.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal, Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · ext x; have := congrArg (fun n => n (Sum.inr x)) hr
      simpa [hP, Finsupp.snd_sumFinsuppEquivProdFinsupp] using this
    · ext x; have := congrArg (fun n => n (Sum.inl x)) hr
      simpa [hP, Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
  · intro x hx
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← hx.1, ← hx.2]
    ext (y | y) <;> rfl
  · intro r _
    simp only [hP, sumElim_sumFinsuppEquivProdFinsupp]
  · intro x _
    simp only [hP, sumFinsuppEquivProdFinsupp_sumElim]
  · intro r _
    simp only [hP, sumElim_sumFinsuppEquivProdFinsupp]

lemma splitVariables_algebraMap (c : K) :
    splitVariables (algebraMap K (MvPowerSeries (σ ⊕ τ) K) c) = algebraMap K (MvPowerSeries τ (MvPowerSeries σ K)) c := by
  classical
  ext e d
  rw [coeff_coeff_splitVariables, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, coeff_C]
  simp only [sumElim_eq_zero]
  by_cases he : e = 0
  · by_cases hd : d = 0
    · simp [he, hd, MvPowerSeries.algebraMap_apply, coeff_C]
    · simp [he, hd, MvPowerSeries.algebraMap_apply, coeff_C]
  · simp [he]

noncomputable def iteratedPowerSeriesEquiv : MvPowerSeries (σ ⊕ τ) K ≃ₐ[K] MvPowerSeries τ (MvPowerSeries σ K) where
  toFun := splitVariables
  invFun := ofIteratedPowerSeries
  left_inv := ofIteratedPowerSeries_splitVariables
  right_inv := splitVariables_ofIteratedPowerSeries
  map_mul' := splitVariables_mul
  map_add' := splitVariables_add
  commutes' := splitVariables_algebraMap

end Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.PowerSeries

open PowerSeries

theorem mvPowerSeriesSumVariablesSplit : MvPowerSeriesSumVariablesSplit.{u, v, w} := by
  intro K _ σ τ _ _
  classical
  refine ⟨iteratedPowerSeriesEquiv, fun f => rfl, fun s => ?_, fun t => ?_, fun t f => ?_⟩
  · show splitVariables (X (Sum.inl s)) = _
    ext e d
    rw [coeff_coeff_splitVariables, coeff_X, coeff_C]
    simp only [sumElim_eq_single_inl]
    by_cases he : e = 0
    · simp [he, coeff_X]
    · simp [he]
  · show splitVariables (X (Sum.inr t)) = _
    ext e d
    rw [coeff_coeff_splitVariables, coeff_X, coeff_X]
    simp only [sumElim_eq_single_inr]
    by_cases he : e = Finsupp.single t 1
    · simp [he, coeff_one]
    · simp [he]
  · show splitVariables (MvPowerSeries.pderiv (R := K) (Sum.inr t) f) = MvPowerSeries.pderiv (R := MvPowerSeries σ K) t (splitVariables f)
    ext e d
    rw [coeff_coeff_splitVariables, coeff_pderiv, coeff_pderiv]
    have hC : ((e t : MvPowerSeries σ K) + 1) = C ((e t : K) + 1) := by simp
    rw [hC, coeff_mul_C, coeff_coeff_splitVariables]
    have hs : Finsupp.sumElim d e + Finsupp.single (Sum.inr t) 1 = Finsupp.sumElim d (e + Finsupp.single t 1) := by
      rw [← Finsupp.sumElim_zero_single, ← Finsupp.sumElim_add, add_zero]
    rw [hs]
    rfl

end Foliation.CodimOne.PowerSeries
