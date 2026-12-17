import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowMap
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
open MvPowerSeries

section
variable {R : Type*} [CommRing R]

lemma sumEquiv_symm_eq_iff {σ τ : Type*} (J J' : σ →₀ ℕ) (I I' : τ →₀ ℕ) :
    sumEquiv.symm (J, I) = sumEquiv.symm (J', I') ↔ J = J' ∧ I = I' := by
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma curryEquiv_symm_eq {σ τ : Type*} (G : MvPowerSeries τ (MvPowerSeries σ R)) (F : MvPowerSeries (σ ⊕ τ) R)
    (h : ∀ I J, coeff J (coeff I G) = coeff (sumEquiv.symm (J, I)) F) : curryEquiv.symm G = F := by
  ext U
  rw [← Equiv.symm_apply_apply sumEquiv U]
  rw [coeff_curryEquiv_symm, h]

lemma coeffSeries_C (a : R) : curryEquiv.symm (PowerSeries.C (PowerSeries.C a) : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (C a : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryEquiv_symm_eq; intro I J
  rw [show (PowerSeries.C (PowerSeries.C a) : MvPowerSeries Unit (MvPowerSeries Unit R)) = C (C a) from rfl,
    coeff_C, coeff_C, show (0 : Unit ⊕ Unit →₀ ℕ) = sumEquiv.symm (0, 0) by ext (x | x) <;> rfl]
  simp only [sumEquiv_symm_eq_iff]
  by_cases hI : I = 0
  · subst hI; simp [coeff_C]
  · simp [hI]

lemma coeffSeries_C_mul_X : curryEquiv.symm (PowerSeries.C PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryEquiv_symm_eq; intro I J
  rw [show (PowerSeries.C PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) = C (X ()) from rfl,
    coeff_C, coeff_X, single_inl_eq]
  simp only [sumEquiv_symm_eq_iff]
  by_cases hI : I = 0
  · subst hI; simp [coeff_X]
  · simp [hI]

lemma coeffSeries_X : curryEquiv.symm (PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryEquiv_symm_eq; intro I J
  rw [show (PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) = X () from rfl,
    coeff_X, coeff_X, single_inr_eq]
  simp only [sumEquiv_symm_eq_iff]
  by_cases hI : I = Finsupp.single () 1
  · subst hI; simp [coeff_one]
  · simp [hI]

lemma isUnit_mvCoeff (f : MvPowerSeries Unit R) (K : Unit →₀ ℕ) :
    coeff K f = PowerSeries.coeff (K ()) f := by
  conv_lhs => rw [Finsupp.unique_single K]
  rfl

lemma expansion_const (s : Unit) : constantCoeff (taylorExpansion (R := R) s) = 0 := by simp [taylorExpansion]

lemma secondOrderExpansion_C_mul_X (c : R) : secondOrderTaylor (σ := Unit) (PowerSeries.C c * PowerSeries.X : MvPowerSeries Unit R) =
    C c * (X (Sum.inl ()) + X (Sum.inr ())) := by
  rw [map_mul, show (PowerSeries.X : MvPowerSeries Unit R) = X () from rfl, taylorTwoVar_X, secondOrderTaylor,
    substAlgHom_apply, show (PowerSeries.C c : MvPowerSeries Unit R) = C c from rfl, subst_C]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]
  {n : ℕ}

theorem flowMap_iterate (T : E →+* MvPowerSeries (Fin n) E) (hT0 : ∀ x, constantCoeff (T x) = x)
    (u : Fin n → E) (hu : ∀ m, T (u m) = C (u m) + X m)
    (hdec : ∀ x : E, ∃ a : (Fin n → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (bv : Fin n → E) (lam κ c : E) (hκ : κ ≠ 0) (hκc : κ * c = lam) (hlam : T lam = C lam)
    (i₀ : Fin n) (D : Fin n → MvPowerSeries (Fin n) E) (hD0 : ∀ i, constantCoeff (D i) = 0)
    (hDE : ∀ m, subst D (embedding T bv κ m) = X m) (hED : ∀ i, subst (embedding T bv κ) (D i) = X i)
    (x : E) (l m : ℕ) :
    PowerSeries.coeff l (inverseFlow T (fun i => subst (axis i₀ c) (D i)) (solution_const c hD0)
      (PowerSeries.coeff m (inverseFlow T (fun i => subst (axis i₀ c) (D i)) (solution_const c hD0) x))) =
      ((l + m).choose l : E) *
        PowerSeries.coeff (l + m) (inverseFlow T (fun i => subst (axis i₀ c) (D i)) (solution_const c hD0) x) := by
  classical
  set z : Fin n → PowerSeries E := fun i => subst (axis i₀ c) (D i) with hzdef
  have hz : ∀ i, constantCoeff (z i) = 0 := solution_const c hD0
  set ψ := inverseFlow T z hz with hψ
  let H1 : E →+* MvPowerSeries (Unit ⊕ Unit) E :=
    ((curryEquiv (σ := Unit) (τ := Unit) (R := E)).symm.toRingHom).comp ((PowerSeries.map ψ).comp ψ)
  let H2 : E →+* MvPowerSeries (Unit ⊕ Unit) E := (secondOrderTaylor (σ := Unit) (R := E)).toRingHom.comp ψ
  have hH1 : ∀ y, H1 y = (curryEquiv (σ := Unit) (τ := Unit) (R := E)).symm (PowerSeries.map ψ (ψ y)) :=
    fun y => rfl
  have hH1c : ∀ y, constantCoeff (H1 y) = y := by
    intro y
    rw [← coeff_zero_eq_constantCoeff_apply, show (0 : Unit ⊕ Unit →₀ ℕ) = sumEquiv.symm (0, 0) by
      ext (x | x) <;> rfl, hH1, coeff_curryEquiv_symm, isUnit_mvCoeff, isUnit_mvCoeff]
    rw [show (0 : Unit →₀ ℕ) () = 0 from rfl, PowerSeries.coeff_map, flowMap_const hT0, flowMap_const hT0]
  set w : Fin n → MvPowerSeries (Unit ⊕ Unit) E := fun i => H1 (u i) - C (u i) with hwdef
  have hw : ∀ i, constantCoeff (w i) = 0 := fun i => by
    simp only [hwdef, map_sub, hH1c, constantCoeff_C, sub_self]
  have hsw := hasSubst_of_constantCoeff_zero hw
  have hA : H1 = ((substAlgHom hsw).toRingHom).comp T := by
    refine eq_of_pBasis p u hdec H1 _ (fun m => ?_) (fun y => ?_)
    · show H1 (u m) = substAlgHom hsw (T (u m))
      rw [hu, map_add, substAlgHom_apply, substAlgHom_apply, subst_C, subst_X hsw, hwdef]; ring
    · show constantCoeff (H1 y) = constantCoeff (substAlgHom hsw (T y))
      rw [hH1c, substAlgHom_apply, constantCoeff_subst_zero hw, hT0]
  set w' : Fin n → MvPowerSeries (Unit ⊕ Unit) E := fun i => secondOrderTaylor (σ := Unit) (z i) with hw'def
  have hw' : ∀ i, constantCoeff (w' i) = 0 := fun i => by
    simp only [hw'def, secondOrderTaylor, substAlgHom_apply]; rw [constantCoeff_subst_zero expansion_const, hz]
  have hB : ∀ y, H2 y = subst w' (T y) := by
    intro y
    show secondOrderTaylor (ψ y) = _
    rw [hψ, flowMap_apply, secondOrderTaylor, substAlgHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz)
      hasSubst_taylor]
    congr 1; funext i; simp only [hw'def, secondOrderTaylor, substAlgHom_apply]
  have hww : w = w' := by
    refine eq_of_subst_eq (seriesMap_C hT0 κ) hED hw hw' fun k => ?_
    have e1 : subst w (embedding T bv κ k) = C κ⁻¹ * (H1 (bv k) - C (bv k)) := by
      rw [embedding, gramMatrix, ← substAlgHom_apply hsw, map_mul, map_sub, substAlgHom_apply, substAlgHom_apply,
        substAlgHom_apply, subst_C, subst_C]
      congr 2
      rw [hA]; exact (substAlgHom_apply hsw _).symm
    have e2 : subst w' (embedding T bv κ k) = secondOrderTaylor (σ := Unit) (axis i₀ c k) := by
      rw [← solution_eq (c := c) (i₀ := i₀) hD0 hDE k, secondOrderTaylor, substAlgHom_apply,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz) hasSubst_taylor]
      congr 1; funext i; simp only [hw'def, secondOrderTaylor, substAlgHom_apply]
    have hψb : ψ (bv k) = PowerSeries.C (bv k) + if k = i₀ then PowerSeries.C lam * PowerSeries.X else 0 :=
      flowMap_boundary (T := T) (i₀ := i₀) (c := c) hκ hκc hD0 hDE k
    have hψl : ψ lam = PowerSeries.C lam := flowMap_eq_self z hz lam hlam
    rw [e1, e2, hH1]
    have hCC : C κ⁻¹ * C κ = (1 : MvPowerSeries (Unit ⊕ Unit) E) := by
      rw [← map_mul, inv_mul_cancel₀ hκ, map_one]
    by_cases hk : k = i₀
    · rw [if_pos hk] at hψb
      rw [hψb, axis, if_pos hk, secondOrderExpansion_C_mul_X]
      simp only [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, hψb, hψl, coeffSeries_C, coeffSeries_C_mul_X, coeffSeries_X]
      rw [← hκc, map_mul]
      linear_combination (C c * (X (Sum.inl ()) + X (Sum.inr ())) : MvPowerSeries (Unit ⊕ Unit) E) * hCC
    · rw [if_neg hk, add_zero] at hψb
      rw [hψb, axis, if_neg hk, PowerSeries.map_C, hψb, coeffSeries_C, sub_self, mul_zero, map_zero]
  have hH : H1 = H2 := by
    ext y : 1
    rw [hB, hA, RingHom.comp_apply]
    show substAlgHom hsw (T y) = _
    rw [substAlgHom_apply, hww]
  have key := congrArg (coeff (sumEquiv.symm (Finsupp.single () l, Finsupp.single () m))) (congrFun (congrArg DFunLike.coe hH) x)
  rw [hH1, coeff_curryEquiv_symm, isUnit_mvCoeff, isUnit_mvCoeff, PowerSeries.coeff_map] at key
  rw [show H2 x = secondOrderTaylor (σ := Unit) (ψ x) from rfl, coeff_taylorTwoVar, isUnit_mvCoeff] at key
  simp only [Finsupp.single_eq_same, Finsupp.coe_add, Pi.add_apply, comparisonMap, Finset.univ_unique,
    Finset.prod_singleton] at key
  rw [key, Nat.choose_symm_add]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
