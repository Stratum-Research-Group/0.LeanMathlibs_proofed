import Desingularization.LogResolution.ContractionFlows.FlowMap
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open MvPowerSeries

section
variable {R : Type*} [CommRing R]

lemma sumExponentEquiv_symm_eq_iff {σ τ : Type*} (J J' : σ →₀ ℕ) (I I' : τ →₀ ℕ) :
    Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (J, I) = Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (J', I') ↔ J = J' ∧ I = I' := by
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma curryRingEquiv_symm_eq_of_coeff {σ τ : Type*} (G : MvPowerSeries τ (MvPowerSeries σ R)) (F : MvPowerSeries (σ ⊕ τ) R)
    (h : ∀ I J, coeff J (coeff I G) = coeff (Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (J, I)) F) : Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv.symm G = F := by
  ext U
  rw [← Equiv.symm_apply_apply Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv U, Desingularization.NilpotentDerivations.TaylorFlow.coeff_curryRingEquiv_symm, h]

lemma curryRingEquiv_symm_C_C (a : R) : Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv.symm (PowerSeries.C (PowerSeries.C a) : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (C a : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryRingEquiv_symm_eq_of_coeff
  intro I J
  rw [show (PowerSeries.C (PowerSeries.C a) : MvPowerSeries Unit (MvPowerSeries Unit R)) = C (C a) from rfl,
    coeff_C, coeff_C, show (0 : Unit ⊕ Unit →₀ ℕ) = Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (0, 0) by ext (x | x) <;> rfl]
  simp only [sumExponentEquiv_symm_eq_iff]
  by_cases hI : I = 0
  · subst hI
    simp [coeff_C]
  · simp [hI]

lemma curryRingEquiv_symm_C_X : Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv.symm (PowerSeries.C PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryRingEquiv_symm_eq_of_coeff
  intro I J
  rw [show (PowerSeries.C PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) = C (X ()) from rfl,
    coeff_C, coeff_X, Desingularization.NilpotentDerivations.TaylorFlow.single_inl_eq_sumExponentEquiv_symm]
  simp only [sumExponentEquiv_symm_eq_iff]
  by_cases hI : I = 0
  · subst hI
    simp [coeff_X]
  · simp [hI]

lemma curryRingEquiv_symm_X : Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv.symm (PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryRingEquiv_symm_eq_of_coeff
  intro I J
  rw [show (PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) = X () from rfl,
    coeff_X, coeff_X, Desingularization.NilpotentDerivations.TaylorFlow.single_inr_eq_sumExponentEquiv_symm]
  simp only [sumExponentEquiv_symm_eq_iff]
  by_cases hI : I = Finsupp.single () 1
  · subst hI
    simp [coeff_one]
  · simp [hI]

lemma coeff_unit_eq_powerSeries_coeff (f : MvPowerSeries Unit R) (K : Unit →₀ ℕ) :
    coeff K f = PowerSeries.coeff (K ()) f := by
  conv_lhs => rw [Finsupp.unique_single K]
  rfl

lemma constantCoeff_taylorVar (s : Unit) : constantCoeff (Desingularization.NilpotentDerivations.TaylorFlow.taylorVar (R := R) s) = 0 := by simp [Desingularization.NilpotentDerivations.TaylorFlow.taylorVar]

lemma taylorExpansion_C_mul_X (c : R) : Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (PowerSeries.C c * PowerSeries.X : MvPowerSeries Unit R) =
    C c * (X (Sum.inl ()) + X (Sum.inr ())) := by
  rw [map_mul, show (PowerSeries.X : MvPowerSeries Unit R) = X () from rfl, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion_X, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion,
    substAlgHom_apply, show (PowerSeries.C c : MvPowerSeries Unit R) = C c from rfl, subst_C]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]
  {n : ℕ}

theorem coeff_flowMap_coeff_flowMap (T : E →+* MvPowerSeries (Fin n) E) (hT0 : ∀ x, constantCoeff (T x) = x)
    (u : Fin n → E) (hu : ∀ m, T (u m) = C (u m) + X m)
    (hdec : ∀ x : E, ∃ a : (Fin n → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (bv : Fin n → E) (lam κ c : E) (hκ : κ ≠ 0) (hκc : κ * c = lam) (hlam : T lam = C lam)
    (i₀ : Fin n) (D : Fin n → MvPowerSeries (Fin n) E) (hD0 : ∀ i, constantCoeff (D i) = 0)
    (hDE : ∀ m, subst D (scaledSystem T bv κ m) = X m) (hED : ∀ i, subst (scaledSystem T bv κ) (D i) = X i)
    (x : E) (l m : ℕ) :
    PowerSeries.coeff l (flowMap T (fun i => subst (axisLine i₀ c) (D i)) (constantCoeff_subst_axisLine c hD0)
      (PowerSeries.coeff m (flowMap T (fun i => subst (axisLine i₀ c) (D i)) (constantCoeff_subst_axisLine c hD0) x))) =
      ((l + m).choose l : E) *
        PowerSeries.coeff (l + m) (flowMap T (fun i => subst (axisLine i₀ c) (D i)) (constantCoeff_subst_axisLine c hD0) x) := by
  classical
  set z : Fin n → PowerSeries E := fun i => subst (axisLine i₀ c) (D i) with hzdef
  have hz : ∀ i, constantCoeff (z i) = 0 := constantCoeff_subst_axisLine c hD0
  set ψ := flowMap T z hz with hψ
  let H1 : E →+* MvPowerSeries (Unit ⊕ Unit) E :=
    ((Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (σ := Unit) (τ := Unit) (R := E)).symm.toRingHom).comp ((PowerSeries.map ψ).comp ψ)
  let H2 : E →+* MvPowerSeries (Unit ⊕ Unit) E := (Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (R := E)).toRingHom.comp ψ
  have hH1 : ∀ y, H1 y = (Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (σ := Unit) (τ := Unit) (R := E)).symm (PowerSeries.map ψ (ψ y)) :=
    fun y => rfl
  have hH1c : ∀ y, constantCoeff (H1 y) = y := by
    intro y
    rw [← coeff_zero_eq_constantCoeff_apply, show (0 : Unit ⊕ Unit →₀ ℕ) = Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (0, 0) by
      ext (x | x) <;> rfl, hH1, Desingularization.NilpotentDerivations.TaylorFlow.coeff_curryRingEquiv_symm, coeff_unit_eq_powerSeries_coeff, coeff_unit_eq_powerSeries_coeff]
    rw [show (0 : Unit →₀ ℕ) () = 0 from rfl, PowerSeries.coeff_map, coeff_zero_flowMap hT0, coeff_zero_flowMap hT0]
  set w : Fin n → MvPowerSeries (Unit ⊕ Unit) E := fun i => H1 (u i) - C (u i) with hwdef
  have hw : ∀ i, constantCoeff (w i) = 0 := fun i => by
    simp only [hwdef, map_sub, hH1c, constantCoeff_C, sub_self]
  have hsw := hasSubst_of_constantCoeff_zero hw
  have hA : H1 = ((substAlgHom hsw).toRingHom).comp T := by
    refine Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis p u hdec H1 _ (fun m => ?_) (fun y => ?_)
    · show H1 (u m) = substAlgHom hsw (T (u m))
      rw [hu, map_add, substAlgHom_apply, substAlgHom_apply, subst_C, MvPowerSeries.subst_X hsw, hwdef]
      ring
    · show constantCoeff (H1 y) = constantCoeff (substAlgHom hsw (T y))
      rw [hH1c, substAlgHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero hw, hT0]
  set w' : Fin n → MvPowerSeries (Unit ⊕ Unit) E := fun i => Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (z i) with hw'def
  have hw' : ∀ i, constantCoeff (w' i) = 0 := fun i => by
    simp only [hw'def, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_taylorVar, hz]
  have hB : ∀ y, H2 y = subst w' (T y) := by
    intro y
    show Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (ψ y) = _
    rw [hψ, flowMap_apply, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz)
      Desingularization.NilpotentDerivations.TaylorFlow.hasSubst_taylorVar]
    congr 1
    funext i
    simp only [hw'def, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply]
  have hww : w = w' := by
    refine eq_of_subst_eq_of_rightInverse (constantCoeff_scaledSystem hT0 κ) hED hw hw' fun k => ?_
    have e1 : subst w (scaledSystem T bv κ k) = C κ⁻¹ * (H1 (bv k) - C (bv k)) := by
      rw [scaledSystem, taylorSystem, ← substAlgHom_apply hsw, map_mul, map_sub, substAlgHom_apply, substAlgHom_apply,
        substAlgHom_apply, subst_C, subst_C]
      congr 2
      rw [hA]
      exact (substAlgHom_apply hsw _).symm
    have e2 : subst w' (scaledSystem T bv κ k) = Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (axisLine i₀ c k) := by
      rw [← subst_subst_axisLine_scaledSystem (c := c) (i₀ := i₀) hD0 hDE k, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz) Desingularization.NilpotentDerivations.TaylorFlow.hasSubst_taylorVar]
      congr 1
      funext i
      simp only [hw'def, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply]
    have hψb : ψ (bv k) = PowerSeries.C (bv k) + if k = i₀ then PowerSeries.C lam * PowerSeries.X else 0 :=
      flowMap_basis (T := T) (i₀ := i₀) (c := c) hκ hκc hD0 hDE k
    have hψl : ψ lam = PowerSeries.C lam := flowMap_eq_C_of_eq_C z hz lam hlam
    rw [e1, e2, hH1]
    have hCC : C κ⁻¹ * C κ = (1 : MvPowerSeries (Unit ⊕ Unit) E) := by
      rw [← map_mul, inv_mul_cancel₀ hκ, map_one]
    by_cases hk : k = i₀
    · rw [if_pos hk] at hψb
      rw [hψb, axisLine, if_pos hk, taylorExpansion_C_mul_X]
      simp only [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, hψb, hψl, curryRingEquiv_symm_C_C, curryRingEquiv_symm_C_X, curryRingEquiv_symm_X]
      rw [← hκc, map_mul]
      linear_combination (C c * (X (Sum.inl ()) + X (Sum.inr ())) : MvPowerSeries (Unit ⊕ Unit) E) * hCC
    · rw [if_neg hk, add_zero] at hψb
      rw [hψb, axisLine, if_neg hk, PowerSeries.map_C, hψb, curryRingEquiv_symm_C_C, sub_self, mul_zero, map_zero]
  have hH : H1 = H2 := by
    ext y : 1
    rw [hB, hA, RingHom.comp_apply]
    show substAlgHom hsw (T y) = _
    rw [substAlgHom_apply, hww]
  have key := congrArg (coeff (Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (Finsupp.single () l, Finsupp.single () m)))
    (congrFun (congrArg DFunLike.coe hH) x)
  rw [hH1, Desingularization.NilpotentDerivations.TaylorFlow.coeff_curryRingEquiv_symm, coeff_unit_eq_powerSeries_coeff, coeff_unit_eq_powerSeries_coeff, PowerSeries.coeff_map] at key
  rw [show H2 x = Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (ψ x) from rfl, Desingularization.NilpotentDerivations.TaylorFlow.coeff_taylorExpansion, coeff_unit_eq_powerSeries_coeff] at key
  simp only [Finsupp.single_eq_same, Finsupp.coe_add, Pi.add_apply, Desingularization.NilpotentDerivations.TaylorFlow.prodChoose, Finset.univ_unique,
    Finset.prod_singleton] at key
  rw [key, Nat.choose_symm_add]

end

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
