import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateSubstitution
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
open MvPowerSeries

lemma single_add_mapDomain_some {σ : Type*} (m : ℕ) (I : σ →₀ ℕ) :
    Finsupp.single none m + Finsupp.mapDomain some I = I.optionElim m := by
  ext a
  cases a with
  | none =>
    rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.optionElim_apply_none, add_zero]
  | some x =>
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp),
      Finsupp.mapDomain_apply_of_injective (Option.some_injective _), Finsupp.optionElim_apply_some, zero_add]

lemma optionEquivLeft_rename_some {σ : Type*} {R : Type*} [CommRing R] (f : MvPowerSeries σ R) :
    optionEquivLeft σ R (rename (Function.Embedding.some : σ ↪ Option σ) f) = PowerSeries.C f := by
  ext m x
  rw [coeff_coeff_optionEquivLeft, PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    have h := coeff_embDomain_rename (R := R) (Function.Embedding.some) f x
    rw [Finsupp.embDomain_eq_mapDomain] at h
    rw [← single_add_mapDomain_some, Finsupp.single_zero, zero_add]
    exact h
  · rw [coeff_rename_eq_zero, coeff_zero]
    rintro ⟨y, hy⟩
    have := congrArg (fun z : Option σ →₀ ℕ => z none) hy
    simp only [Finsupp.optionElim_apply_none] at this
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at this
    exact hm this.symm

lemma coeff_optionElim_rename {σ : Type*} {R : Type*} [CommRing R] (g : MvPowerSeries σ R)
    (m : ℕ) (I : σ →₀ ℕ) :
    coeff (I.optionElim m) (rename (Function.Embedding.some : σ ↪ Option σ) g) =
      if m = 0 then coeff I g else 0 := by
  rw [← coeff_coeff_optionEquivLeft, optionEquivLeft_rename_some, PowerSeries.coeff_C]
  split_ifs <;> simp

lemma zero_eq_optionElim {σ : Type*} : (0 : Option σ →₀ ℕ) = (0 : σ →₀ ℕ).optionElim 0 := by
  rw [Finsupp.optionElim_zero, Finsupp.single_zero]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ} {K' : Subfield P}

noncomputable def Trajectory (tay' : K' →+* MvPowerSeries (Fin n) P) :
    PowerSeries K' →+* MvPowerSeries (Option (Fin n)) P :=
  ((optionEquivLeft (Fin n) P).symm.toRingHom).comp (PowerSeries.map tay')

noncomputable def flow (tay' : K' →+* MvPowerSeries (Fin n) P) (ψ : K' →+* PowerSeries K')
    (u : Fin n → K') (i : Fin n) : MvPowerSeries (Option (Fin n)) P :=
  Trajectory tay' (ψ (u i)) - C ((u i : K') : P)

lemma optionEquivLeft_substMap (tay' : K' →+* MvPowerSeries (Fin n) P) (f : PowerSeries K') :
    optionEquivLeft (Fin n) P (Trajectory tay' f) = PowerSeries.map tay' f := by
  simp only [Trajectory, RingHom.comp_apply]
  exact (optionEquivLeft (Fin n) P).apply_symm_apply _

lemma coeff_substMap (tay' : K' →+* MvPowerSeries (Fin n) P) (f : PowerSeries K') (m : ℕ)
    (I : Fin n →₀ ℕ) :
    coeff (I.optionElim m) (Trajectory tay' f) = coeff I (tay' (PowerSeries.coeff m f)) := by
  rw [← coeff_coeff_optionEquivLeft, optionEquivLeft_substMap, PowerSeries.coeff_map]

lemma constantCoeff_substMap (tay' : K' →+* MvPowerSeries (Fin n) P) (f : PowerSeries K') :
    constantCoeff (Trajectory tay' f) = constantCoeff (tay' (PowerSeries.coeff 0 f)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, zero_eq_optionElim, coeff_substMap,
    coeff_zero_eq_constantCoeff_apply]

lemma coeff_changeOfVariables (tay' : K' →+* MvPowerSeries (Fin n) P) (ψ : K' →+* PowerSeries K')
    (u : Fin n → K') (i : Fin n) (m : ℕ) (I : Fin n →₀ ℕ) :
    coeff (I.optionElim m) (flow tay' ψ u i) = coeff I (tay' (PowerSeries.coeff m (ψ (u i)))) -
      (if m = 0 then coeff I (C ((u i : K') : P)) else 0) := by
  rw [flow, map_sub, coeff_substMap,
    show (C ((u i : K') : P) : MvPowerSeries (Option (Fin n)) P) =
      rename (Function.Embedding.some : Fin n ↪ Option (Fin n)) (C ((u i : K') : P)) by
      rw [rename_C], coeff_optionElim_rename]

lemma substMap_C (tay' : K' →+* MvPowerSeries (Fin n) P) (y : K') :
    Trajectory tay' (PowerSeries.C y) =
      subst (fun m => (X (some m) : MvPowerSeries (Option (Fin n)) P)) (tay' y) := by
  apply (optionEquivLeft (Fin n) P).injective
  have e : (fun m => (X (some m) : MvPowerSeries (Option (Fin n)) P)) =
      X ∘ ⇑(Function.Embedding.some : Fin n ↪ Option (Fin n)) := rfl
  rw [optionEquivLeft_substMap, PowerSeries.map_C, e, ← rename_eq_subst, optionEquivLeft_rename_some]

lemma substMap_X (tay' : K' →+* MvPowerSeries (Fin n) P) :
    Trajectory tay' PowerSeries.X = (X none : MvPowerSeries (Option (Fin n)) P) := by
  apply (optionEquivLeft (Fin n) P).injective
  rw [optionEquivLeft_substMap, PowerSeries.map_X, optionEquivLeft_X_none]

theorem changeOfVariables_spec {p : ℕ} [Fact p.Prime] [CharP P p] (tay' : K' →+* MvPowerSeries (Fin n) P)
    (u : Fin n → K') (htc : ∀ x, constantCoeff (tay' x) = (x : P))
    (htu : ∀ m, tay' (u m) = C ((u m : K') : P) + X m)
    (htle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖)
    (hdec : ∀ x : K', ∃ a : (Fin n → Fin p) → K', x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (ψ : K' →+* PowerSeries K') (hψc : ∀ x, PowerSeries.coeff 0 (ψ x) = x)
    (hψu1 : ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (u i))‖ ≤ 1) :
    (∀ i, AdditiveCurves.IntegralityCondition (flow tay' ψ u i) ∧ constantCoeff (flow tay' ψ u i) = 0) ∧
    (∀ i (I : Fin n →₀ ℕ), coeff (Finsupp.mapDomain some I) (flow tay' ψ u i) =
      coeff I (X i : MvPowerSeries (Fin n) P)) ∧
    (∀ i (m : ℕ) (I : Fin n →₀ ℕ), 0 < m →
      coeff (Finsupp.single none m + Finsupp.mapDomain some I) (flow tay' ψ u i) =
        coeff I (tay' (PowerSeries.coeff m (ψ (u i))))) ∧
    (∀ x, subst (flow tay' ψ u) (tay' x) = Trajectory tay' (ψ x)) := by
  classical
  have hU : ∀ U : Option (Fin n) →₀ ℕ, U = U.some.optionElim (U none) :=
    fun U => (Finsupp.optionElim_some U).symm
  have h0 : ∀ i I, coeff (I.optionElim 0) (flow tay' ψ u i) =
      coeff I (X i : MvPowerSeries (Fin n) P) := by
    intro i I
    rw [coeff_changeOfVariables, if_pos rfl, hψc, htu, map_add]
    ring
  have hpos : ∀ i m I, 0 < m → coeff (I.optionElim m) (flow tay' ψ u i) =
      coeff I (tay' (PowerSeries.coeff m (ψ (u i)))) := by
    intro i m I hm
    rw [coeff_changeOfVariables, if_neg hm.ne', sub_zero]
  have hcc : ∀ i, constantCoeff (flow tay' ψ u i) = 0 := by
    intro i
    rw [← coeff_zero_eq_constantCoeff_apply, zero_eq_optionElim, h0,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
  refine ⟨fun i => ⟨fun U => ?_, hcc i⟩, fun i I => ?_, fun i m I hm => ?_, fun x => ?_⟩
  · rw [hU U]
    rcases Nat.eq_zero_or_pos (U none) with h | h
    · rw [h, h0, coeff_X]
      split_ifs <;> simp
    · rw [hpos _ _ _ h]
      exact (htle _ _).trans (hψu1 i _ h)
  · have e := single_add_mapDomain_some 0 I
    rw [Finsupp.single_zero, zero_add] at e
    rw [e, h0]
  · rw [single_add_mapDomain_some, hpos _ _ _ hm]
  · have hs : HasSubst (flow tay' ψ u) := hasSubst_of_constantCoeff_zero hcc
    have key := eq_of_pBasis p u hdec ((substAlgHom (R := P) hs).toRingHom.comp tay')
      ((Trajectory tay').comp ψ) ?_ ?_
    · have := congrArg (fun F : K' →+* MvPowerSeries (Option (Fin n)) P => F x) key
      simpa using this
    · intro m
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        substAlgHom_apply]
      rw [htu, subst_add hs, subst_C, subst_X hs, flow]
      ring
    · intro y
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        substAlgHom_apply]
      rw [constantCoeff_subst_zero hcc, htc, constantCoeff_substMap, hψc, htc]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
