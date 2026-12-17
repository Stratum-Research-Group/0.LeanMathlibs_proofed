import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.PowerSeriesBox
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma map_const (T : ReductionSetting p η n n' j) (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.taylorExpansion_coeff, constantCoeff_C, sub_self]

lemma hasSubst_of_constantCoeff_zero (T : ReductionSetting p η n n' j) : HasSubst T.st :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (map_const T)

lemma charP_subfield (S : Subfield P) [CharP P p] : CharP S p :=
  RingHom.charP S.subtype S.subtype_injective p

lemma charP_powerSeries (σ : Type) [CharP P p] : CharP (MvPowerSeries σ P) p :=
  charP_of_injective_algebraMap (algebraMap P _).injective p

theorem exists_taylor_factorization [Fact p.Prime] [CharP P p] (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) (T : ReductionSetting p η n n' j) :
    ∃ tay' : T.K' →+* series j P,
    (∀ x, constantCoeff (tay' x) = x) ∧ (∀ m, tay' (T.u m) = C (T.u m : P) + X m) ∧
    (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧
      ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x) := by
  have : CharP T.K' p := charP_subfield T.K'
  have : CharP (MvPowerSeries (Fin n ⊕ Fin n') P) p := charP_powerSeries _
  obtain ⟨T0, hT0, -⟩ := hTaylorExpansion T.K' (Fin j) T.u T.opb
  have hst := hasSubst_of_constantCoeff_zero T
  let tay' : T.K' →+* series j P := (MvPowerSeries.map T.K'.subtype).comp T0
  let F : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylorExpansion.comp (Subfield.inclusion T.le₂)
  let G : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := (substAlgHom hst).toRingHom.comp tay'
  have hF : ∀ x, F x = T.taylorExpansion ⟨x, T.le₂ x.2⟩ := fun x => rfl
  have hG : ∀ x, G x = subst T.st (tay' x) := fun x => by
    simp only [G, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substAlgHom_apply]
  have htay' : ∀ m, tay' (T.u m) = C (T.u m : P) + X m := fun m => by
    simp only [tay', RingHom.comp_apply, hT0.gen m, map_add, map_C, map_X]
    rfl
  have hu : ∀ m, F (T.u m) = G (T.u m) := fun m => by
    rw [hF, hG, htay', subst_add hst, subst_C, subst_X hst, T.st_eq]
    simp
  have hc : ∀ x, constantCoeff (tay' x) = x := fun x => by
    simp only [tay', RingHom.comp_apply, constantCoeff_map, hT0.const x]
    rfl
  have claim : ∀ N (x : T.K'), IsInBox (p ^ N) (F x - G x) := by
    intro N
    induction N with
    | zero =>
      intro x I hI
      have hI0 : I = 0 := by
        ext m
        have := hI m
        simp only [pow_zero] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [hI0, coeff_zero_eq_constantCoeff_apply, map_sub, hF, hG, T.taylorExpansion_coeff,
        constantCoeff_subst_zero (map_const T), hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := T.opb.1 x
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply mem_box_sum
      intro I _
      have hprod : F (∏ m, T.u m ^ (I m : ℕ)) = G (∏ m, T.u m ^ (I m : ℕ)) := by
        simp only [map_prod, map_pow, hu]
      rw [map_mul, map_mul, hprod, ← mul_sub, map_pow, map_pow, ← sub_pow_char]
      exact (ih (a I)).pow.mul_left _
  refine ⟨tay', hc, htay', ?_, ?_⟩
  · intro x I
    simp only [tay', RingHom.comp_apply, coeff_map]
    exact hT0.le x I
  · intro x
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have := sub_eq_zero.mp (eq_zero_of_mem_box hp1 (fun N => claim N x))
    rw [← hF, this, hG]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints
