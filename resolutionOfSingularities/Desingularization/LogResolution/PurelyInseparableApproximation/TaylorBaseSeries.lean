import Desingularization.LogResolution.PurelyInseparableApproximation.CoeffVanishInBox
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u

namespace Desingularization.LogResolution.DeckTransformations.RestrictTaylor

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma constantCoeff_baseSeries (T : UltrametricSetting p η n n' j) (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma hasSubst_baseSeries (T : UltrametricSetting p η n n' j) : HasSubst T.st :=
  hasSubst_of_constantCoeff_zero (constantCoeff_baseSeries T)

lemma charP_subfield (S : Subfield P) [CharP P p] : CharP S p :=
  RingHom.charP S.subtype S.subtype_injective p

lemma charP_mvPowerSeries (σ : Type) [CharP P p] : CharP (MvPowerSeries σ P) p :=
  charP_of_injective_algebraMap (algebraMap P _).injective p

theorem exists_ringHom_taylor_eq_subst_baseSeries [Fact p.Prime] [CharP P p] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (T : UltrametricSetting p η n n' j) :
    ∃ tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
    (∀ x, constantCoeff (tay' x) = x) ∧ (∀ m, tay' (T.u m) = C (T.u m : P) + X m) ∧
    (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧
      ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x) := by
  have : CharP T.K' p := charP_subfield T.K'
  have : CharP (MvPowerSeries (Fin n ⊕ Fin n') P) p := charP_mvPowerSeries _
  obtain ⟨T0, hT0, -⟩ := hExistsUniqueTaylorMap T.K' (Fin j) T.u T.opb
  have hst := hasSubst_baseSeries T
  let tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (MvPowerSeries.map T.K'.subtype).comp T0
  let F : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylor.comp (Subfield.inclusion T.le₂)
  let G : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := (substAlgHom hst).toRingHom.comp tay'
  have hF : ∀ x, F x = T.taylor ⟨x, T.le₂ x.2⟩ := fun x => rfl
  have hG : ∀ x, G x = subst T.st (tay' x) := fun x => by
    simp only [G, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, substAlgHom_apply]
  have htay' : ∀ m, tay' (T.u m) = C (T.u m : P) + X m := fun m => by
    simp only [tay', RingHom.comp_apply, hT0.gen m, map_add, map_C, map_X]
    rfl
  have hu : ∀ m, F (T.u m) = G (T.u m) := fun m => by
    rw [hF, hG, htay', subst_add hst, subst_C, subst_X hst, T.st_eq]
    simp
  have hc : ∀ x, constantCoeff (tay' x) = x := fun x => by
    simp only [tay', RingHom.comp_apply, constantCoeff_map, hT0.const x]
    rfl
  have claim : ∀ N (x : T.K'), CoeffVanishInBox (p ^ N) (F x - G x) := by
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
      rw [hI0, coeff_zero_eq_constantCoeff_apply, map_sub, hF, hG, T.constantCoeff_taylor,
        constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_baseSeries T), hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := T.opb.1 x
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply coeffVanishInBox_sum
      intro I _
      have hprod : F (∏ m, T.u m ^ (I m : ℕ)) = G (∏ m, T.u m ^ (I m : ℕ)) := by
        simp only [map_prod, map_pow, hu]
      rw [map_mul, map_mul, hprod, ← mul_sub, map_pow, map_pow, ← sub_pow_char]
      exact (ih (a I)).pow_char.mul_left _
  refine ⟨tay', hc, htay', ?_, ?_⟩
  · intro x I
    simp only [tay', RingHom.comp_apply, coeff_map]
    exact hT0.le x I
  · intro x
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have := sub_eq_zero.mp (eq_zero_of_forall_coeffVanishInBox hp1 (fun N => claim N x))
    rw [← hF, this, hG]

end Desingularization.LogResolution.DeckTransformations.RestrictTaylor
