import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorExpansionBounds
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.HasseDerivative
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.VariableEmbedding
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

theorem exists_root_of_taylor_bound {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : ExtensionKind) : chartTargetRing k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  have : IsAlgClosed Y.P₀ := Y.big₀.ac
  obtain ⟨hTay, hKK, hOnly⟩ :=
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.expansion_exists (k := k) (p := p) κ K P v η n t s j hj hv hfr hsj Y
  refine ⟨?_, fun h => ⟨hKK h, hTay h _ rfl⟩, hOnly,
    fun x hx => TaylorRootBound.taylor_C Y.T.toReductionSetting Y.tay' Y.tay'_c x hx,
    fun x I => TaylorRootBound.taylor_mem Y.T.toReductionSetting Y.tay' Y.tay'_c Y.tay'_u x I, ?_⟩
  · intro f f' I hf'
    let ξ' : Y.O →+* Y.KKj := Y.ξ.codRestrict Y.KKj Y.O_le
    have hb : IsBounded (hasseDeriv I (f : series n Y.P₀)) :=
      Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FiberCoefficients.isBounded_hasseDeriv I ((Y.O_eq _).1 f.2)
    have hT := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FiberCoefficients.taylor_eq_hasseDeriv (p := p) Y.O Y.O_eq Y.ξ (Y.tayj.comp ξ')
      (fun g => by rw [RingHom.comp_apply, Y.tayj_c]; rfl)
      (fun m hm => by
        have : ξ' ⟨X m, hm⟩ = Y.εj m := Subtype.ext ((Y.εj_eq m ⟨X m, hm⟩ rfl).symm)
        rw [RingHom.comp_apply, this, Y.tayj_ε, ← (Y.εj_eq m ⟨X m, hm⟩ rfl)])
      (fun x => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos) f I ((Y.O_eq _).2 hb)
    have e1 : (⟨Y.ξ f, Y.O_le f⟩ : Y.KKj) = ξ' f := rfl
    rw [e1, ← RingHom.comp_apply, hT]
    exact congrArg Y.ξ (Subtype.ext hf'.symm)
  · intro m x hx
    have hm : ((Fin.castLE hj m : Fin n) : ℕ) < j := by simp
    let b : basisSet n j := ⟨Fin.castLE hj m, hm⟩
    let h : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem b⟩
    have hxKj : (x : P) ∈ Y.Kj := by rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) x.2
    have hxKKj : (x : P) ∈ Y.KKj := Y.Kj_le hxKj
    have h1 : Y.tayj ⟨x, hxKKj⟩ = Y.S.Φ h := hTay h _ hx
    have h2 : Y.S.Φ h = chartLift hj (beta Y.S hj m) :=
      Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator.eq_embed_of_varsIn hj (Y.S.base b)
    have h3 : beta Y.S hj m = subst Y.w (Y.β' m) := (Y.st.fac m).2
    have hw : HasSubst Y.w := hasSubst_of_constantCoeff_zero fun i => (Y.st.quot.1 i).2
    have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun i => (Y.c_int i).2
    have hst : HasSubst Y.T.st := hasSubst_of_constantCoeff_zero fun i => by
      rw [Y.T.st_eq, map_sub, Y.T.taylorExpansion_coeff, constantCoeff_C, sub_self]
    have hupw : HasSubst fun i => chartLift hj (Y.w i) := hasSubst_of_constantCoeff_zero fun i => by
      rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator.constantCoeff_embed, (Y.st.quot.1 i).2]
    have hup : chartLift hj (subst Y.w (Y.β' m)) = subst (fun i => chartLift hj (Y.w i)) (Y.β' m) := by
      simp only [chartLift]
      rw [subst_comp_subst_apply hw (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator.hasSubst_embed hj)]
    have key : subst Y.T.st (Y.tay' x) = subst Y.T.st (Y.β' m) := by
      calc subst Y.T.st (Y.tay' x) = Y.T.taylorExpansion ⟨x, Y.T.le₂ x.2⟩ := (Y.tay'_eq x).symm
        _ = subst Y.c (Y.tayj ⟨x, hxKKj⟩) := Y.coefficient_taylor ⟨x, hxKKj⟩ (Y.T.le₂ x.2)
        _ = subst Y.c (subst (fun i => chartLift hj (Y.w i)) (Y.β' m)) := by rw [h1, h2, h3, hup]
        _ = subst (fun i => subst Y.c (chartLift hj (Y.w i))) (Y.β' m) :=
          subst_comp_subst_apply hupw hc _
        _ = subst Y.T.st (Y.β' m) := by
          congr 1; funext i; exact (Y.w_eq i).symm
    have hbd : IsBounded (Y.tay' x - Y.β' m) :=
      SeriesComposition.hasBoundedCoeffs_sub ⟨‖x‖, Y.tay'_le x⟩ (Y.st.fac m).1
    have hs0 : subst Y.T.st (Y.tay' x - Y.β' m) = 0 := by
      rw [← coe_substAlgHom hst, map_sub, coe_substAlgHom hst, key, sub_self]
    have hiso := Y.T.st_iso _ hbd
    rw [hs0, SeriesComposition.supNorm_zero] at hiso
    exact sub_eq_zero.1 (SeriesComposition.eq_zero_of_supNorm_eq_zero hbd hiso.symm)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
