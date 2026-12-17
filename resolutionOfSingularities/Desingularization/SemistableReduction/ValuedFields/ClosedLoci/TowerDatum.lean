import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RootSetRadical
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

lemma subst_eq_compose {w : Fin j → series j P} (hw : IsAdmissible 0 w) (g : series j P) : subst w g = comparison w g :=
  (comp_eq_subst (isAdmissible_const_zero hw) g).symm

variable (p) in
structure TowerDatum (w : Fin j → series j P) : Prop where
  adm : IsAdmissible 0 w
  jac : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian w)
  bas : ∃ (ι : Type) (_ : Fintype ι) (b : ι → series j P), base w b
  rad : ∃ e c, radius p w e c
  iso : equiv w

lemma tower_succ_eq {w v : Fin j → series j P} (hw : IsAdmissible 0 w) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) :
    (fun m => (subst w (subst (artinSchreier p a π) (v m) : series j P) : series j P)) =
      fun m => comparison w (comparison (artinSchreier p a π) (v m)) := by
  funext m
  rw [subst_eq_compose (isAdmissible_aeval p hp.out.one_lt.le a hπ), subst_eq_compose hw]

theorem tensorProduct_of_tower {r : ℕ} {w : Fin j → series j P} (h : IsTower p r w) : TowerDatum p w := by
  induction h with
  | base v hv =>
    exact ⟨isAdmissible_automorphism hv, constScale_jacobian_aut hv.1, ⟨Unit, inferInstance, _, basis_automorphism hv⟩,
      ⟨0, 0, radical_automorphism hv⟩, isIso_automorphism hv⟩
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hA := isAdmissible_aeval p hp.out.one_lt.le a hπ1.le
    have hV := isAdmissible_automorphism hv
    have hu : IsAdmissible 0 fun m => comparison (artinSchreier p a π) (v m) := isAdmissible_comp hA hV
    rw [tower_succ_eq ih.adm a hπ1.le]
    refine ⟨isAdmissible_comp ih.adm hu, ?_, ?_, ?_,
      isIso_comp ih.adm hu ih.iso (isIso_comp hA hV (isIso_rootSet hπ1) (isIso_automorphism hv))⟩
    · rw [jacobian_comp ih.adm hu le_rfl zero_lt_one]
      refine constScale_mul (constScale_comp ih.adm ?_) ih.jac
      rw [jacobian_comp hA hV le_rfl zero_lt_one]
      exact constScale_mul (constScale_comp hA (constScale_jacobian_aut hv.1)) (constScale_jacobian_aeval p a hπ0)
    · obtain ⟨ι, _, b, hb⟩ := ih.bas
      exact ⟨ι × (Fin p × Unit), inferInstance, _,
        basis_comp ih.adm hu hb (basis_comp hA hV (basis_rootSet hπ1) (basis_automorphism hv))⟩
    · obtain ⟨e, c, hr⟩ := ih.rad
      exact ⟨_, _, radical_comp ih.adm hu hr (radical_comp hA hV (radical_rootSet hπ1) (radical_automorphism hv))⟩

theorem isQuotient_of_tensorProduct {w : Fin j → series j P} (h : TowerDatum p w) : IsQuotient p w := by
  have hs : ∀ g, subst w g = comparison w g := subst_eq_compose h.adm
  refine ⟨fun m => isAdmissible_zero_iff.1 h.adm m, h.jac, ?_, ?_⟩
  · obtain ⟨ι, _, b, hb⟩ := h.bas
    have hb' := basis_reindex (Fintype.equivFin ι) hb
    refine ⟨_, _, hb'.1, fun f hf => ?_, fun c hc i => ?_⟩
    · simp only [hs]; exact hb'.2.1 f hf
    · simp only [hs]; exact hb'.2.2 c hc i
  · obtain ⟨e, c, hr⟩ := h.rad
    refine ⟨e, c, hr.2.1, fun f hf => ?_⟩
    simp only [hs]; exact hr.2.2 f hf

theorem isIso_of_tensorProduct {w : Fin j → series j P} (h : TowerDatum p w) (g : series j P) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (subst w g : series j P) ∧ supNorm (subst w g : series j P) = supNorm g := by
  rw [subst_eq_compose h.adm]
  exact ⟨hasBoundedCoeffs_comp h.adm le_rfl zero_le_one hg, h.iso g hg⟩

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData
