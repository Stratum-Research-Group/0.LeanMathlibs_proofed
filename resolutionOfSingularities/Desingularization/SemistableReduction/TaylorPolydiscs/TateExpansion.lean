import Desingularization.SemistableReduction.TaylorPolydiscs.SupNormApproximation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Set Filter Topology

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RestrictedExpansion

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  obtain ⟨x, hx⟩ := h (range fun n => (u n, (1 / 2 : ℝ) ^ n)) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max n m), (hu n _ _ (le_max_left _ _) le_rfl).le,
      (hu m _ _ (le_max_right _ _) le_rfl).le⟩)
  refine ⟨x, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)))⟩
  exact Metric.mem_closedBall'.1 (mem_iInter₂.1 hx _ ⟨n, rfl⟩)

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

section
variable (hv : Fin m → MvPowerSeries (Fin m) P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

open Classical in
noncomputable def expansion (h : L) : MvPowerSeries (Fin m) P :=
  if hh : ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h then hh.choose else 0

variable {hv Ψ}

lemma isRestricted_expansion_and_subst_eq (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h) (h : L) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (expansion hv Ψ h) ∧ subst hv (expansion hv Ψ h) = Ψ h := by
  rw [expansion, dif_pos (hex h)]
  exact (hex h).choose_spec

lemma expansion_eq_of_subst_eq (hs : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv)
    (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h) {h : L}
    {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (e : subst hv f = Ψ h) : expansion hv Ψ h = f :=
  eq_of_subst_eq hs hc (isRestricted_expansion_and_subst_eq hex h).1 hf (by rw [(isRestricted_expansion_and_subst_eq hex h).2, e])

lemma subst_C (hs : IsIntegralVanishingAtZero hv) (a : P) : subst hv (C a : MvPowerSeries (Fin m) P) = C a := by
  rw [hs.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

noncomputable def expansionAlgHom (hs : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv)
    (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h) :
    L →ₐ[k] MvPowerSeries (Fin m) P where
  toFun := expansion hv Ψ
  map_one' := expansion_eq_of_subst_eq hs hc hex (by simpa using isRestricted_C (m := m) (1 : P)) (by
    rw [← coe_substAlgHom hs.hasSubst, map_one, map_one])
  map_mul' a b := expansion_eq_of_subst_eq hs hc hex (isRestricted_mul (isRestricted_expansion_and_subst_eq hex a).1 (isRestricted_expansion_and_subst_eq hex b).1) (by
    rw [subst_mul hs.hasSubst, (isRestricted_expansion_and_subst_eq hex a).2, (isRestricted_expansion_and_subst_eq hex b).2, map_mul])
  map_zero' := expansion_eq_of_subst_eq hs hc hex (by simpa using isRestricted_C (m := m) (0 : P)) (by
    rw [← coe_substAlgHom hs.hasSubst, map_zero, map_zero])
  map_add' a b := expansion_eq_of_subst_eq hs hc hex (isRestricted_add (isRestricted_expansion_and_subst_eq hex a).1 (isRestricted_expansion_and_subst_eq hex b).1) (by
    rw [subst_add hs.hasSubst, (isRestricted_expansion_and_subst_eq hex a).2, (isRestricted_expansion_and_subst_eq hex b).2, map_add])
  commutes' c := expansion_eq_of_subst_eq hs hc hex (by rw [MvPowerSeries.algebraMap_apply]; exact isRestricted_C _) (by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, subst_C hs])

lemma expansionAlgHom_apply (hs : IsIntegralVanishingAtZero hv) (hc : ReductionsAlgIndependent hv)
    (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h) (h : L) :
    expansionAlgHom hs hc hex h = expansion hv Ψ h := rfl

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RestrictedExpansion
