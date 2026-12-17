import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Approximation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Set Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms

theorem isComplete_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F) :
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
noncomputable def extensionField (h : L) : MvPowerSeries (Fin m) P :=
  if hh : ∃ f : MvPowerSeries (Fin m) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f ∧ subst hv f = Ψ h then hh.choose else 0

variable {hv Ψ}

lemma extension_spec (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f ∧ subst hv f = Ψ h) (h : L) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (extensionField hv Ψ h) ∧ subst hv (extensionField hv Ψ h) = Ψ h := by
  rw [extensionField, dif_pos (hex h)]
  exact (hex h).choose_spec

lemma extension_eq (hs : NormalizedData hv) (hc : cellwiseInduction hv)
    (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f ∧ subst hv f = Ψ h) {h : L}
    {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (e : subst hv f = Ψ h) : extensionField hv Ψ h = f :=
  eq_of_subst_eq hs hc (extension_spec hex h).1 hf (by rw [(extension_spec hex h).2, e])

lemma subst_C (hs : NormalizedData hv) (a : P) : subst hv (C a : MvPowerSeries (Fin m) P) = C a := by
  rw [hs.subst_eq, comp_C]

noncomputable def extensionAlgebra (hs : NormalizedData hv) (hc : cellwiseInduction hv)
    (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f ∧ subst hv f = Ψ h) :
    L →ₐ[k] MvPowerSeries (Fin m) P where
  toFun := extensionField hv Ψ
  map_one' := extension_eq hs hc hex (by simpa using restrict_C (m := m) (1 : P)) (by
    rw [← coe_substAlgHom hs.isStandard, map_one, map_one])
  map_mul' a b := extension_eq hs hc hex (restrict_mul (extension_spec hex a).1 (extension_spec hex b).1) (by
    rw [subst_mul hs.isStandard, (extension_spec hex a).2, (extension_spec hex b).2, map_mul])
  map_zero' := extension_eq hs hc hex (by simpa using restrict_C (m := m) (0 : P)) (by
    rw [← coe_substAlgHom hs.isStandard, map_zero, map_zero])
  map_add' a b := extension_eq hs hc hex (restrict_add (extension_spec hex a).1 (extension_spec hex b).1) (by
    rw [subst_add hs.isStandard, (extension_spec hex a).2, (extension_spec hex b).2, map_add])
  commutes' c := extension_eq hs hc hex (by rw [MvPowerSeries.algebraMap_apply]; exact restrict_C _) (by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, subst_C hs])

lemma extensionAlgHom_apply (hs : NormalizedData hv) (hc : cellwiseInduction hv)
    (hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f ∧ subst hv f = Ψ h) (h : L) :
    extensionAlgebra hs hc hex h = extensionField hv Ψ h := rfl

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms
