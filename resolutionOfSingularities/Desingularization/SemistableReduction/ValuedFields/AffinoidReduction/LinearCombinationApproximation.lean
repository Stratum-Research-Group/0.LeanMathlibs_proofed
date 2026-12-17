import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BoundedResidueField
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m} (hR : boundedResidueField T)
include hR

lemma exists_linear_combination {M : ℕ} (h : Fin M → K) (g : K) (c : Fin M → P) (hc : ∀ a, c a ∈ T.K')
    (he : η g = ∑ a, c a * η (h a)) :
    T.H.ex ⟨g, trivial⟩ = ∑ a, c a • T.H.ex ⟨h a, trivial⟩ := by
  have hKK : (⟨η g, T.L_le g⟩ : T.KK) =
      ∑ a, (⟨c a, T.le₂ (hc a)⟩ : T.KK) * ⟨η (h a), T.L_le (h a)⟩ := by
    apply Subtype.ext
    simp [he]
  rw [← restrict_L, hKK, ← restrictHom_apply hR, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, restrictHom_apply, restrictHom_apply, restrict_C hR (hc a), restrict_L, smul_eq_C_mul]

lemma exists_mem_span {M : ℕ} (h : Fin M → K) (g : K)
    (hg : η g ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    T.H.ex ⟨g, trivial⟩ ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) ∧
    T.H.ex ⟨g, trivial⟩ ∈ Submodule.span P (Set.range fun a => T.H.ex ⟨h a, trivial⟩) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T.K').1 hg
  have he := exists_linear_combination hR h g (fun a => (c a : P)) (fun a => (c a).2) (by rw [← hc]; rfl)
  rw [he]
  exact ⟨Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ (c a) (Submodule.subset_span ⟨a, rfl⟩),
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)⟩

theorem exists_large (hExistsWeightFrame : ExistsWeightFrame k p) :
    ∃ (M : ℕ) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P),
    IsWeightFrame T.toReductionSetting h A ∧ T.large h := by
  classical
  choose c1 hc1 using fun l => (Finsupp.mem_span_range_iff_exists_finsupp).1 (T.H.coord l)
  obtain ⟨y, hy, hyG⟩ := T.indep
  choose c2 hc2 using fun l => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hy l).1
  set S : Finset K := Finset.univ.biUnion (fun l => (c1 l).support.image Subtype.val) ∪
    Finset.univ.biUnion (fun l => (c2 l).support.image Subtype.val)
  obtain ⟨M, hr, h, A, hWFA, -, hspan⟩ := hExistsWeightFrame K P η n n' j T.toReductionSetting T.big 0 Fin.elim0 S
    (linearIndependent_empty_type)
  refine ⟨M, h, A, hWFA, fun l => ?_, y, fun l => ⟨?_, (hy l).2⟩, hyG⟩
  · rw [← hc1 l]
    refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
    exact (exists_mem_span hR h g (hspan g (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩)))).2
  · rw [← hc2 l]
    refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
    exact (exists_mem_span hR h g (hspan g (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩)))).1

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField
