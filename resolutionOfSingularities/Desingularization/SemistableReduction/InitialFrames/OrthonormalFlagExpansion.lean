import Desingularization.SemistableReduction.InitialFrames.RestrictionProperties
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} (hR : RestrictionProperties T)
include hR

lemma expansion_eq_sum_smul_of_eq_sum {M : ℕ} (h : Fin M → K) (g : K) (c : Fin M → P) (hc : ∀ a, c a ∈ T.K')
    (he : η g = ∑ a, c a * η (h a)) :
    T.H.ex ⟨g, trivial⟩ = ∑ a, c a • T.H.ex ⟨h a, trivial⟩ := by
  have hKK : (⟨η g, T.L_le g⟩ : T.KK) =
      ∑ a, (⟨c a, T.le₂ (hc a)⟩ : T.KK) * ⟨η (h a), T.L_le (h a)⟩ := by
    apply Subtype.ext
    simp [he]
  rw [← restriction_map_eq_expansion, hKK, ← restrictionHom_apply hR, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, restrictionHom_apply, restrictionHom_apply, restriction_eq_C_of_mem_coeffField hR (hc a), restriction_map_eq_expansion, smul_eq_C_mul]

lemma expansion_mem_span_of_mem_span {M : ℕ} (h : Fin M → K) (g : K)
    (hg : η g ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    T.H.ex ⟨g, trivial⟩ ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) ∧
    T.H.ex ⟨g, trivial⟩ ∈ Submodule.span P (Set.range fun a => T.H.ex ⟨h a, trivial⟩) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T.K').1 hg
  have he := expansion_eq_sum_smul_of_eq_sum hR h g (fun a => (c a : P)) (fun a => (c a).2) (by rw [← hc]; rfl)
  rw [he]
  exact ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (c a) (Submodule.subset_span ⟨a, rfl⟩),
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)⟩

theorem exists_isOrthonormalFlag_isLarge (hExistsOrthonormalFlagBasis : ExistsOrthonormalFlag k p) : ∃ (M : ℕ) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P),
    IsOrthonormalFlag T.toTangentSetting h A ∧ T.IsLarge h := by
  classical
  choose c1 hc1 using fun l => (Finsupp.mem_span_range_iff_exists_finsupp).1 (T.H.coord l)
  obtain ⟨y, hy, hyG⟩ := T.indep
  choose c2 hc2 using fun l => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hy l).1
  set S : Finset K := Finset.univ.biUnion (fun l => (c1 l).support.image Subtype.val) ∪
    Finset.univ.biUnion (fun l => (c2 l).support.image Subtype.val)
  obtain ⟨M, hr, h, A, hOrthonormalFlagBasis, -, hspan⟩ := hExistsOrthonormalFlagBasis K P η n n' j T.toTangentSetting T.big 0 Fin.elim0 S
    (linearIndependent_empty_type)
  refine ⟨M, h, A, hOrthonormalFlagBasis, fun l => ?_, y, fun l => ⟨?_, (hy l).2⟩, hyG⟩
  · rw [← hc1 l]
    refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
    exact (expansion_mem_span_of_mem_span hR h g (hspan g (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩)))).2
  · rw [← hc2 l]
    refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
    exact (expansion_mem_span_of_mem_span hR h g (hspan g (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩)))).1

end
end Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation
