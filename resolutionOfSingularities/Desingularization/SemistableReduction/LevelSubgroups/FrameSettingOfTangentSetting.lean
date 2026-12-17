import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.NormPreservingSubringEquiv
open MvPowerSeries Topology Cardinal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring Desingularization.PolydiscAutomorphisms.SubstitutionInverse

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames

theorem existsFrameSettingOfTangentSetting_of_existsUniqueTaylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTay : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) : ExistsFrameSettingOfTangentSetting k p := by
  intro K P _ _ _ _ _ _ v η n n' j T _ _ _ hBig F hOrth hConst hTens
  have : CompleteSpace P := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete hBig.sph
  have hxA : ∀ a, F.x a ∈ generatedClosedSubring T := fun a => by
    rw [F.x_eq a]
    refine Subring.le_topologicalClosure _ (Subring.sum_mem _ fun l _ => Subring.mul_mem _ ?_ ?_)
    · exact Subring.subset_closure (Or.inl (F.A_mem a l))
    · exact Subring.subset_closure (Or.inr ⟨F.h l, rfl⟩)
  have hK'A : T.K'.toSubring ≤ generatedClosedSubring T := fun y hy =>
    Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hy))
  have hLA : ∀ g, η g ∈ generatedClosedSubring T := fun g =>
    Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨g, rfl⟩))
  let U : FrameSetting k p η j :=
    { big := hBig
      P₀ := T.P₀
      K' := T.K'
      N := T.KK
      AA := generatedClosedSubring T
      scal := ⟨T.P₀_perf, T.P₀_onto⟩
      P₀_k := T.P₀_k
      le₁ := T.le₁
      le₂ := fun y hy => mem_ambientField_of_mem_generatedClosedSubring T hy
      hL := hLA
      closedN := T.closed
      sph := T.sph
      tens := hTens
      u := T.u
      opb := T.opb
      bigN := hasGaussPoints_of_card_lt (T.KK : Set P) (fun c => T.le₂ (T.le₁ (T.P₀_k c))) T.small.1 T.small.2
      small := ⟨T.small.2, T.small.1⟩
      const := hConst
      M := F.M
      h := F.h
      A := F.A
      A_mem := F.A_mem
      diag := F.diag
      tri := F.tri
      x := F.x
      x_eq := F.x_eq
      orth := F.orth
      aff := ⟨fun a => ⟨hxA a, F.x_le a⟩, Subring.isClosed_topologicalClosure _, hK'A, F.aff⟩
      I := smallReductionIdeal T.K' F.x F.x_le
      I_eq := fun Gb => Iff.rfl
      OO := substTaylorSubring T
      cO := (Subring.isClosed_topologicalClosure _).completeSpace_coe
      O := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P
      O_eq := fun f => Iff.rfl
      jA := closedSubringToSubstTaylor T hTay
      jO := boundedToSubstTaylor T
      taylor := coeffFieldTaylorBounded T hTay
      constantCoeff_taylor := constantCoeff_coeffFieldTaylorInAmbient T hTay
      taylor_baseCoords := coeffFieldTaylorInAmbient_baseCoords T hTay
      norm_coeff_taylor_le := norm_coeff_coeffFieldTaylorInAmbient_le T hTay
      compat := fun g => Subtype.ext (Subtype.ext (by
        rw [coe_closedSubringToSubstTaylor, coe_boundedToSubstTaylor, coe_ambientTaylorBounded, coe_substBounded, coe_coeffFieldTaylorBounded]
        exact taylor_coeffField_eq_subst_toDisc T hTay g))
      orthO := fun s m hm1 horth c ρ hρ => norm_sum_le_iff_of_orthogonal T hTay hOrth hBig s m hm1 horth c ρ hρ
      dense := fun f ε hε => by
        have hf : (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) ∈ closure (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring (substBounded T) (baseFieldTaylorBounded T) : Set _) := f.2
        obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.1 hf ε hε
        obtain ⟨s, c, g, rfl⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_sum_eq_of_mem_imagesSubring _ _ hr
        refine ⟨s, c, g, ?_⟩
        have hco : (substTaylorSubring T).subtype (∑ i, boundedToSubstTaylor T (c i) * closedSubringToSubstTaylor T hTay ⟨η (g i), hLA (g i)⟩) =
            ∑ i, substBounded T (c i) * baseFieldTaylorBounded T (g i) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul]; rfl
        show ‖(f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) - (substTaylorSubring T).subtype _‖ < ε
        rw [hco, ← dist_eq_norm]; exact hd }
  have hFrom : U.DerivedFrom T F :=
    { P₀ := rfl
      K' := rfl
      N := rfl
      AA := rfl
      M := rfl
      u := fun i => rfl
      h := fun a => rfl
      A := fun a l => rfl
      e := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P).val.toRingHom.comp (substTaylorSubring T).subtype
      e_iso := fun f => ⟨(f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P).2, rfl⟩
      e_A := fun y hy => rfl
      e_O := fun c => coe_substBounded T c
      act := fun g τ σ hg hτ hdet hσ hσ0 htay hst => by
        obtain ⟨H, hHn, hHe⟩ := exists_normPreserving_ringEquiv_substTaylorSubring T g τ σ hg.1 hτ hdet hσ hσ0 htay hst
        refine ⟨H, ⟨hHn, fun g' => ?_, hσ, hσ0, fun c c' hc => ?_⟩, hHe⟩
        · apply Subtype.ext; apply Subtype.ext
          rw [hHe]; exact htay g'
        · apply Subtype.ext; apply Subtype.ext
          rw [hHe]
          change subst τ (map (g : P →+* P) ((boundedToSubstTaylor T c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries _ P)) =
            ((boundedToSubstTaylor T c' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries _ P)
          rw [coe_boundedToSubstTaylor, coe_boundedToSubstTaylor, coe_substBounded, coe_substBounded,
            subst_map_subst_toDisc T (fun m => (hτ m).2) (g : P →+* P) hσ0 hst, hc] }
  refine ⟨U, ⟨hFrom⟩, fun g hg => ?_⟩
  have hg' : IsIsometryFixing (Set.range fun h => (reflExtension hBig).i (η h)) g :=
    ⟨hg.1, fun x hx => hg.2 x (by obtain ⟨h, rfl⟩ := hx; exact ⟨h, rfl⟩)⟩
  obtain ⟨τ, σ, hτ, hdet, hσ, hσ0, htay, hst⟩ := T.act (reflExtension hBig) g hg'
  obtain ⟨H, hH, -⟩ := hFrom.act g τ σ hg hτ hdet hσ hσ0 (fun h => htay h) (fun i => hst i)
  exact ⟨H, σ, hH, trivial⟩

end Desingularization.SemistableReduction.AnalyticFrames
