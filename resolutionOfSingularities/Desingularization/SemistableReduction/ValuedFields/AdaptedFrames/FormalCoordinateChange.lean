import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrthogonalVariables
open MvPowerSeries Topology Cardinal
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame

theorem exists_formal_coordinate_change {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTay : Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p) : ofLiftedReductionData k p := by
  intro K P _ _ _ _ _ _ v η n n' j T _ _ _ hBig F hOrth hConst hTens
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  have hxA : ∀ a, F.x a ∈ seriesAlgebra T := fun a => by
    rw [F.x_eq a]
    refine Subring.le_topologicalClosure _ (Subring.sum_mem _ fun l _ => Subring.mul_mem _ ?_ ?_)
    · exact Subring.subset_closure (Or.inl (F.A_mem a l))
    · exact Subring.subset_closure (Or.inr ⟨F.h l, rfl⟩)
  have hK'A : T.K'.toSubring ≤ seriesAlgebra T := fun y hy =>
    Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hy))
  have hLA : ∀ g, η g ∈ seriesAlgebra T := fun g =>
    Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨g, rfl⟩))
  let U : UnitData k p η j :=
    { big := hBig
      P₀ := T.P₀
      K' := T.K'
      N := T.KK
      AA := seriesAlgebra T
      scal := ⟨T.P₀_perf, T.P₀_onto⟩
      P₀_k := T.P₀_k
      le₁ := T.le₁
      le₂ := fun y hy => subalgebra_le T hy
      hL := hLA
      closedN := T.closed
      sph := T.sph
      tens := hTens
      u := T.u
      opb := T.opb
      bigN := exists_large_index (T.KK : Set P) (fun c => T.le₂ (T.le₁ (T.P₀_k c))) T.small.1 T.small.2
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
      I := ideal T.K' F.x F.x_le
      I_eq := fun Gb => Iff.rfl
      OO := taylorValuationRing T
      cO := (Subring.isClosed_topologicalClosure _).completeSpace_coe
      O := bounded (Fin j) P
      O_eq := fun f => Iff.rfl
      jA := algebraToRing T hTay
      jO := valuationRingToRing T
      taylorExpansion := taylorExpansionValuationRing T hTay
      taylorExpansion_coeff := coeff_taylorPolynomial T hTay
      taylorExpansion_unit := isUnit_taylorPolynomial T hTay
      taylorExpansion_le := degree_taylorPolynomial_le T hTay
      compat := fun g => Subtype.ext (Subtype.ext (by
        rw [coe_inclusion_subalgebra, coe_inclusion_integers, coe_ringHom, coe_sectionHom, coe_taylorExpansion]
        exact maps_compatible T hTay g))
      orthO := fun s m hm1 horth c ρ hρ => isOrthogonal_X T hTay hOrth hBig s m hm1 horth c ρ hρ
      dense := fun f ε hε => by
        have hf : (f : bounded (Fin n ⊕ Fin n') P) ∈ closure (baseRing (structureMapRing T) (comparisonMapField T) : Set _) := f.2
        obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.1 hf ε hε
        obtain ⟨s, c, g, rfl⟩ := mem_integerSubring_iff _ _ hr
        refine ⟨s, c, g, ?_⟩
        have hco : (taylorValuationRing T).subtype (∑ i, valuationRingToRing T (c i) * algebraToRing T hTay ⟨η (g i), hLA (g i)⟩) =
            ∑ i, structureMapRing T (c i) * comparisonMapField T (g i) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul]; rfl
        show ‖(f : bounded (Fin n ⊕ Fin n') P) - (taylorValuationRing T).subtype _‖ < ε
        rw [hco, ← dist_eq_norm]; exact hd }
  have hFrom : U.EquivData T F :=
    { P₀ := rfl
      K' := rfl
      N := rfl
      AA := rfl
      M := rfl
      u := fun i => rfl
      h := fun a => rfl
      A := fun a l => rfl
      e := (bounded (Fin n ⊕ Fin n') P).val.toRingHom.comp (taylorValuationRing T).subtype
      e_iso := fun f => ⟨(f : bounded (Fin n ⊕ Fin n') P).2, rfl⟩
      e_A := fun y hy => rfl
      e_O := fun c => coe_sectionHom T c
      act := fun g τ σ hg hτ hdet hσ hσ0 htay hst => by
        obtain ⟨H, hHn, hHe⟩ := smul_X T g τ σ hg.1 hτ hdet hσ hσ0 htay hst
        refine ⟨H, ⟨hHn, fun g' => ?_, hσ, hσ0, fun c c' hc => ?_⟩, hHe⟩
        · apply Subtype.ext; apply Subtype.ext
          rw [hHe]; exact htay g'
        · apply Subtype.ext; apply Subtype.ext
          rw [hHe]
          change subst τ (map (g : P →+* P) ((valuationRingToRing T c : bounded (Fin n ⊕ Fin n') P) : MvPowerSeries _ P)) =
            ((valuationRingToRing T c' : bounded (Fin n ⊕ Fin n') P) : MvPowerSeries _ P)
          rw [coe_inclusion_integers, coe_inclusion_integers, coe_sectionHom, coe_sectionHom,
            subst_map_substSeries T (fun m => (hτ m).2) (g : P →+* P) hσ0 hst, hc] }
  refine ⟨U, ⟨hFrom⟩, fun g hg => ?_⟩
  have hg' : IsIsoOver (Set.range fun h => (extendedIdeal hBig).i (η h)) g :=
    ⟨hg.1, fun x hx => hg.2 x (by obtain ⟨h, rfl⟩ := hx; exact ⟨h, rfl⟩)⟩
  obtain ⟨τ, σ, hτ, hdet, hσ, hσ0, htay, hst⟩ := T.act (extendedIdeal hBig) g hg'
  obtain ⟨H, hH, -⟩ := hFrom.act g τ σ hg hτ hdet hσ hσ0 (fun h => htay h) (fun i => hst i)
  exact ⟨H, σ, hH, trivial⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
