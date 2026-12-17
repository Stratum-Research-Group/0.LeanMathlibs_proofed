import Desingularization.LogResolution.IsometricExtensions.RelativelyAlgClosedClosure
import Desingularization.CompleteValuedFields.AmalgamationDefs
open Cardinal Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u

lemma exists_norm_eq_one_forall_one_le_norm_sub_sndHom {S P : Type u} [NormedField S] [IsUltrametricDist S] [NormedField P]
    [IsUltrametricDist P] {A : Subfield S} {G : Subring (S × P)} (hG : IsIsometricGraph A G) (F : Subfield S)
    (hB : ∀ c : G, fstHom G c ∈ closure (F : Set S)) (hcard : #F < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    ∃ y : P, ‖y‖ = 1 ∧ ∀ c : G, 1 ≤ ‖y - sndHom G c‖ := by
  classical
  let Z : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := {r | ∃ c : G, ‖sndHom G c‖ ≤ 1 ∧ residue (sndHom G c) = r}
  have hZ : #Z ≤ #F := by
    choose c hc1 hc2 using fun r : Z => r.2
    have : ∀ r : Z, ∃ a : F, ‖fstHom G (c r) - a‖ < 1 := fun r => by
      obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 (hB (c r)) 1 one_pos
      exact ⟨⟨a, ha⟩, by rwa [dist_eq_norm] at hd⟩
    choose a ha using this
    refine Cardinal.mk_le_of_injective (f := a) fun r r' hrr => ?_
    have h1 : ‖fstHom G (c r) - fstHom G (c r')‖ < 1 := by
      have : fstHom G (c r) - fstHom G (c r') = (fstHom G (c r) - a r) + -(fstHom G (c r') - a r') := by
        rw [hrr]; ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (ha r) (by rw [norm_neg]; exact ha r'))
    rw [norm_fstHom_sub_eq_norm_sndHom_sub hG] at h1
    apply Subtype.ext
    rw [← hc2 r, ← hc2 r']
    exact (residue_eq_residue_iff (hc1 r) (hc1 r')).2 h1
  have : ∃ r : Desingularization.NonarchimedeanAnalysis.NormResidueField P, r ∉ Z := by
    by_contra h
    push Not at h
    have : #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ #Z := by
      rw [← Cardinal.mk_univ]; exact Cardinal.mk_le_mk_of_subset fun r _ => h r
    exact absurd (this.trans hZ) (not_le.2 hcard)
  obtain ⟨r, hr⟩ := this
  obtain ⟨y, hy1, hy2⟩ := exists_residue_eq r
  have hr0 : r ≠ 0 := fun h => hr ⟨0, by simp, by rw [h, map_zero, residue_zero]⟩
  refine ⟨y, norm_eq_one_of_residue_ne_zero hy1 (hy2 ▸ hr0), fun c => not_lt.1 fun hlt => hr ?_⟩
  have hc1 : ‖sndHom G c‖ ≤ 1 := by
    have : sndHom G c = y + -(y - sndHom G c) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 (by rw [norm_neg]; exact hlt.le))
  exact ⟨c, hc1, by rw [← hy2]; exact (residue_eq_residue_iff hc1 hy1).2 (by rw [norm_sub_rev]; exact hlt)⟩

theorem smallExtensionEmbeds (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) : SmallExtensionEmbeds.{u} := by
  intro P _ _ hP M E _ _ _ i j hi hj h0 hE
  obtain ⟨S, _, _, _, _, s, hs⟩ := hA E
  haveI := hP.ac
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hP.sph
  let F₀ : Subfield S := s.fieldRange
  let Ea : IntermediateField F₀ S := algebraicClosure F₀ S
  haveI : IsAlgClosed Ea := IsAlgClosure.isAlgClosed F₀
  let F : Subfield S := Ea.toSubfield
  let B : Subfield S := F.topologicalClosure
  have hBc : (B : Set S) = closure (F : Set S) := rfl
  have hF : ∀ p : F[X], 0 < p.natDegree → ∃ c, p.IsRoot c := fun p hp =>
    IsAlgClosed.exists_root (k := Ea) p (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp)]; exact_mod_cast hp.ne')
  have hBrel : IsRelativelyAlgClosed B := isRelativelyAlgClosed_closure F B hF hBc
  have hBcl : IsClosed (B : Set S) := Subfield.isClosed_topologicalClosure F
  have hsB : ∀ x, s x ∈ B := fun x =>
    Subfield.le_topologicalClosure F (show s x ∈ Ea from
      IntermediateField.algebraMap_mem Ea (⟨s x, x, rfl⟩ : F₀))
  have hcard : #F < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    haveI : Algebra.IsAlgebraic F₀ Ea := algebraicClosure.isAlgebraic F₀ S
    letI : Module.IsTorsionFree F₀ Ea := Module.IsTorsionFree.of_smul_eq_zero fun r x hx =>
      (mul_eq_zero.mp (show algebraMap F₀ Ea r * x = 0 from hx)).imp
        (fun hr => (algebraMap F₀ Ea).injective (hr.trans (map_zero _).symm)) id
    have h1 : #Ea ≤ max #F₀ ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max F₀ Ea
    have h2 : #F₀ ≤ #E := Cardinal.mk_range_le
    exact lt_of_le_of_lt h1 (max_lt (h2.trans_lt hE) h0)
  let Φ : M →+* S × P := (s.comp j).prod i
  have hG₀ : IsIsometricGraph B Φ.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, hsB _⟩
    change ‖s (j x)‖ = ‖i x‖
    rw [hs, hj, hi]
  obtain ⟨G, hle, hG⟩ := exists_ge_maximal B Φ.range hG₀
  have hroot := exists_isRoot_of_maximal hBcl hBrel hG
  have hsurj : ∀ b ∈ B, ∃ c : G, fstHom G c = b := by
    refine exists_fstHom_eq_of_maximal hG hP.sph hroot (fun b _ _ => hP.onto ‖b‖ (norm_nonneg _)) ?_
    intro u huB hu
    by_contra hne
    push Not at hne
    obtain ⟨y, hy, hy'⟩ := exists_norm_eq_one_forall_one_le_norm_sub_sndHom hG.prop F (fun c => by rw [← hBc]; exact (hG.prop _ c.2).2)
      hcard
    exact false_of_maximal_of_one_le_norm_sub hG hroot u huB hu hne y hy hy'
  choose κ hκ using fun x : E => hsurj _ (hsB x)
  have inj := fstHom_injective hG.prop
  let ι : E →+* P :=
    { toFun := fun x => sndHom G (κ x)
      map_one' := by
        have : κ 1 = 1 := inj (by rw [hκ, map_one, map_one])
        rw [this, map_one]
      map_mul' := fun x y => by
        have : κ (x * y) = κ x * κ y := inj (by rw [hκ, map_mul, map_mul, hκ, hκ])
        rw [this, map_mul]
      map_zero' := by
        have : κ 0 = 0 := inj (by rw [hκ, map_zero, map_zero])
        rw [this, map_zero]
      map_add' := fun x y => by
        have : κ (x + y) = κ x + κ y := inj (by rw [hκ, map_add, map_add, hκ, hκ])
        rw [this, map_add] }
  refine ⟨ι, fun x => ?_, fun x => ?_⟩
  · change ‖sndHom G (κ x)‖ = ‖x‖
    rw [← norm_fstHom_eq_norm_sndHom hG.prop, hκ, hs]
  · have hm : Φ x ∈ G := hle ⟨x, rfl⟩
    have : κ (j x) = ⟨Φ x, hm⟩ := inj (by rw [hκ]; rfl)
    change sndHom G (κ (j x)) = i x
    rw [this]; rfl

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph
