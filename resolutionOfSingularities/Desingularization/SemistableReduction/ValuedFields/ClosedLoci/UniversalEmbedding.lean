import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RelativeAlgebraicClosure
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
open Cardinal Polynomial

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u

lemma exists_far {S P : Type u} [NormedField S] [IsUltrametricDist S] [NormedField P]
    [IsUltrametricDist P] {A : Subfield S} {G : Subring (S × P)} (hG : graded A G) (F : Subfield S)
    (hB : ∀ c : G, formalSeries G c ∈ closure (F : Set S)) (hcard : #F < #(residue P)) :
    ∃ y : P, ‖y‖ = 1 ∧ ∀ c : G, 1 ≤ ‖y - seminorm G c‖ := by
  classical
  let Z : Set (residue P) := {r | ∃ c : G, ‖seminorm G c‖ ≤ 1 ∧ residuePolynomial (seminorm G c) = r}
  have hZ : #Z ≤ #F := by
    choose c hc1 hc2 using fun r : Z => r.2
    have : ∀ r : Z, ∃ a : F, ‖formalSeries G (c r) - a‖ < 1 := fun r => by
      obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 (hB (c r)) 1 one_pos
      exact ⟨⟨a, ha⟩, by rwa [dist_eq_norm] at hd⟩
    choose a ha using this
    refine Cardinal.mk_le_of_injective (f := a) fun r r' hrr => ?_
    have h1 : ‖formalSeries G (c r) - formalSeries G (c r')‖ < 1 := by
      have : formalSeries G (c r) - formalSeries G (c r') = (formalSeries G (c r) - a r) + -(formalSeries G (c r') - a r') := by
        rw [hrr]; ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (ha r) (by rw [norm_neg]; exact ha r'))
    rw [sub_distinguished hG] at h1
    apply Subtype.ext
    rw [← hc2 r, ← hc2 r']
    exact (residue_eq_iff (hc1 r) (hc1 r')).2 h1
  have : ∃ r : residue P, r ∉ Z := by
    by_contra h
    push Not at h
    have : #(residue P) ≤ #Z := by
      rw [← Cardinal.mk_univ]; exact Cardinal.mk_le_mk_of_subset fun r _ => h r
    exact absurd (this.trans hZ) (not_le.2 hcard)
  obtain ⟨r, hr⟩ := this
  obtain ⟨y, hy1, hy2⟩ := residue_surjective r
  have hr0 : r ≠ 0 := fun h => hr ⟨0, by simp, by rw [h, map_zero, residue_zero]⟩
  refine ⟨y, norm_eq_one_of_residue_ne_zero hy1 (hy2 ▸ hr0), fun c => not_lt.1 fun hlt => hr ?_⟩
  have hc1 : ‖seminorm G c‖ ≤ 1 := by
    have : seminorm G c = y + -(y - seminorm G c) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 (by rw [norm_neg]; exact hlt.le))
  exact ⟨c, hc1, by rw [← hy2]; exact (residue_eq_iff hc1 hy1).2 (by rw [norm_sub_rev]; exact hlt)⟩

theorem universal_embedding (hA : ambientAlgebraicClosure.{u}) : universalEmbedding.{u} := by
  intro P _ _ hP M E _ _ _ i j hi hj h0 hE
  obtain ⟨S, _, _, _, _, s, hs⟩ := hA E
  haveI := hP.ac
  haveI : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete hP.sph
  let F₀ : Subfield S := s.fieldRange
  let Ea : IntermediateField F₀ S := _root_.algebraicClosure F₀ S
  haveI : IsAlgClosed Ea := IsAlgClosure.isAlgClosed F₀
  let F : Subfield S := Ea.toSubfield
  let B : Subfield S := F.topologicalClosure
  have hBc : (B : Set S) = closure (F : Set S) := rfl
  have hF : ∀ p : F[X], 0 < p.natDegree → ∃ c, p.IsRoot c := fun p hp =>
    IsAlgClosed.exists_root (k := Ea) p (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp)]; exact_mod_cast hp.ne')
  have hBrel : IsRelativelyAlgebraicallyClosed B := relativeAlgebraicClosure F B hF hBc
  have hBcl : IsClosed (B : Set S) := Subfield.isClosed_topologicalClosure F
  have hsB : ∀ x, s x ∈ B := fun x =>
    Subfield.le_topologicalClosure F (show s x ∈ Ea from
      IntermediateField.algebraMap_mem Ea (⟨s x, x, rfl⟩ : F₀))
  have hcard : #F < #(residue P) := by
    haveI : Algebra.IsAlgebraic F₀ Ea := algebraicClosure.isAlgebraic F₀ S
    letI : Algebra F₀ Ea := Ea.algebra
    letI : Module.IsTorsionFree F₀ Ea := DivisionSemiring.to_moduleIsTorsionFree
    have h1 : #Ea ≤ max #F₀ ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max F₀ Ea
    have h2 : #F₀ ≤ #E := Cardinal.mk_range_le
    exact lt_of_le_of_lt h1 (max_lt (h2.trans_lt hE) h0)
  let Φ : M →+* S × P := (s.comp j).prod i
  have hG₀ : graded B Φ.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, hsB _⟩
    change ‖s (j x)‖ = ‖i x‖
    rw [hs, hj, hi]
  obtain ⟨G, hle, hG⟩ := exists_maximal B Φ.range hG₀
  have hroot := exists_root_of_maximal hBcl hBrel hG
  have hsurj : ∀ b ∈ B, ∃ c : G, formalSeries G c = b := by
    refine eq_top_of_maximal hG hP.sph hroot (fun b _ _ => hP.onto ‖b‖ (norm_nonneg _)) ?_
    intro u huB hu
    by_contra hne
    push Not at hne
    obtain ⟨y, hy, hy'⟩ := exists_far hG.prop F (fun c => by rw [← hBc]; exact (hG.prop _ c.2).2)
      hcard
    exact residueField_of_maximal hG hroot u huB hu hne y hy hy'
  choose κ hκ using fun x : E => hsurj _ (hsB x)
  have inj := fst_injective hG.prop
  let ι : E →+* P :=
    { toFun := fun x => seminorm G (κ x)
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
  · change ‖seminorm G (κ x)‖ = ‖x‖
    rw [← norm_distinguished hG.prop, hκ, hs]
  · have hm : Φ x ∈ G := hle ⟨x, rfl⟩
    have : κ (j x) = ⟨Φ x, hm⟩ := inj (by rw [hκ]; rfl)
    change seminorm G (κ (j x)) = i x
    rw [this]; rfl

end Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension
