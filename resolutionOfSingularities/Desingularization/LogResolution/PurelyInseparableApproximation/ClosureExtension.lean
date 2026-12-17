import Desingularization.LogResolution.PurelyInseparableApproximation.CoefficientAutomorphism
open MvPolynomial IntermediateField Filter Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))

include hPc in
lemma coe_adjoinRange_mem (z : adjoinRange P w) : (z : H) ∈ Pc := by
  rw [← SetLike.mem_coe, hPc]
  apply subset_closure
  rw [SetLike.mem_coe, adjoinVariables_eq_adjoinRange]
  exact z.2

def toClosure (z : adjoinRange P w) : Pc := ⟨z, coe_adjoinRange_mem Pc hPc z⟩

lemma isometry_toClosure : Isometry (toClosure Pc hPc) := Isometry.of_dist_eq fun _ _ => rfl

lemma denseRange_toClosure : DenseRange (toClosure Pc hPc) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [hPc] at hx
  apply closure_mono _ hx
  intro y hy
  rw [SetLike.mem_coe, adjoinVariables_eq_adjoinRange] at hy
  exact ⟨toClosure Pc hPc ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

include hPc in
lemma completeSpace_topologicalClosure : CompleteSpace Pc := by
  have hcl : IsClosed (Pc : Set H) := by
    rw [hPc]
    exact isClosed_closure
  exact hcl.completeSpace_coe

lemma toClosure_mul (a b : adjoinRange P w) : toClosure Pc hPc (a * b) = toClosure Pc hPc a * toClosure Pc hPc b := rfl
lemma toClosure_add (a b : adjoinRange P w) : toClosure Pc hPc (a + b) = toClosure Pc hPc a + toClosure Pc hPc b := rfl
lemma toClosure_one : toClosure Pc hPc (1 : adjoinRange P w) = 1 := rfl
lemma toClosure_zero : toClosure Pc hPc (0 : adjoinRange P w) = 0 := rfl

variable (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)

include hg in
lemma isometry_toClosure_coeffAutOnAdjoin : Isometry fun z => toClosure Pc hPc (coeffAutOnAdjoin hG g z) := by
  refine Isometry.of_dist_eq fun a b => ?_
  show dist ((coeffAutOnAdjoin hG g a : adjoinRange P w) : H) (coeffAutOnAdjoin hG g b) = dist (a : H) b
  rw [dist_eq_norm, dist_eq_norm, ← AddSubgroupClass.coe_sub, ← AddSubgroupClass.coe_sub,
    ← map_sub, norm_coeffAutOnAdjoin hG g hg]

noncomputable def closureExtension : Pc → Pc :=
  (IsUniformInducing.isDenseInducing (isometry_toClosure Pc hPc).isUniformInducing
    (denseRange_toClosure Pc hPc)).extend fun z => toClosure Pc hPc (coeffAutOnAdjoin hG g z)

include hg in
lemma closureExtension_toClosure (z : adjoinRange P w) : closureExtension hG Pc hPc g (toClosure Pc hPc z) = toClosure Pc hPc (coeffAutOnAdjoin hG g z) := by
  have := completeSpace_topologicalClosure Pc hPc
  exact uniformly_extend_of_ind (isometry_toClosure Pc hPc).isUniformInducing (denseRange_toClosure Pc hPc)
    (isometry_toClosure_coeffAutOnAdjoin hG Pc hPc g hg).uniformContinuous z

include hg in
lemma continuous_closureExtension : Continuous (closureExtension hG Pc hPc g) := by
  have := completeSpace_topologicalClosure Pc hPc
  exact (uniformContinuous_uniformly_extend (isometry_toClosure Pc hPc).isUniformInducing
    (denseRange_toClosure Pc hPc) (isometry_toClosure_coeffAutOnAdjoin hG Pc hPc g hg).uniformContinuous).continuous

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))
  (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
include hg

lemma closureExtension_mul (a b : Pc) :
    closureExtension hG Pc hPc g (a * b) = closureExtension hG Pc hPc g a * closureExtension hG Pc hPc g b := by
  have hc := continuous_closureExtension hG Pc hPc g hg
  refine (denseRange_toClosure Pc hPc).induction_on₂
    (p := fun a b => closureExtension hG Pc hPc g (a * b) = closureExtension hG Pc hPc g a * closureExtension hG Pc hPc g b) ?_ ?_ a b
  · exact isClosed_eq (hc.comp continuous_mul)
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
  · intro z z'
    rw [← toClosure_mul, closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g hg,
      map_mul, toClosure_mul]

lemma closureExtension_add (a b : Pc) :
    closureExtension hG Pc hPc g (a + b) = closureExtension hG Pc hPc g a + closureExtension hG Pc hPc g b := by
  have hc := continuous_closureExtension hG Pc hPc g hg
  refine (denseRange_toClosure Pc hPc).induction_on₂
    (p := fun a b => closureExtension hG Pc hPc g (a + b) = closureExtension hG Pc hPc g a + closureExtension hG Pc hPc g b) ?_ ?_ a b
  · exact isClosed_eq (hc.comp continuous_add)
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))
  · intro z z'
    rw [← toClosure_add, closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g hg,
      map_add, toClosure_add]

lemma closureExtension_one : closureExtension hG Pc hPc g 1 = 1 := by
  rw [← toClosure_one Pc hPc, closureExtension_toClosure hG Pc hPc g hg, map_one, toClosure_one]

lemma closureExtension_zero : closureExtension hG Pc hPc g 0 = 0 := by
  rw [← toClosure_zero Pc hPc, closureExtension_toClosure hG Pc hPc g hg, map_zero, toClosure_zero]

noncomputable def closureExtensionRingHom : Pc →+* Pc where
  toFun := closureExtension hG Pc hPc g
  map_one' := closureExtension_one hG Pc hPc g hg
  map_mul' := closureExtension_mul hG Pc hPc g hg
  map_zero' := closureExtension_zero hG Pc hPc g hg
  map_add' := closureExtension_add hG Pc hPc g hg

lemma norm_symm_apply_eq : ∀ c : P, ‖((g.symm c : P) : H)‖ = ‖(c : H)‖ := by
  intro c
  have h := hg (g.symm c)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

lemma closureExtension_symm_closureExtension (a : Pc) : closureExtension hG Pc hPc g.symm (closureExtension hG Pc hPc g a) = a := by
  have hc := continuous_closureExtension hG Pc hPc g hg
  have hc' := continuous_closureExtension hG Pc hPc g.symm (norm_symm_apply_eq g hg)
  refine (denseRange_toClosure Pc hPc).induction_on
    (p := fun a => closureExtension hG Pc hPc g.symm (closureExtension hG Pc hPc g a) = a)
    a (isClosed_eq (hc'.comp hc) continuous_id) ?_
  intro z
  rw [closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g.symm (norm_symm_apply_eq g hg), coeffAutOnAdjoin_symm_coeffAutOnAdjoin]

lemma closureExtension_eq_self_of_mem (K' : Subfield H) (hK'P : K' ≤ P)
    (hgK : ∀ c : P, (c : H) ∈ K' → ((g c : P) : H) = c) (Kc : Subfield H)
    (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) (a : Pc) (ha : (a : H) ∈ Kc) :
    closureExtension hG Pc hPc g a = a := by
  have hc := continuous_closureExtension hG Pc hPc g hg
  have hRat : DeckTransformations.adjoinVariables K' w ≤ DeckTransformations.adjoinVariables P w := sup_le_sup_right hK'P _
  set T : Set Pc := {b | (b : H) ∈ DeckTransformations.adjoinVariables K' w}
  have hT : T ⊆ {b | closureExtension hG Pc hPc g b = b} := by
    intro b hb
    have hbL : (b : H) ∈ adjoinRange P w := by
      have h := hRat hb
      rw [adjoinVariables_eq_adjoinRange] at h
      exact h
    have e : b = toClosure Pc hPc ⟨b, hbL⟩ := rfl
    show closureExtension hG Pc hPc g b = b
    rw [e, closureExtension_toClosure hG Pc hPc g hg, coeffAutOnAdjoin_eq_self_of_mem_adjoinVariables hG g K' hK'P hgK ⟨b, hbL⟩ hb]
  have hcl := closure_minimal hT (isClosed_eq hc continuous_id)
  apply hcl
  rw [closure_subtype]
  rw [← SetLike.mem_coe, hKc] at ha
  apply closure_mono _ ha
  intro x hx
  have hxP : x ∈ Pc := by
    rw [← SetLike.mem_coe, hPc]
    exact subset_closure (hRat hx)
  exact ⟨⟨x, hxP⟩, hx, rfl⟩

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
