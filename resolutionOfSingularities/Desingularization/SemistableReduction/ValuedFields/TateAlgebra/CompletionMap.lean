import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ConjugationMap
open MvPolynomial IntermediateField Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H} (hG : AffineSemistableModels.GaussLemma P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H))

include hPc in
lemma mem_closedSubfield_of_limit (z : lattice P w) : (z : H) ∈ Pc := by
  rw [← SetLike.mem_coe, hPc]
  apply subset_closure
  rw [SetLike.mem_coe, rationalFunction_eq]
  exact z.2

def iota (z : lattice P w) : Pc := ⟨z, mem_closedSubfield_of_limit Pc hPc z⟩

lemma isometry_embedding : Isometry (iota Pc hPc) := Isometry.of_dist_eq fun _ _ => rfl

lemma denseRange_embedding : DenseRange (iota Pc hPc) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [hPc] at hx
  apply closure_mono _ hx
  intro y hy
  rw [SetLike.mem_coe, rationalFunction_eq] at hy
  exact ⟨iota Pc hPc ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

include hPc in
lemma completeSpace_closedSubfield : CompleteSpace Pc := by
  have h : IsClosed (Pc : Set H) := by
    rw [hPc]
    exact isClosed_closure
  exact h.completeSpace_coe

lemma embedding_mul (a b : lattice P w) : iota Pc hPc (a * b) = iota Pc hPc a * iota Pc hPc b := rfl
lemma embedding_add (a b : lattice P w) : iota Pc hPc (a + b) = iota Pc hPc a + iota Pc hPc b := rfl
lemma embedding_one : iota Pc hPc (1 : lattice P w) = 1 := rfl
lemma embedding_zero : iota Pc hPc (0 : lattice P w) = 0 := rfl

variable (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)

include hg in
lemma isometry_conjMap : Isometry fun z => iota Pc hPc (phi hG g z) := by
  refine Isometry.of_dist_eq fun a b => ?_
  show dist ((phi hG g a : lattice P w) : H) (phi hG g b) = dist (a : H) b
  rw [dist_eq_norm, dist_eq_norm, ← AddSubgroupClass.coe_sub, ← AddSubgroupClass.coe_sub,
    ← map_sub, norm_conjMap hG g hg]

noncomputable def hat : Pc → Pc :=
  (IsUniformInducing.isDenseInducing (isometry_embedding Pc hPc).isUniformInducing
    (denseRange_embedding Pc hPc)).extend fun z => iota Pc hPc (phi hG g z)

include hg in
lemma completionMap_coe (z : lattice P w) : hat hG Pc hPc g (iota Pc hPc z) = iota Pc hPc (phi hG g z) := by
  have := completeSpace_closedSubfield Pc hPc
  exact uniformly_extend_of_ind (isometry_embedding Pc hPc).isUniformInducing (denseRange_embedding Pc hPc)
    (isometry_conjMap hG Pc hPc g hg).uniformContinuous z

include hg in
lemma continuous_completionMap : Continuous (hat hG Pc hPc g) := by
  have := completeSpace_closedSubfield Pc hPc
  exact (uniformContinuous_uniformly_extend (isometry_embedding Pc hPc).isUniformInducing
    (denseRange_embedding Pc hPc) (isometry_conjMap hG Pc hPc g hg).uniformContinuous).continuous

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H} (hG : AffineSemistableModels.GaussLemma P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H))
  (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
include hg

lemma completionMap_mul (a b : Pc) :
    hat hG Pc hPc g (a * b) = hat hG Pc hPc g a * hat hG Pc hPc g b := by
  have hc := continuous_completionMap hG Pc hPc g hg
  refine (denseRange_embedding Pc hPc).induction_on₂
    (p := fun a b => hat hG Pc hPc g (a * b) = hat hG Pc hPc g a * hat hG Pc hPc g b) ?_ ?_ a b
  · exact isClosed_eq (hc.comp continuous_mul)
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
  · intro z z'
    rw [← embedding_mul, completionMap_coe hG Pc hPc g hg, completionMap_coe hG Pc hPc g hg, completionMap_coe hG Pc hPc g hg,
      map_mul, embedding_mul]

lemma completionMap_add (a b : Pc) :
    hat hG Pc hPc g (a + b) = hat hG Pc hPc g a + hat hG Pc hPc g b := by
  have hc := continuous_completionMap hG Pc hPc g hg
  refine (denseRange_embedding Pc hPc).induction_on₂
    (p := fun a b => hat hG Pc hPc g (a + b) = hat hG Pc hPc g a + hat hG Pc hPc g b) ?_ ?_ a b
  · exact isClosed_eq (hc.comp continuous_add)
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))
  · intro z z'
    rw [← embedding_add, completionMap_coe hG Pc hPc g hg, completionMap_coe hG Pc hPc g hg, completionMap_coe hG Pc hPc g hg,
      map_add, embedding_add]

lemma completionMap_one : hat hG Pc hPc g 1 = 1 := by
  rw [← embedding_one Pc hPc, completionMap_coe hG Pc hPc g hg, map_one, embedding_one]

lemma completionMap_zero : hat hG Pc hPc g 0 = 0 := by
  rw [← embedding_zero Pc hPc, completionMap_coe hG Pc hPc g hg, map_zero, embedding_zero]

noncomputable def hatRingHom : Pc →+* Pc where
  toFun := hat hG Pc hPc g
  map_one' := completionMap_one hG Pc hPc g hg
  map_mul' := completionMap_mul hG Pc hPc g hg
  map_zero' := completionMap_zero hG Pc hPc g hg
  map_add' := completionMap_add hG Pc hPc g hg

lemma galoisConj_symm : ∀ c : P, ‖((g.symm c : P) : H)‖ = ‖(c : H)‖ := by
  intro c
  have h := hg (g.symm c)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

lemma completionMap_symm (a : Pc) : hat hG Pc hPc g.symm (hat hG Pc hPc g a) = a := by
  have hc := continuous_completionMap hG Pc hPc g hg
  have hc' := continuous_completionMap hG Pc hPc g.symm (galoisConj_symm g hg)
  refine (denseRange_embedding Pc hPc).induction_on
    (p := fun a => hat hG Pc hPc g.symm (hat hG Pc hPc g a) = a)
    a (isClosed_eq (hc'.comp hc) continuous_id) ?_
  intro z
  rw [completionMap_coe hG Pc hPc g hg, completionMap_coe hG Pc hPc g.symm (galoisConj_symm g hg), conjMap_symm]

lemma completionMap_eq_self_of_invariant (K' : Subfield H) (hK'P : K' ≤ P)
    (hgK : ∀ c : P, (c : H) ∈ K' → ((g c : P) : H) = c) (Kc : Subfield H)
    (hKc : (Kc : Set H) = closure (AffineSemistableModels.Rationality K' w : Set H)) (a : Pc) (ha : (a : H) ∈ Kc) :
    hat hG Pc hPc g a = a := by
  have hc := continuous_completionMap hG Pc hPc g hg
  have hRat : AffineSemistableModels.Rationality K' w ≤ AffineSemistableModels.Rationality P w := sup_le_sup_right hK'P _
  set T : Set Pc := {b | (b : H) ∈ AffineSemistableModels.Rationality K' w}
  have hT : T ⊆ {b | hat hG Pc hPc g b = b} := by
    intro b hb
    have hbL : (b : H) ∈ lattice P w := by
      have h := hRat hb
      rw [rationalFunction_eq] at h
      exact h
    have e : b = iota Pc hPc ⟨b, hbL⟩ := rfl
    show hat hG Pc hPc g b = b
    rw [e, completionMap_coe hG Pc hPc g hg, conjMap_eq_self_of_invariant hG g K' hK'P hgK ⟨b, hbL⟩ hb]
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
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields
