import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RationalExtension
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteCone

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem IsFace.subset {r : ℕ} {F V : Finset (Fin r → ℤ)} (h : IsFaceOf F V) : F ⊆ V := by
  obtain ⟨u, _, hu⟩ := h
  intro v hv
  exact ((hu v).1 hv).1

theorem isFaceOf_self {r : ℕ} (V : Finset (Fin r → ℤ)) : IsFaceOf V V :=
  ⟨0, fun _ _ => le_rfl, fun v => by simp⟩

theorem IsFace.eq_filter_eq_zero {r : ℕ} {F V : Finset (Fin r → ℤ)} {u : (Fin r → ℤ) →+ ℤ}
    (hu : ∀ v, v ∈ F ↔ v ∈ V ∧ u v = 0) : F = V.filter fun v => u v = 0 := by
  ext v
  rw [hu, Finset.mem_filter]

theorem mem_faceCone_iff_ratExtendForm_eq_zero {r : ℕ} {F V : Finset (Fin r → ℤ)} {u : (Fin r → ℤ) →+ ℤ}
    (hu0 : ∀ v ∈ V, 0 ≤ u v) (hu : ∀ v, v ∈ F ↔ v ∈ V ∧ u v = 0) {p : RatVec r}
    (hp : p ∈ finiteCone (V.image toRatVec)) : p ∈ finiteCone (F.image toRatVec) ↔ ratExtendForm u p = 0 := by
  rw [IsFace.eq_filter_eq_zero hu]
  exact (ratExtendForm_nonneg_and_eq_zero_iff V u hu0 hp).2.symm

theorem isFaceOf_inter_and_mem_finiteCone {r : ℕ} {F G V : Finset (Fin r → ℤ)} (hF : IsFaceOf F V) (hG : IsFaceOf G V)
    {p : RatVec r} (hpF : p ∈ finiteCone (F.image toRatVec)) (hpG : p ∈ finiteCone (G.image toRatVec)) :
    IsFaceOf (F ∩ G) V ∧ p ∈ finiteCone ((F ∩ G).image toRatVec) := by
  classical
  obtain ⟨u1, h1, e1⟩ := hF
  obtain ⟨u2, h2, e2⟩ := hG
  have e : ∀ v, v ∈ F ∩ G ↔ v ∈ V ∧ (u1 + u2) v = 0 := by
    intro v
    rw [Finset.mem_inter, e1, e2, AddMonoidHom.add_apply]
    constructor
    · rintro ⟨⟨hv, a⟩, _, b⟩
      exact ⟨hv, by rw [a, b, add_zero]⟩
    · rintro ⟨hv, hs⟩
      have a := h1 v hv
      have b := h2 v hv
      exact ⟨⟨hv, by omega⟩, hv, by omega⟩
  have h12 : ∀ v ∈ V, 0 ≤ (u1 + u2) v := fun v hv => by
    rw [AddMonoidHom.add_apply]
    exact add_nonneg (h1 v hv) (h2 v hv)
  have hFV : F ⊆ V := fun v hv => ((e1 v).1 hv).1
  have hpV : p ∈ finiteCone (V.image toRatVec) := finiteCone_mono (Finset.image_subset_image hFV) hpF
  refine ⟨⟨u1 + u2, h12, e⟩, ?_⟩
  rw [mem_faceCone_iff_ratExtendForm_eq_zero h12 e hpV, ratExtendForm_add, LinearMap.add_apply,
    (mem_faceCone_iff_ratExtendForm_eq_zero h1 e1 hpV).1 hpF, (mem_faceCone_iff_ratExtendForm_eq_zero h2 e2 hpV).1 hpG, add_zero]

def IsMinimalFace {r : ℕ} (V : Finset (Fin r → ℤ)) (p : RatVec r) (F : Finset (Fin r → ℤ)) : Prop :=
  IsFaceOf F V ∧ p ∈ finiteCone (F.image toRatVec) ∧
    ∀ G, IsFaceOf G V → p ∈ finiteCone (G.image toRatVec) → F ⊆ G

theorem exists_isMinimalFace {r : ℕ} (V : Finset (Fin r → ℤ)) {p : RatVec r} (hp : p ∈ finiteCone (V.image toRatVec)) :
    ∃ F, IsMinimalFace V p F := by
  classical
  let Fs := V.powerset.filter fun F => IsFaceOf F V ∧ p ∈ finiteCone (F.image toRatVec)
  have hV : V ∈ Fs := Finset.mem_filter.2 ⟨Finset.mem_powerset_self V, isFaceOf_self V, hp⟩
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image Fs Finset.card ⟨V, hV⟩
  obtain ⟨_, hFf, hFp⟩ := Finset.mem_filter.1 hF
  refine ⟨F, hFf, hFp, fun G hG hpG => ?_⟩
  obtain ⟨hI, hpI⟩ := isFaceOf_inter_and_mem_finiteCone hFf hG hFp hpG
  have hmem : F ∩ G ∈ Fs :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (IsFace.subset hI), hI, hpI⟩
  have hc := hmin _ hmem
  have : F ∩ G = F := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc
  exact Finset.inter_eq_left.1 this

theorem IsMinimalFace.unique {r : ℕ} {V F F' : Finset (Fin r → ℤ)} {p : RatVec r} (h : IsMinimalFace V p F)
    (h' : IsMinimalFace V p F') : F = F' :=
  Finset.Subset.antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem IsMinimalFace.nonempty_of_ne_zero {r : ℕ} {V F : Finset (Fin r → ℤ)} {p : RatVec r} (h : IsMinimalFace V p F)
    (hp : p ≠ 0) : F.Nonempty := by
  rcases Finset.eq_empty_or_nonempty F with hF | hF
  · subst hF
    exact absurd (eq_zero_of_mem_finiteCone_empty (by simpa using h.2.1)) hp
  · exact hF

end Desingularization.SemistableReduction.RationalConeComplexes
