import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.LogResolutionOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IdealBlowupSequenceBoundary
import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace PrincipalizationInvariant

theorem stalkIdeal_eq_stalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  exact iSup_subtype'

theorem stalkIdeal_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    stalkIdeal (I.comap h) y = Ideal.map (h.stalkMap y).hom (stalkIdeal I (h.base y)) := by
  rw [stalkIdeal_eq_stalkIdeal, stalkIdeal_eq_stalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap]

theorem stalkIdeal_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    stalkIdeal (I * J) x = stalkIdeal I x * stalkIdeal J x := by
  rw [stalkIdeal_eq_stalkIdeal, stalkIdeal_eq_stalkIdeal, stalkIdeal_eq_stalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mul]

theorem stalkIdeal_top {X : Scheme.{u}} (x : X) : stalkIdeal (⊤ : X.IdealSheafData) x = ⊤ := by
  rw [stalkIdeal_eq_stalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_top]

theorem stalkIdeal_mono {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : X) : stalkIdeal I x ≤ stalkIdeal J x := by
  rw [stalkIdeal_eq_stalkIdeal, stalkIdeal_eq_stalkIdeal]
  exact Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mono h x

theorem mem_support_iff_stalkIdeal_ne_top {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : x ∈ I.support ↔ stalkIdeal I x ≠ ⊤ := by
  rw [stalkIdeal_eq_stalkIdeal]
  exact Desingularization.LogResolution.CharZeroEmbeddedResolution.mem_support_iff_stalkIdeal_ne_top I x

theorem isPrincipalTransform_comap_of_center_top {X' X : Scheme.{u}} (f : X' ⟶ X) (H : X.IdealSheafData) : IsPrincipalTransform f ⊤ H (H.comap f) := by
  intro x'
  rw [if_pos (by rw [stalkIdeal_top]; exact le_top), Scheme.IdealSheafData.comap_top, stalkIdeal_top, Ideal.top_mul]

theorem isPrincipalTransform_top {X' X : Scheme.{u}} (f : X' ⟶ X) (C : X.IdealSheafData) : IsPrincipalTransform f C ⊤ ⊤ := by
  intro x'
  simp only [Scheme.IdealSheafData.comap_top, stalkIdeal_top, Ideal.mul_top]
  split_ifs with h
  · rw [stalkIdeal_top] at h
    rw [stalkIdeal_comap, top_le_iff.1 h, Ideal.map_top]
  · rfl

theorem isPrincipalTransform_of_comap_mul_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (C J : X.IdealSheafData) (J' : X'.IdealSheafData)
    (h : C.comap f * J' = J.comap f) (hle : J ≤ C) : IsPrincipalTransform f C J J' := by
  intro x'
  rw [if_pos (stalkIdeal_mono hle _), ← stalkIdeal_mul, h]

theorem mem_support_of_isPrincipalTransform {X' X : Scheme.{u}} {f : X' ⟶ X} {C H : X.IdealSheafData} {H' : X'.IdealSheafData} (h : IsPrincipalTransform f C H H')
    (x' : X') (hx : x' ∈ H'.support) : f.base x' ∈ H.support := by
  have h1 : x' ∈ (H.comap f).support := by
    rw [mem_support_iff_stalkIdeal_ne_top] at hx ⊢
    intro ht
    rw [h x'] at ht
    exact hx (top_le_iff.1 (ht ▸ Ideal.mul_le_right))
  rw [Scheme.IdealSheafData.support_comap] at h1
  exact h1

theorem isSncIdealFamily_of_reindex {O : Type u} [CommRing O] [IsLocalRing O] {P : Ideal O} {ι ι' : Type} {H : ι → Ideal O}
    {H' : ι' → Ideal O} (g : ι' → Option ι) (hg : ∀ j j' i, g j = some i → g j' = some i → j = j')
    (h0 : ∀ j, g j = none → H' j = ⊤) (h1 : ∀ j i, g j = some i → H' j = H i) (h : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O P H) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O P H' := by
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, c1, c2, c3⟩ := h
  refine ⟨hreg, n, z, b, fun j => (g j).elim (fun _ => 0) a, hz, hP, ?_, ?_, ?_, ?_⟩
  · intro j
    cases hj : g j with
    | none => simp [h0 j hj, hj]
    | some i => simp [h1 j i hj, hH i, hj]
  · intro j k hk
    cases hj : g j with
    | none => simp [hj]
    | some i => simpa [hj] using c1 i k hk
  · intro j k k' hk hk' ha ha'
    cases hj : g j with
    | none => simp [hj] at ha
    | some i =>
      simp only [hj, Option.elim_some] at ha ha'
      exact c2 i k k' hk hk' ha ha'
  · intro j j' k hk ha ha'
    cases hj : g j with
    | none => simp [hj] at ha
    | some i =>
      cases hj' : g j' with
      | none => simp [hj'] at ha'
      | some i' =>
        simp only [hj, hj', Option.elim_some] at ha ha'
        have := c3 i i' k hk ha ha'
        subst this
        exact hg j j' i hj hj'

theorem isSimpleNormalCrossingsBoundaryAt_of_list {W : Scheme.{u}} {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (Em : ι → W.IdealSheafData)
    (Exc L : List W.IdealSheafData) (hL : L = List.ofFn (fun a => Em (e.symm a)) ++ Exc) (w : W)
    (h : IsSimpleNormalCrossingsBoundaryAt (fun j : Fin L.length => L.get j) [] w) : IsSimpleNormalCrossingsBoundaryAt Em (⊤ :: Exc) w := by
  subst hL
  have hlen : (List.ofFn (fun a => Em (e.symm a)) ++ Exc).length = n + Exc.length := by simp
  refine isSncIdealFamily_of_reindex (ι := Fin (List.ofFn (fun a => Em (e.symm a)) ++ Exc).length ⊕ Fin ([] : List W.IdealSheafData).length)
    (fun j => match j with
      | Sum.inl i => some (Sum.inl ⟨(e i).1, by rw [hlen]; have := (e i).2; omega⟩)
      | Sum.inr ⟨0, _⟩ => none
      | Sum.inr ⟨m + 1, hm⟩ => some (Sum.inl ⟨n + m, by rw [hlen]; simp at hm; omega⟩)) ?_ ?_ ?_ h
  · rintro (i | ⟨_ | m, hm⟩) (i' | ⟨_ | m', hm'⟩) c h1 h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h1 h2
    · subst h1
      simp only [Sum.inl.injEq, Fin.mk.injEq] at h2
      rw [e.injective (Fin.ext h2)]
    · subst h1
      simp only [Sum.inl.injEq, Fin.mk.injEq] at h2
      have := (e i).2
      omega
    · subst h1
      simp only [Sum.inl.injEq, Fin.mk.injEq] at h2
      have := (e i').2
      omega
    · subst h1
      simp only [Sum.inl.injEq, Fin.mk.injEq] at h2
      have : m' = m := by omega
      subst this
      rfl
  · rintro (i | ⟨_ | m, hm⟩) h1 <;> simp only [reduceCtorEq] at h1
    simp [stalkIdeal_top]
  · rintro (i | ⟨_ | m, hm⟩) c h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h1
    · subst h1
      simp only [Sum.elim_inl, List.get_eq_getElem]
      rw [List.getElem_append_left (by simp), List.getElem_ofFn]
      simp
    · subst h1
      simp only [Sum.elim_inl, Sum.elim_inr, List.get_eq_getElem, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp

noncomputable def stalkMonomialSubmonoid {W : Scheme.{u}} (Exc : List W.IdealSheafData) (w : W) : Submonoid (Ideal (W.presheaf.stalk w)) :=
  Submonoid.closure {J | ∃ D ∈ Exc, J = stalkIdeal D w}

theorem map_mem_stalkMonomialSubmonoid {W' W : Scheme.{u}} (f : W' ⟶ W) (C : W.IdealSheafData) (Exc : List W.IdealSheafData)
    (Exc' : List W'.IdealSheafData) (hC : C.comap f ∈ Exc') (hP : ∀ D ∈ Exc, ∃ D' ∈ Exc', IsPrincipalTransform f C D D') (x' : W')
    (m : Ideal (W.presheaf.stalk (f.base x'))) (hm : m ∈ stalkMonomialSubmonoid Exc (f.base x')) :
    Ideal.map (f.stalkMap x').hom m ∈ stalkMonomialSubmonoid Exc' x' := by
  induction hm using Submonoid.closure_induction with
  | mem J hJ =>
    obtain ⟨D, hD, rfl⟩ := hJ
    obtain ⟨D', hD', hp⟩ := hP D hD
    rw [← stalkIdeal_comap, hp x']
    refine mul_mem ?_ (Submonoid.subset_closure ⟨D', hD', rfl⟩)
    split_ifs
    · exact Submonoid.subset_closure ⟨_, hC, rfl⟩
    · rw [← Ideal.one_eq_top]
      exact one_mem _
  | one =>
    rw [Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top]
    exact one_mem _
  | mul a b _ _ ha hb =>
    rw [Ideal.map_mul]
    exact mul_mem ha hb

theorem isInvertibleIdeal_of_mem_stalkMonomialSubmonoid {W : Scheme.{u}} (Exc : List W.IdealSheafData) (w : W) (h : ∀ D ∈ Exc, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsInvertibleAt D w)
    (m : Ideal (W.presheaf.stalk w)) (hm : m ∈ stalkMonomialSubmonoid Exc w) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsInvertibleIdeal (W.presheaf.stalk w) m := by
  induction hm using Submonoid.closure_induction with
  | mem J hJ =>
    obtain ⟨D, hD, rfl⟩ := hJ
    exact h D hD
  | one => exact ⟨1, one_mem _, by rw [Ideal.span_singleton_one, Ideal.one_eq_top]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨x * y, mul_mem hx hy, Ideal.span_singleton_mul_span_singleton x y⟩

theorem eq_top_of_mem_stalkMonomialSubmonoid {W : Scheme.{u}} (Exc : List W.IdealSheafData) (w : W) (h : ∀ D ∈ Exc, stalkIdeal D w = ⊤)
    (m : Ideal (W.presheaf.stalk w)) (hm : m ∈ stalkMonomialSubmonoid Exc w) : m = ⊤ := by
  induction hm using Submonoid.closure_induction with
  | mem J hJ =>
    obtain ⟨D, hD, rfl⟩ := hJ
    exact h D hD
  | one => exact Ideal.one_eq_top
  | mul a b _ _ ha hb => rw [ha, hb, Ideal.top_mul]

theorem nonzeroOnComponents_of_interior_support_eq_empty {X : Scheme.{u}} [IsNoetherian X] (I : X.IdealSheafData)
    (hI : interior (I.support : Set X) = ∅) : Desingularization.LogResolution.CharZeroEmbeddedResolution.NonzeroOnComponents I := by
  intro T hT hsub
  have hfin : (irreducibleComponents X).Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  set W := (⋃₀ (irreducibleComponents X \ {T}))ᶜ with hWdef
  have hcl : closure W = T := closure_sUnion_irreducibleComponents_sdiff_singleton hfin T hT
  have hWo : IsOpen W := by
    rw [hWdef, Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact hfin.sdiff.isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hWne : W.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, closure_empty] at hcl
    exact hT.1.1.ne_empty hcl.symm
  have hSubsetClosure : W ⊆ T := hcl ▸ subset_closure
  obtain ⟨w, hw⟩ := hWne
  have := interior_maximal (hSubsetClosure.trans hsub) hWo hw
  rw [hI] at this
  exact this

theorem isSimpleNormalCrossingsBoundaryAt_ofFn {W : Scheme.{u}} {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (Em : ι → W.IdealSheafData) (w : W)
    (h : IsSimpleNormalCrossingsBoundaryAt Em [] w) :
    IsSimpleNormalCrossingsBoundaryAt (fun j : Fin (List.ofFn (fun a => Em (e.symm a))).length => (List.ofFn (fun a => Em (e.symm a))).get j) [] w := by
  refine isSncIdealFamily_of_reindex (ι := ι ⊕ Fin ([] : List W.IdealSheafData).length)
    (fun j => match j with
      | Sum.inl i => some (Sum.inl (e.symm ⟨i.1, by have := i.2; simpa using this⟩))
      | Sum.inr i => none) ?_ ?_ ?_ h
  · rintro (i | i) (i' | i') c h1 h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h1 h2
    subst h1
    simp only [Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h2
    rw [Fin.ext h2.symm]
  · rintro (i | i) h1 <;> simp only [reduceCtorEq] at h1
    exact absurd i.2 (by simp)
  · rintro (i | i) c h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h1
    subst h1
    simp

end PrincipalizationInvariant

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
