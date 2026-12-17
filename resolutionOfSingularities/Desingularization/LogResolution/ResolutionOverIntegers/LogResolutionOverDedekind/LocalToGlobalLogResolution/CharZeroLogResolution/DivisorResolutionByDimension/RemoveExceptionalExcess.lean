import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.ExceptionalExcessBound
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace RadicalPowerPrincipalization

theorem get_map_append_singleton_of_lt_length {α : Type*} (l : List α) (φ : α → α) (d : α) (e : Fin (l.map φ ++ [d]).length) (h : e.1 < l.length) :
    (l.map φ ++ [d]).get e = φ (l.get ⟨e.1, h⟩) := by
  rw [List.get_eq_getElem, List.getElem_append_left (by simpa using h), List.getElem_map]
  rfl

theorem get_map_append_singleton_of_length_le {α : Type*} (l : List α) (φ : α → α) (d : α) (e : Fin (l.map φ ++ [d]).length) (h : ¬ e.1 < l.length) :
    (l.map φ ++ [d]).get e = d := by
  rw [List.get_eq_getElem, List.getElem_append_right (by simpa using h)]
  simp

theorem isSimpleNormalCrossingsBoundaryAt_map_top_append {X : Scheme.{u}} {κ : Type} {P : κ → X.IdealSheafData} {Ex : List X.IdealSheafData} {D : X.IdealSheafData}
    (hD : D ∈ Ex) (w : X) (h : IsSimpleNormalCrossingsBoundaryAt P Ex w) : IsSimpleNormalCrossingsBoundaryAt P (Ex.map (fun H => if H = D then ⊤ else H) ++ [D]) w := by
  obtain ⟨e₀, he₀⟩ := List.mem_iff_get.1 hD
  have hlen : (Ex.map (fun H => if H = D then ⊤ else H) ++ [D]).length = Ex.length + 1 := by simp
  refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := κ ⊕ Fin Ex.length)
    (fun j => match j with
      | Sum.inl j => some (Sum.inl j)
      | Sum.inr e => if h : e.1 < Ex.length then (if Ex.get ⟨e.1, h⟩ = D then none else some (Sum.inr ⟨e.1, h⟩))
          else some (Sum.inr e₀)) ?_ ?_ ?_ h
  · rintro (j | e) (j' | e') i h1 h2
    · simp only [Option.some.injEq] at h1 h2
      have h3 := h1.trans h2.symm
      rw [Sum.inl.injEq] at h3
      rw [h3]
    · simp only [Option.some.injEq] at h1
      subst h1
      dsimp only at h2
      split_ifs at h2 <;> simp at h2
    · simp only [Option.some.injEq] at h2
      subst h2
      dsimp only at h1
      split_ifs at h1 <;> simp at h1
    · have he : e.1 < Ex.length + 1 := lt_of_lt_of_eq e.2 hlen
      have he' : e'.1 < Ex.length + 1 := lt_of_lt_of_eq e'.2 hlen
      dsimp only at h1 h2
      congr 1
      apply Fin.ext
      split_ifs at h1 with a1 a2 <;> split_ifs at h2 with b1 b2
      · simp only [Option.some.injEq] at h1 h2
        subst h1
        simpa using h2.symm
      · simp only [Option.some.injEq] at h1 h2
        subst h1
        rw [Sum.inr.injEq] at h2
        exact absurd (h2 ▸ he₀) a2
      · simp only [Option.some.injEq] at h1 h2
        subst h1
        rw [Sum.inr.injEq] at h2
        exact absurd (h2 ▸ he₀) b2
      · omega
  · rintro (j | e) h1
    · simp at h1
    · dsimp only at h1
      split_ifs at h1 with a1 a2
      show stalkIdeal ((Ex.map (fun H => if H = D then ⊤ else H) ++ [D]).get e) w = ⊤
      rw [get_map_append_singleton_of_lt_length _ _ _ e a1, if_pos a2, PrincipalizationInvariant.stalkIdeal_top]
  · rintro (j | e) i h1
    · simp only [Option.some.injEq] at h1
      subst h1
      rfl
    · show stalkIdeal ((Ex.map (fun H => if H = D then ⊤ else H) ++ [D]).get e) w = _
      dsimp only at h1
      split_ifs at h1 with a1 a2
      · simp only [Option.some.injEq] at h1
        subst h1
        rw [get_map_append_singleton_of_lt_length _ _ _ e a1, if_neg a2]
        rfl
      · simp only [Option.some.injEq] at h1
        subst h1
        rw [get_map_append_singleton_of_length_le _ _ _ e a1, ← he₀]
        rfl

theorem smooth_subschemeι_comp_of_mem {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] {κ : Type} {P : κ → X.IdealSheafData} {Ex : List X.IdealSheafData}
    (hs : ∀ w, IsSimpleNormalCrossingsBoundaryAt P Ex w) {D : X.IdealSheafData} (hD : D ∈ Ex) (hC : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) :
    Smooth (D.subschemeι ≫ p) := by
  obtain ⟨e₀, he₀⟩ := List.mem_iff_get.1 hD
  have h1 : ∀ x, IsSimpleNormalCrossingsBoundaryAt (fun j : Fin [D].length => [D].get j) [] x := by
    intro x
    refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := κ ⊕ Fin Ex.length)
      (fun j => match j with
        | Sum.inl _ => some (Sum.inr e₀)
        | Sum.inr _ => none) ?_ ?_ ?_ (hs x)
    · rintro (j | e) (j' | e') i h1 h2
      · congr 1
        apply Fin.ext
        have := j.2
        have := j'.2
        simp only [List.length_cons, List.length_nil] at *
        omega
      · simp at h2
      · simp at h1
      · simp at h1
    · rintro (j | e) h1
      · simp at h1
      · exact absurd e.2 (by simp)
    · rintro (j | e) i h1
      · simp only [Option.some.injEq] at h1
        subst h1
        show stalkIdeal ([D].get j) x = stalkIdeal (Ex.get e₀) x
        rw [he₀]
        congr 1
        simp
      · simp at h1
  have h2 := isSimpleNormalCrossingsPositionOfSnc k X p [D] (fun D' hD' => by rw [List.mem_singleton.1 hD']; exact hC) h1
  exact (h2.1 D (List.mem_singleton.2 rfl)).2

theorem isSimpleNormalCrossingsBoundaryAt_prod_mul_of_eq_top {X : Scheme.{u}} {N : ℕ} {ι : Type} (P : Fin N → X.IdealSheafData) (σ : Fin N → ι) (Ex : List X.IdealSheafData)
    (X' : ι → X.IdealSheafData) (hX' : ∀ i, X' i = ⊤) (hdisj : ∀ a b, a ≠ b → σ a = σ b → P a ⊔ P b = ⊤) (w : X)
    (h : IsSimpleNormalCrossingsBoundaryAt P Ex w) : IsSimpleNormalCrossingsBoundaryAt (fun i => (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i) Ex w := by
  have hst : ∀ i, stalkIdeal ((∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i) w =
      ∏ j ∈ Finset.univ.filter (fun j => σ j = i), stalkIdeal (P j) w := by
    intro i
    rw [PrincipalizationInvariant.stalkIdeal_mul, hX' i, PrincipalizationInvariant.stalkIdeal_top, Ideal.mul_top, stalkIdeal_prod]
  refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := Fin N ⊕ Fin Ex.length)
    (fun j => match j with
      | Sum.inl i => if h : ∃ a, σ a = i ∧ stalkIdeal (P a) w ≠ ⊤ then some (Sum.inl h.choose) else none
      | Sum.inr e => some (Sum.inr e)) ?_ ?_ ?_ h
  · rintro (i | e) (i' | e') c h1 h2
    · dsimp only at h1 h2
      split_ifs at h1 with a1
      split_ifs at h2 with a2
      simp only [Option.some.injEq] at h1 h2
      have h3 := h1.trans h2.symm
      rw [Sum.inl.injEq] at h3
      rw [← a1.choose_spec.1, ← a2.choose_spec.1, h3]
    · dsimp only at h1 h2
      split_ifs at h1 with a1
      simp only [Option.some.injEq] at h1 h2
      exact absurd (h1.trans h2.symm) (by simp)
    · dsimp only at h1 h2
      split_ifs at h2 with a1
      simp only [Option.some.injEq] at h1 h2
      exact absurd (h1.trans h2.symm) (by simp)
    · simp only [Option.some.injEq] at h1 h2
      have h3 := h1.trans h2.symm
      rw [Sum.inr.injEq] at h3
      rw [h3]
  · rintro (i | e) h1
    · dsimp only at h1
      split_ifs at h1 with a1
      show stalkIdeal ((∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i) w = ⊤
      rw [hst i, ← Ideal.one_eq_top]
      refine Finset.prod_eq_one fun j hj => ?_
      rw [Ideal.one_eq_top]
      by_contra hne
      exact a1 ⟨j, (Finset.mem_filter.1 hj).2, hne⟩
    · simp at h1
  · rintro (i | e) c h1
    · dsimp only at h1
      split_ifs at h1 with a1
      simp only [Option.some.injEq] at h1
      subst h1
      show stalkIdeal ((∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i) w = stalkIdeal (P a1.choose) w
      rw [hst i]
      refine Finset.prod_eq_single a1.choose (fun b hb hne => ?_) (fun hn => ?_)
      · rw [Ideal.one_eq_top]
        exact (stalkIdeal_eq_top_or_of_sup_eq_top (hdisj b a1.choose hne ((Finset.mem_filter.1 hb).2.trans a1.choose_spec.1.symm)) w).resolve_right
          a1.choose_spec.2
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a1.choose, a1.choose_spec.1⟩) hn
    · simp only [Option.some.injEq] at h1
      subst h1
      rfl

theorem exists_reachable_isSimpleNormalCrossingsBoundaryAt (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (N : ℕ) (P : Fin N → X.IdealSheafData) (ι : Type) (σ : Fin N → ι)
    (hdisj : ∀ a b, a ≠ b → σ a = σ b → P a ⊔ P b = ⊤) (T : List X.IdealSheafData) :
    ∀ (X' : ι → X.IdealSheafData) (Ex : List X.IdealSheafData), (∀ w, IsSimpleNormalCrossingsBoundaryAt P Ex w) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) → (∀ D ∈ Ex, (D.support : Set X) ⊆ Z) →
      (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (X' i)) → (∀ D ∈ T, D ∈ Ex) → (∀ i, T.prod ≤ X' i) →
      ∃ t : BlowupSequenceState X ι,
        IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial (fun i => (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i) Ex) t ∧
          ∀ w, IsSimpleNormalCrossingsBoundaryAt t.M t.Ex w := by
  induction T with
  | nil =>
    intro X' Ex hs _ _ _ _ hT
    refine ⟨_, Relation.ReflTransGen.refl, fun w => isSimpleNormalCrossingsBoundaryAt_prod_mul_of_eq_top P σ Ex X' (fun i => ?_) hdisj w (hs w)⟩
    have := hT i
    rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top] at this
    exact top_le_iff.1 this
  | cons D T ih =>
    intro X' Ex hs hC hZ hX' hT hle
    have hD : D ∈ Ex := hT D List.mem_cons_self
    have hbl := Desingularization.Blowup.isBlowupAlongIdealSheaf_id_of_isLocallyGeneratedByNonZeroDivisor D (hC D hD)
    have hsm : Smooth (D.subschemeι ≫ p) := smooth_subschemeι_comp_of_mem p hs hD (hC D hD)
    have hdom : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x => Desingularization.LogResolution.CharZeroEmbeddedResolution.smooth_isDomain_stalk p inferInstance x
    choose X'' hX''p hX''c using fun i => existsPrincipalTransform k X p X (𝟙 X) D hbl hsm (X' i) (hX' i)
    have hC' : ∀ D' ∈ (Ex.map (fun H => if H = D then ⊤ else H) ++ [D]), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D' := by
      intro D' hD'
      rcases List.mem_append.1 hD' with h1 | h1
      · obtain ⟨H, hH, rfl⟩ := List.mem_map.1 h1
        split_ifs
        · exact Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top X
        · exact hC H hH
      · rw [List.mem_singleton.1 h1]
        exact hC D hD
    have hZ' : ∀ D' ∈ (Ex.map (fun H => if H = D then ⊤ else H) ++ [D]), (D'.support : Set X) ⊆ Z := by
      intro D' hD'
      rcases List.mem_append.1 hD' with h1 | h1
      · obtain ⟨H, hH, rfl⟩ := List.mem_map.1 h1
        split_ifs
        · intro x hx
          exact absurd hx (by simp)
        · exact hZ H hH
      · rw [List.mem_singleton.1 h1]
        exact hZ D hD
    have hT' : ∀ D' ∈ T, D' ∈ (Ex.map (fun H => if H = D then ⊤ else H) ++ [D]) := by
      intro D' hD'
      by_cases hDD : D' = D
      · exact List.mem_append.2 (Or.inr (List.mem_singleton.2 hDD))
      · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨D', hT D' (List.mem_cons_of_mem _ hD'), if_neg hDD⟩))
    have hle' : ∀ i, T.prod ≤ X'' i := by
      intro i
      refine le_of_stalkIdeal_le fun x => ?_
      have := hdom x
      refine le_of_mul_le_of_eq_ite_le_mul (stalkIdeal D x) (stalkIdeal (X' i) x) _ _ (stalkIdeal_eq_top_or_prime_and_eq_top_of_le_of_mem (hs x) hD).1 (exists_stalkIdeal_eq_span_singleton (hX''c i) x)
        ((isPrincipalTransform_id_iff D (X' i) (X'' i)).1 (hX''p i) x) ?_
      rw [← PrincipalizationInvariant.stalkIdeal_mul, ← List.prod_cons]
      exact PrincipalizationInvariant.stalkIdeal_mono (hle i) x
    obtain ⟨t, ht, hw⟩ := ih X'' (Ex.map (fun H => if H = D then ⊤ else H) ++ [D]) (fun w => isSimpleNormalCrossingsBoundaryAt_map_top_append hD w (hs w)) hC' hZ' hX''c hT' hle'
    · refine ⟨t, Relation.ReflTransGen.head ?_ ht, hw⟩
      refine ⟨D, 𝟙 X, hbl, ?_, ?_, (Category.id_comp _).symm, ?_, Ex.map (fun H => if H = D then ⊤ else H), ?_, ?_⟩
      · show Smooth (D.subschemeι ≫ 𝟙 X ≫ p)
        rw [Category.id_comp]
        exact hsm
      · exact hZ D hD
      · intro i
        show IsPrincipalTransform (𝟙 X) D ((∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i)
          ((∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X'' i)
        rw [isPrincipalTransform_id_iff]
        intro x
        obtain ⟨f1, f2, -⟩ := stalkIdeal_eq_top_or_prime_and_eq_top_of_le_of_mem (hs x) hD
        rw [PrincipalizationInvariant.stalkIdeal_mul, PrincipalizationInvariant.stalkIdeal_mul]
        refine mul_eq_ite_le_mul_of_not_le _ _ _ _ ?_ ?_ ((isPrincipalTransform_id_iff D (X' i) (X'' i)).1 (hX''p i) x)
        · rcases f1 with f1 | ⟨z, hz, f1⟩
          · exact Or.inl f1
          · right
            rw [f1, Ideal.span_singleton_prime hz.ne_zero]
            exact hz
        · intro hA
          by_contra hne
          have hp : (stalkIdeal D x).IsPrime := by
            rcases f1 with f1 | ⟨z, hz, f1⟩
            · exact absurd f1 hne
            · rw [f1, Ideal.span_singleton_prime hz.ne_zero]
              exact hz
          rw [stalkIdeal_prod, hp.prod_le] at hA
          obtain ⟨j, -, hj⟩ := hA
          exact hne (f2 j hj)
      · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun H hH => isPrincipalTransform_id_of_mem hs hD hH)
      · show Ex.map (fun H => if H = D then ⊤ else H) ++ [D] = Ex.map (fun H => if H = D then ⊤ else H) ++ [D.comap (𝟙 X)]
        rw [Scheme.IdealSheafData.comap_id]

end RadicalPowerPrincipalization

theorem removeExceptionalExcess : RemoveExceptionalExcess.{u} := by
  intro k _ _ X p _ _ _ Z N P ι _ σ M X' Ex _ hs hC hZ hX' hsupp hM hdisj
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  obtain ⟨T, hT, hle⟩ := RadicalPowerPrincipalization.exists_list_prod_le_of_support_subset_supportUnion Ex X' hsupp
  have hMe : M = fun i => (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i := funext hM
  rw [hMe]
  exact RadicalPowerPrincipalization.exists_reachable_isSimpleNormalCrossingsBoundaryAt k X p Z N P ι σ hdisj T X' Ex hs hC hZ hX' hT hle

theorem removeExceptionalExcess_of_admissibleSequenceReindex (_hProj : AdmissibleSequenceReindex.{u}) (_hSub : SncBoundaryOfDivisorsOfMembers.{u}) : RemoveExceptionalExcess.{u} := removeExceptionalExcess

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
