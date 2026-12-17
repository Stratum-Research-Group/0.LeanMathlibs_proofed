import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberGroupAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LegalWords

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y' y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {B B' : Set κ} {r : ℕ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I}

lemma isGenericBlock_iff_isGenericOver {J : Type*} {α : J → Fin N → κ} :
    IsGenericBlock k B α ↔ IsGenericOver k B fun x : J × Fin N => α x.1 x.2 := Iff.rfl

lemma isRkFinite_blockRange {J : Type*} [Finite J] (α : J → Fin N → κ) :
    (AlgebraicIndependent.matroid k κ).IsRkFinite (blockRange α) := isRkFinite_range _

def conjugatingWord (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) : List (Letter I κ N) :=
  List.ofFn fun j => .inl (ℓ j, a j)

lemma conjugatingWord_succ (ℓ : Fin (r + 1) → I × Bool) (a : Fin (r + 1) → Fin N → κ) :
    conjugatingWord ℓ a = .inl (ℓ 0, a 0) :: conjugatingWord (fun j => ℓ j.succ) fun j => a j.succ := by
  simp [conjugatingWord, List.ofFn_succ]

lemma map_mapLetter_conjugatingWord (τ : κ ≃ₐ[k] κ) (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) :
    (conjugatingWord ℓ a).map (mapLetter τ) = conjugatingWord ℓ fun j m => τ (a j m) := by
  simp [conjugatingWord, List.map_ofFn, Function.comp_def, mapLetter]

lemma isLegalWord_conjugatingWord_and_residueField_subset (h : IsGenericBlock k (S.L (S.xi y)) a) : IsLegalWord R (conjugatingWord ℓ a) y ∧
    (S.L (S.xi (runWord R (conjugatingWord ℓ a) y)) : Set κ) ⊆
      (AlgebraicIndependent.matroid k κ).closure (S.L (S.xi y) ∪ blockRange a) := by
  induction r generalizing y with
  | zero => exact ⟨trivial, subset_closure_of_subset rfl subset_union_left⟩
  | succ r ih =>
    obtain ⟨h1, h2⟩ := S.isLegal_and_isGenericBlock_tail (ℓ 0) h
    obtain ⟨h3, h4⟩ := ih (ℓ := fun j => ℓ j.succ) h2
    rw [conjugatingWord_succ]
    refine ⟨⟨h1, h3⟩, subset_closure_trans h4 (union_subset (subset_closure_mono_right (S.residueField_move_subset_closure _ h1) ?_)
      (subset_closure_of_subset rfl ?_))⟩
    · exact union_subset_union_right _ (range_subset_blockRange a 0)
    · rintro _ ⟨p, rfl⟩
      exact Or.inr (mem_blockRange a _ _)

def conjugateWord (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) (t : Letter I κ N) : List (Letter I κ N) :=
  conjugatingWord ℓ a ++ ([t] ++ wordInv (conjugatingWord ℓ a))

lemma map_mapLetter_conjugateWord (τ : κ ≃ₐ[k] κ) (t : Letter I κ N) :
    (conjugateWord ℓ a t).map (mapLetter τ) = conjugateWord ℓ (fun j m => τ (a j m)) (mapLetter τ t) := by
  simp [conjugateWord, map_wordInv, map_mapLetter_conjugatingWord]

lemma runWord_conjugateWord (t : Letter I κ N) (y : Y) :
    runWord R (conjugateWord ℓ a t) y = runWord R (wordInv (conjugatingWord ℓ a)) (applyLetter R t (runWord R (conjugatingWord ℓ a) y)) := by
  simp only [conjugateWord, runWord_append, runWord]

lemma exists_isLegalLoop_conjugateWord {t : Letter I κ N} (h : IsGenericBlock k (S.L (S.xi y₀)) a) (ht : IsLegalLetter S t (runWord R (conjugatingWord ℓ a) y₀))
    (e : S.xi (applyLetter R t (runWord R (conjugatingWord ℓ a) y₀)) = S.xi (runWord R (conjugatingWord ℓ a) y₀)) :
    ∃ γ, IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a t) γ := by
  have hu := (isLegalWord_conjugatingWord_and_residueField_subset (R := R) (ℓ := ℓ) h).1
  obtain ⟨P, hP, -⟩ := exists_agreesOnFiber hu
  obtain ⟨γ, hγ⟩ := exists_isLegalLoop (R := R) (w := [t]) ⟨ht, trivial⟩ e
  exact ⟨_, hγ.conj hu hP⟩

lemma mul_eq_of_isLegalLoop_conjugateWord {t t' t'' : Letter I κ N} {γ'' : Equiv.Perm Y} (h : IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a t) γ)
    (h' : IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a t') γ') (h'' : IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a t'') γ'')
    (e : S.xi (applyLetter R t' (runWord R (conjugatingWord ℓ a) y₀)) = S.xi (runWord R (conjugatingWord ℓ a) y₀))
    (e' : applyLetter R t (applyLetter R t' (runWord R (conjugatingWord ℓ a) y₀)) = applyLetter R t'' (runWord R (conjugatingWord ℓ a) y₀)) :
    γ * γ' = γ'' := by
  refine (h'.append h).eq_of_runWord_eq_at_point h'' ?_
  have hu : IsLegalWord R (conjugatingWord ℓ a) y₀ := (isLegalWord_append.1 (h.1 y₀ rfl).1).1
  rw [runWord_append, runWord_conjugateWord, runWord_conjugateWord, runWord_conjugateWord, (hu.wordInv_of_grade_eq e).2.2, e']

variable (R) in
def genericConjugatePerms (x : Ξ) (B : Set κ) (ℓ : Fin r → I × Bool) (i : I) : Set (Equiv.Perm Y) :=
  {γ | ∃ a b, IsGenericBlock k B a ∧ IsGenericOver k (B ∪ blockRange a) b ∧ IsLegalLoop R x (conjugateWord ℓ a (.inl ((i, true), b))) γ}

lemma genericConjugatePerms_subset_of_subset_closure (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : B' ⊆ (AlgebraicIndependent.matroid k κ).closure B) :
    genericConjugatePerms R x B ℓ i ⊆ genericConjugatePerms R x B' ℓ i := by
  rintro γ ⟨a, b, h1, h2, h3⟩
  exact ⟨a, b, IsGenericOver.of_subset_closure h1 hB h, h2.of_subset_closure (hB.union (isRkFinite_blockRange a))
    (union_subset (subset_closure_mono_right h subset_union_left) (subset_closure_of_subset rfl subset_union_right)), h3⟩

lemma conjByActing_mem_genericConjugatePerms_smul (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (g : 𝒜)
    (h : γ ∈ genericConjugatePerms R x B ℓ i) :
    conjByActing g γ ∈ genericConjugatePerms R (g • x) (S.res g '' B) ℓ i := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  refine ⟨fun j m => S.res g (a j m), fun m => S.res g (b m), IsGenericOver.map hB h1 _, ?_, ?_⟩
  · have := h2.map (hB.union (isRkFinite_blockRange a)) (S.res g)
    rwa [image_union, blockRange, ← range_comp] at this
  · have := h3.smul g
    rwa [map_mapLetter_conjugateWord] at this

lemma algebraicIndependent_residueField_runWord (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B)
    (h1 : IsGenericBlock k B a) {ι : Type*} [Finite ι] {c : ι → κ} (h2 : IsGenericOver k (B ∪ blockRange a) c) :
    AlgebraicIndependent (S.L (S.xi (runWord R (conjugatingWord ℓ a) y₀))) c := by
  rw [← isGenericOver_intermediateField_iff]
  exact h2.of_subset_closure (hB.union (isRkFinite_blockRange a)) (subset_closure_trans (isLegalWord_conjugatingWord_and_residueField_subset (IsGenericOver.of_subset_closure h1 hB hL)).2
    (union_subset (subset_closure_mono_right hL subset_union_left) (subset_closure_of_subset rfl subset_union_right)))

lemma exists_isLegalLoop_conjugateWord_of_isGenericOver (hi : S.IsGradedTrivialFamily i) (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B)
    (h1 : IsGenericBlock k B a) (h2 : IsGenericOver k (B ∪ blockRange a) b) :
    ∃ γ, IsLegalLoop R (S.xi y₀) (conjugateWord ℓ a (.inl ((i, true), b))) γ :=
  exists_isLegalLoop_conjugateWord (IsGenericOver.of_subset_closure h1 hB hL) (algebraicIndependent_residueField_runWord hB hL h1 h2) (hi _ _ (algebraicIndependent_residueField_runWord hB hL h1 h2))

lemma genericConjugatePerms_nonempty (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.IsGradedTrivialFamily i) (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B) :
    (genericConjugatePerms R (S.xi y₀) B ℓ i).Nonempty := by
  obtain ⟨c, hc⟩ := exists_isGenericOver (ι := Fin r × Fin N) hinf hB
  have h1 : IsGenericBlock k B fun j m => c (j, m) := hc
  obtain ⟨b, hb⟩ := exists_isGenericOver (ι := Fin N) hinf (hB.union (isRkFinite_blockRange fun j m => c (j, m)))
  obtain ⟨γ, h⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hB hL h1 hb
  exact ⟨γ, _, _, h1, hb, h⟩

lemma exists_conjByActing_eq_of_mem_genericConjugatePerms [IsAlgClosed κ] (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B)
    (h : γ ∈ genericConjugatePerms R (S.xi y₀) B ℓ i) (h' : γ' ∈ genericConjugatePerms R (S.xi y₀) B ℓ i) :
    ∃ g : 𝒜, g • y₀ = y₀ ∧ (∀ c ∈ B, S.res g c = c) ∧ conjByActing g γ = γ' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨a', b', h1', h2', h3'⟩ := h'
  obtain ⟨τ, e1, e2⟩ := (IsGenericOver.of_union_range_of_card_eq_add hB h1 h2 (Sum.elim_range _ _) (by simp)).exists_algEquiv_fixing_eq
    (IsGenericOver.of_union_range_of_card_eq_add hB h1' h2' (Sum.elim_range _ _) (by simp))
  obtain ⟨g, hg, rfl⟩ := S.lift y₀ τ fun c hc => e1 c (hL hc)
  refine ⟨g, hg, e1, ?_⟩
  have := h3.smul g
  rw [map_mapLetter_conjugateWord, ← S.xi_smul, hg] at this
  refine this.eq_of_runWord_eq_on_fiber h3' fun y _ => ?_
  rw [show (fun j m => S.res g (a j m)) = a' from funext₂ fun j m => e2 (.inl (j, m)), mapLetter,
    show (fun m => S.res g (b m)) = b' from funext fun m => e2 (.inr m)]

lemma exists_eq_mul_inv_of_mem_genericConjugatePerms (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.IsGradedTrivialFamily i) (hG : S.HasComposableMoves i)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B)
    (h : γ ∈ genericConjugatePerms R (S.xi y₀) B ℓ i) :
    ∃ γ₁ ∈ genericConjugatePerms R (S.xi y₀) B ℓ i, ∃ γ₂ ∈ genericConjugatePerms R (S.xi y₀) B ℓ i, γ = γ₁ * γ₂⁻¹ := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have f1 := hB.union (isRkFinite_blockRange a)
  obtain ⟨c, hc⟩ := exists_isGenericOver (ι := Fin N) hinf (f1.union (isRkFinite_range b))
  obtain ⟨hc1, hb⟩ := h2.swap f1 hc
  have hcb : IsGenericOver k (B ∪ blockRange a) (Sum.elim c b) := hc1.of_union_range_of_card_eq_add f1 hb (Sum.elim_range _ _) (by simp)
  obtain ⟨m, m1, m2, m3⟩ := hG (runWord R (conjugatingWord ℓ a) y₀) c b (algebraicIndependent_residueField_runWord hB hL h1 hcb)
  have hL' := subset_closure_trans (isLegalWord_conjugatingWord_and_residueField_subset (R := R) (ℓ := ℓ) (IsGenericOver.of_subset_closure h1 hB hL)).2
    (union_subset (subset_closure_mono_right hL subset_union_left) (subset_closure_of_subset rfl subset_union_right) :
      _ ⊆ (AlgebraicIndependent.matroid k κ).closure (B ∪ blockRange a))
  have ex := ((isGenericOver_intermediateField_iff _ _).2 m2).range_subset_closure_of_range_subset (b := Sum.elim c b) (S.L_fin _) (by
    rw [Sum.elim_range, Sum.elim_range]
    refine union_subset (subset_closure_of_subset rfl (subset_union_left.trans subset_union_left)) ?_
    rintro _ ⟨j, rfl⟩
    rw [union_comm]
    exact sup_adjoin_subset_closure _ _ (m1 j))
  have hm : IsGenericOver k (B ∪ blockRange a) m := (hcb.union_range_of_card_eq_add (a := m) (b := c) f1 (subset_closure_trans ex
    (union_subset (subset_closure_mono_right hL' subset_union_right)
      (subset_closure_of_subset rfl (by rw [Sum.elim_range]; exact subset_union_left)))) (by simp)).1
  obtain ⟨γ₁, g1⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hB hL h1 hm
  obtain ⟨γ₂, g2⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hB hL h1 hc1
  refine ⟨γ₁, ⟨a, m, h1, hm, g1⟩, γ₂, ⟨a, c, h1, hc1, g2⟩, ?_⟩
  rw [← mul_eq_of_isLegalLoop_conjugateWord h3 g2 g1 (hi _ _ (algebraicIndependent_residueField_runWord hB hL h1 hc1)) m3, mul_inv_cancel_right]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
