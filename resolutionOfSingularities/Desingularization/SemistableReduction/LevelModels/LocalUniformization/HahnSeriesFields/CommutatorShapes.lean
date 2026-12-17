import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericConjugateSubgroupMembership
open Set
open scoped commutatorElement

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y' y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {B B' : Set κ} {r : ℕ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I} {J J' : Type}

abbrev ShapeLetter (I : Type*) (J : Type) := ((I × Bool) × J) ⊕ Bool

def specializeLetter (α : J → Fin N → κ) (s : κ) : ShapeLetter I J → Letter I κ N
  | .inl (l, j) => .inl (l, α j)
  | .inr b => .inr (if b then s else -s)

def invShapeLetter : ShapeLetter I J → ShapeLetter I J
  | .inl ((i, b), j) => .inl ((i, !b), j)
  | .inr b => .inr !b

def invShape (sh : List (ShapeLetter I J)) : List (ShapeLetter I J) := (sh.map invShapeLetter).reverse

def renameBlocks (f : J → J') : ShapeLetter I J → ShapeLetter I J'
  | .inl (l, j) => .inl (l, f j)
  | .inr b => .inr b

def blockShape (ℓ : Fin r → I × Bool) (f : Fin r → J) : List (ShapeLetter I J) :=
  List.ofFn fun j => .inl (ℓ j, f j)

lemma map_specializeLetter_invShape (α : J → Fin N → κ) (s : κ) (sh : List (ShapeLetter I J)) :
    (invShape sh).map (specializeLetter α s) = wordInv (sh.map (specializeLetter α s)) := by
  have : ∀ t : ShapeLetter I J, specializeLetter α s (invShapeLetter t) = invLetter (specializeLetter α s t) := by
    rintro (⟨⟨i, b⟩, j⟩ | _ | _) <;> simp [specializeLetter, invShapeLetter, invLetter]
  simp [invShape, wordInv, List.map_reverse, Function.comp_def, this]

lemma map_specializeLetter_renameBlocks (α : J' → Fin N → κ) (s : κ) (f : J → J') (sh : List (ShapeLetter I J)) :
    (sh.map (renameBlocks f)).map (specializeLetter α s) = sh.map (specializeLetter (fun j => α (f j)) s) := by
  rw [List.map_map]
  congr 1
  funext t
  rcases t with ⟨l, j⟩ | b <;> rfl

lemma map_specializeLetter_blockShape (α : J → Fin N → κ) (s : κ) (f : Fin r → J) :
    (blockShape ℓ f).map (specializeLetter α s) = conjugatingWord ℓ fun j => α (f j) := by
  simp [blockShape, conjugatingWord, List.map_ofFn, Function.comp_def, specializeLetter]

lemma map_mapLetter_map_specializeLetter (τ : κ ≃ₐ[k] κ) (α : J → Fin N → κ) (s : κ) (sh : List (ShapeLetter I J)) :
    (sh.map (specializeLetter α s)).map (mapLetter τ) = sh.map (specializeLetter (fun j m => τ (α j m)) (τ s)) := by
  rw [List.map_map]
  congr 1
  funext t
  rcases t with ⟨l, j⟩ | _ | _ <;> simp [specializeLetter, mapLetter]

def conjugateShape (ℓ : Fin r → I × Bool) (sh : List (ShapeLetter I J)) : List (ShapeLetter I (Fin r ⊕ J)) :=
  blockShape ℓ Sum.inl ++ (sh.map (renameBlocks Sum.inr) ++ invShape (blockShape ℓ Sum.inl))

lemma map_specializeLetter_conjugateShape (α : Fin r ⊕ J → Fin N → κ) (s : κ) (sh : List (ShapeLetter I J)) :
    (conjugateShape ℓ sh).map (specializeLetter α s) = conjugatingWord ℓ (fun j => α (.inl j)) ++
      (sh.map (specializeLetter (fun j => α (.inr j)) s) ++ wordInv (conjugatingWord ℓ fun j => α (.inl j))) := by
  simp only [conjugateShape, List.map_append, map_specializeLetter_invShape, map_specializeLetter_renameBlocks, map_specializeLetter_blockShape]

lemma blockRange_sum (α : J ⊕ J' → Fin N → κ) :
    blockRange α = blockRange (fun j => α (.inl j)) ∪ blockRange fun j => α (.inr j) := by
  apply subset_antisymm
  · rintro _ ⟨⟨j | j, m⟩, rfl⟩
    exacts [.inl ⟨(j, m), rfl⟩, .inr ⟨(j, m), rfl⟩]
  · rintro _ (⟨⟨j, m⟩, rfl⟩ | ⟨⟨j, m⟩, rfl⟩) <;> exact mem_blockRange α _ _

lemma isGenericBlock_sum_iff [Fintype J] [Fintype J'] (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    {α : J ⊕ J' → Fin N → κ} :
    IsGenericBlock k B α ↔ IsGenericBlock k B (fun j => α (.inl j)) ∧
      IsGenericBlock k (B ∪ blockRange fun j => α (.inl j)) fun j => α (.inr j) := by
  refine ⟨fun h => IsGenericOver.union_range_of_card_eq_add hB h (subset_closure_of_subset rfl ?_) (by simp [add_mul]),
    fun h => IsGenericOver.of_union_range_of_card_eq_add hB h.1 h.2 (blockRange_sum α) (by simp [add_mul])⟩
  change blockRange α ⊆ _
  rw [blockRange_sum, union_comm]
  exact subset_union_left

lemma isGenericBlock_unit_iff : IsGenericBlock k B (fun _ : Unit => b) ↔ IsGenericOver k B b :=
  ⟨fun h => h.isGeneric (), fun h => AlgebraicIndependent.comp h Prod.snd
    fun _ _ e => Prod.ext rfl e⟩

lemma isGenericBlock_comp {α : J' → Fin N → κ} (h : IsGenericBlock k B α) {f : J → J'} (hf : Function.Injective f) :
    IsGenericBlock k B fun j => α (f j) :=
  AlgebraicIndependent.comp h (Prod.map f id) (hf.prodMap Function.injective_id)

lemma iteratedCommutator_mem {G : Type*} [Group G] {W : Subgroup G} {z : G} {l : List G} (hz : z ∈ W)
    (hl : ∀ y ∈ l, y ∈ W) : iteratedCommutator z l ∈ W := by
  induction l generalizing z with
  | nil => exact hz
  | cons y l ih => exact ih (commutator_mem hz (hl y (by simp))) fun y hy => hl y (by simp [hy])

variable (R) in
def ShapeIsCommutator (sh : List (ShapeLetter I J)) (j : ℕ) : Prop :=
  ∀ y (α : J → Fin N → κ), IsGenericBlock k (S.L (S.xi y)) α →
    ∃ (ν : κ → Equiv.Perm Y) (l : List (Equiv.Perm Y)), l.length = j ∧
      (∀ z ∈ l, z ∈ genericConjugateSubgroup R {i | S.IsGradedTrivialFamily i} (S.xi y)) ∧ (∀ s, ν s ∈ genericConjugateSubgroup R {i₀} (S.xi y)) ∧
      (∀ s t, ν (s + t) = ν s * ν t) ∧ ∀ s, IsLegalLoop R (S.xi y) (sh.map (specializeLetter α s)) (iteratedCommutator (ν s) l)

variable (R) in
def ShapeNontrivial (sh : List (ShapeLetter I J)) : Prop :=
  ∀ y (α : J → Fin N → κ), IsGenericBlock k (S.L (S.xi y)) α →
    ∃ s γ, IsLegalLoop R (S.xi y) (sh.map (specializeLetter α s)) γ ∧ γ ≠ 1

lemma genericConjugateSubgroup_singleton_le : genericConjugateSubgroup R {i₀} x ≤ genericConjugateSubgroup R {i | S.IsGradedTrivialFamily i} x :=
  genericConjugateSubgroup_mono (by rintro _ rfl; exact isGradedTrivialFamily_of_additiveFamily R)

variable [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
  (hG : ∀ i, S.HasComposableMoves i)

lemma shapeNontrivial_of_isLegalLoop_ne_one [Finite J] {sh : List (ShapeLetter I J)} {α : J → Fin N → κ} {s : κ}
    (h : IsGenericBlock k (S.L (S.xi y₀)) α) (hγ : IsLegalLoop R (S.xi y₀) (sh.map (specializeLetter α s)) γ) (hne : γ ≠ 1) :
    ShapeNontrivial R sh := by
  intro y β hβ
  obtain ⟨g, rfl⟩ := S.trans y₀ y
  have h1 := isGenericOver_smul g h
  rw [← S.xi_smul] at h1
  obtain ⟨τ, e1, e2⟩ := h1.exists_algEquiv_fixing_eq hβ
  obtain ⟨g', hg, rfl⟩ := S.lift _ τ e1
  have := (hγ.smul g).smul g'
  rw [map_mapLetter_map_specializeLetter, map_mapLetter_map_specializeLetter, ← S.xi_smul, ← S.xi_smul, hg,
    show (fun j m => S.res g' (S.res g (α j m))) = β from funext₂ fun j m => e2 (j, m)] at this
  exact ⟨_, _, this, by simpa using hne⟩

include hinf

omit [IsAlgClosed κ] in
lemma shapeIsCommutator_zero (ℓ : Fin r → I × Bool) :
    ShapeIsCommutator R (blockShape ℓ id ++ ([.inr true] ++ invShape (blockShape ℓ id))) 0 := by
  intro y α h
  choose ν hν using fun s => exists_isLegalLoop_conjugateWord (R := R) (ℓ := ℓ) (t := .inr s) h trivial (R.rho_xi _ _)
  refine ⟨ν, [], rfl, by simp, fun s => mem_genericConjugateSubgroup_singleton_of_isLegalLoop hinf h (hν s), fun s t => ?_, fun s => ?_⟩
  · exact (mul_eq_of_isLegalLoop_conjugateWord (hν s) (hν t) (hν (s + t)) (R.rho_xi _ _) (R.rho_add _ _ _).symm).symm
  · simp only [List.map_append, map_specializeLetter_invShape, map_specializeLetter_blockShape]
    exact hν s

omit hinf [IsAlgClosed κ] in
lemma IsLegalLoop.commutator {w w' : List (Letter I κ N)} (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ') :
    IsLegalLoop R x (wordInv w' ++ wordInv w ++ w' ++ w) ⁅γ, γ'⁆ := by
  have := ((h'.inv.append h.inv).append h').append h
  rwa [commutatorElement_def, mul_assoc, mul_assoc]

def commutatorShape (sh : List (ShapeLetter I J)) (ℓ : Fin r → I × Bool) (i : I) : List (ShapeLetter I (J ⊕ Fin r ⊕ Unit)) :=
  invShape ((conjugateShape ℓ [.inl ((i, true), ())]).map (renameBlocks .inr)) ++ invShape (sh.map (renameBlocks .inl)) ++
    (conjugateShape ℓ [.inl ((i, true), ())]).map (renameBlocks .inr) ++ sh.map (renameBlocks .inl)

omit hinf [IsAlgClosed κ] in
lemma isLegalLoop_commutatorShape {sh : List (ShapeLetter I J)} {α : J ⊕ Fin r ⊕ Unit → Fin N → κ} {s : κ}
    (h : IsLegalLoop R x (sh.map (specializeLetter (fun j => α (.inl j)) s)) γ)
    (h' : IsLegalLoop R x (conjugateWord ℓ (fun j => α (.inr (.inl j))) (.inl ((i, true), α (.inr (.inr ()))))) γ') :
    IsLegalLoop R x ((commutatorShape sh ℓ i).map (specializeLetter α s)) ⁅γ, γ'⁆ := by
  simp only [commutatorShape, List.map_append, map_specializeLetter_invShape, map_specializeLetter_renameBlocks, map_specializeLetter_conjugateShape]
  exact h.commutator h'

omit hinf [IsAlgClosed κ] in
lemma shapeIsCommutator_commutatorShape [Fintype J] {sh : List (ShapeLetter I J)} {j : ℕ} (h : ShapeIsCommutator R sh j) (hi : S.IsGradedTrivialFamily i) :
    ShapeIsCommutator R (commutatorShape sh ℓ i) (j + 1) := by
  intro y α hα
  have fL := S.L_fin (S.xi y)
  obtain ⟨ν, l, h1, h2, h3, h4, h5⟩ := h y _ (isGenericBlock_comp hα Sum.inl_injective)
  obtain ⟨ha, hb⟩ := (isGenericBlock_sum_iff fL).1 (isGenericBlock_comp hα Sum.inr_injective)
  obtain ⟨δ, hδ⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi fL (subset_closure_of_subset rfl subset_rfl) ha (hb.isGeneric ())
  refine ⟨ν, l ++ [δ], by simp [h1], fun z hz => ?_, h3, h4, fun s => ?_⟩
  · rcases List.mem_append.1 hz with hz | hz
    · exact h2 z hz
    · rw [List.mem_singleton.1 hz]
      exact Subgroup.subset_closure ⟨r, ℓ, i, hi, _, _, ha, hb.isGeneric (), hδ⟩
  · rw [iteratedCommutator_concat]
    exact isLegalLoop_commutatorShape (h5 s) hδ

include hG

lemma shapeIsCommutator_conjugateShape [Fintype J] {sh : List (ShapeLetter I J)} {j : ℕ} (h : ShapeIsCommutator R sh j) (h' : ShapeNontrivial R sh)
    (ℓ : Fin r → I × Bool) : ShapeIsCommutator R (conjugateShape ℓ sh) j ∧ ShapeNontrivial R (conjugateShape ℓ sh) := by
  have key : ∀ y (α : Fin r ⊕ J → Fin N → κ), IsGenericBlock k (S.L (S.xi y)) α →
      IsLegalWord R (conjugatingWord ℓ fun j => α (.inl j)) y ∧
      IsGenericBlock k (S.L (S.xi (runWord R (conjugatingWord ℓ fun j => α (.inl j)) y))) fun j => α (.inr j) := by
    intro y α hα
    have fL := S.L_fin (S.xi y)
    obtain ⟨ha, hb⟩ := (isGenericBlock_sum_iff fL).1 hα
    exact ⟨(isLegalWord_conjugatingWord_and_residueField_subset ha).1, IsGenericOver.of_subset_closure hb (fL.union (isRkFinite_blockRange _)) (isLegalWord_conjugatingWord_and_residueField_subset ha).2⟩
  refine ⟨fun y α hα => ?_, fun y α hα => ?_⟩
  · obtain ⟨hu, hb⟩ := key y α hα
    obtain ⟨P, hP, -⟩ := exists_agreesOnFiber hu
    obtain ⟨ν, l, h1, h2, h3, h4, h5⟩ := h _ _ hb
    have e : ∀ z, MulAut.conj P⁻¹ z = P⁻¹ * z * P := fun z => by simp
    refine ⟨fun s => MulAut.conj P⁻¹ (ν s), l.map (MulAut.conj P⁻¹), by simp [h1],
      fun z hz => ?_, fun s => ?_, fun s t => by beta_reduce; rw [h4, map_mul], fun s => ?_⟩
    · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
      rw [e]
      exact inv_mul_mul_mem_genericConjugateSubgroup hinf hG (fun _ h => h) allMoves_conjugatingWord hu hP (h2 z' hz')
    · beta_reduce
      rw [e]
      exact inv_mul_mul_mem_genericConjugateSubgroup hinf hG (by rintro _ rfl; exact isGradedTrivialFamily_of_additiveFamily R) allMoves_conjugatingWord hu hP (h3 s)
    · rw [← map_iteratedCommutator, e, map_specializeLetter_conjugateShape]
      exact (h5 s).conj hu hP
  · obtain ⟨hu, hb⟩ := key y α hα
    obtain ⟨P, hP, -⟩ := exists_agreesOnFiber hu
    obtain ⟨s, γ, h1, h2⟩ := h' _ _ hb
    refine ⟨s, _, map_specializeLetter_conjugateShape α s sh ▸ h1.conj hu hP, fun e => h2 ?_⟩
    rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at e

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
