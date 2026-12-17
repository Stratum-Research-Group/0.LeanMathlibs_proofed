import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConjugatingWords
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroupLattice

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y' y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {B B' : Set κ} {r : ℕ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I}

open Classical in
variable (S) in
noncomputable def extendByIdentity (y₀ : Y) : S.finiteRankSupportSubgroup y₀ →* Equiv.Perm Y :=
  (Equiv.Perm.ofSubtype (p := fun y => S.xi y = S.xi y₀)).comp (S.finiteRankSupportSubgroup y₀).subtype

lemma extendByIdentity_apply_of_grade_eq (g : S.finiteRankSupportSubgroup y₀) (h : S.xi y = S.xi y₀) : extendByIdentity S y₀ g y = (g.1 ⟨y, h⟩).1 := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => S.xi y = S.xi y₀) g.1 h

lemma extendByIdentity_apply_of_grade_ne (g : S.finiteRankSupportSubgroup y₀) (h : ¬ S.xi y = S.xi y₀) : extendByIdentity S y₀ g y = y := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => S.xi y = S.xi y₀) g.1 h

lemma extendByIdentity_injective (y₀ : Y) : Function.Injective (extendByIdentity S y₀) := fun g g' h =>
  MoveSystem.finiteRankSupportSubgroup.ext_basePoint S (Subtype.ext (by
    have := congrArg (· y₀) h
    simp only [extendByIdentity_apply_of_grade_eq (y := y₀) _ rfl] at this
    exact this))

lemma stabilizer_smul_grade (σ : S.Stabilizer y₀) : σ.val • S.xi y₀ = S.xi y₀ := by rw [← S.xi_smul, σ.smul_eq_self]

lemma extendByIdentity_smul (σ : S.Stabilizer y₀) (g : S.finiteRankSupportSubgroup y₀) : extendByIdentity S y₀ (σ • g) = conjByActing σ.val (extendByIdentity S y₀ g) := by
  ext y
  rw [conjByActing_apply]
  by_cases h : S.xi y = S.xi y₀
  · have h' : S.xi (σ.val⁻¹ • y) = S.xi y₀ := by rw [S.xi_smul, h, inv_smul_eq_iff, stabilizer_smul_grade]
    rw [extendByIdentity_apply_of_grade_eq _ h, extendByIdentity_apply_of_grade_eq _ h']
    rfl
  · have h' : ¬ S.xi (σ.val⁻¹ • y) = S.xi y₀ := by rwa [S.xi_smul, inv_smul_eq_iff, stabilizer_smul_grade]
    rw [extendByIdentity_apply_of_grade_ne _ h, extendByIdentity_apply_of_grade_ne _ h', smul_inv_smul]

lemma exists_supported_preimage_of_isLegalLoop {w : List (Letter I κ N)} (h : IsLegalLoop R (S.xi y₀) w γ) {T : Set κ}
    (hT : (AlgebraicIndependent.matroid k κ).IsRkFinite T)
    (hw : ∀ τ : κ ≃ₐ[k] κ, (∀ c ∈ T, τ c = c) → w.map (mapLetter τ) = w) :
    ∃ g : S.finiteRankSupportSubgroup y₀, extendByIdentity S y₀ g = γ ∧ MulAction.Supports (S.Stabilizer y₀) T g := by
  have hp : ∀ y, S.xi (γ y) = S.xi y₀ ↔ S.xi y = S.xi y₀ := fun y =>
    ⟨fun e => by simpa using h.inv.grade_apply_of_grade_eq e, h.grade_apply_of_grade_eq⟩
  have key : ∀ σ : S.Stabilizer y₀, (∀ c ∈ T, σ • c = c) → conjByActing σ.val γ = γ := fun σ hσ => by
    have := h.smul σ.val
    rw [hw _ hσ, stabilizer_smul_grade] at this
    exact this.eq_of_runWord_eq_on_fiber h fun _ _ => rfl
  let g : S.finiteRankSupportSubgroup y₀ := ⟨γ.subtypePerm hp, fun g hg y y' e => ?_, T, hT, fun σ hσ y => ?_⟩
  · have e : extendByIdentity S y₀ g = γ := by
      ext y
      by_cases q : S.xi y = S.xi y₀
      · rw [extendByIdentity_apply_of_grade_eq _ q]; rfl
      · rw [extendByIdentity_apply_of_grade_ne _ q, h.2 y q]
    refine ⟨g, e, fun σ hσ => extendByIdentity_injective y₀ ?_⟩
    rw [extendByIdentity_smul, e, key σ fun c hc => hσ hc]
  · change γ y'.1 = g • γ y.1
    rw [(h.1 _ y'.2).2, (h.1 _ y.2).2, e, ((h.1 _ y.2).1.smul_of_mem_fiberGroup hg).2]
  · refine Subtype.ext ?_
    change γ (σ.val • y.1) = σ.val • γ y.1
    conv_lhs => rw [← key σ hσ, conjByActing_apply, inv_smul_smul]

lemma isFiniteRankFlat_closure {L : IntermediateField k κ} (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : (L : Set κ) ⊆ B) :
    IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) ((AlgebraicIndependent.matroid k κ).closure B) := by
  have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.isFiniteRankFlat_closure ((isRkFinite_matroid_intermediateField_iff hL).2 hB)
  rwa [closure_matroid_intermediateField, union_eq_self_of_subset_left h] at this

variable [IsAlgClosed κ]

lemma exists_isIndepOver_preimage_of_mem_genericConjugatePerms (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) (h : γ ∈ genericConjugatePerms R (S.xi y₀) B ℓ i) :
    ∃ g : S.finiteRankSupportSubgroup y₀, extendByIdentity S y₀ g = γ ∧ IsIndepOver (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ)
      (leastSupport (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) g)
      ((AlgebraicIndependent.matroid k κ).closure (S.L (S.xi y₀)))
      ((AlgebraicIndependent.matroid k κ).closure B) := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have fL := S.L_fin (S.xi y₀)
  have hc := IsGenericOver.of_union_range_of_card_eq_add hB h1 h2 (Sum.elim_range _ _) (by simp)
  set c := Sum.elim (fun x : Fin r × Fin N => a x.1 x.2) b with hcd
  obtain ⟨g, e, hs⟩ := exists_supported_preimage_of_isLegalLoop h3 (isRkFinite_range (k := k) c) fun τ hτ => by
    rw [map_mapLetter_conjugateWord, mapLetter, show (fun j m => τ (a j m)) = a from
      funext₂ fun j m => hτ _ ⟨.inl (j, m), rfl⟩,
      show (fun m => τ (b m)) = b from funext fun m => hτ _ ⟨.inr m, rfl⟩]
  refine ⟨g, e, ?_⟩
  have fA := (isRkFinite_matroid_intermediateField_iff fL).2 fL.closure
  have fB := (isRkFinite_matroid_intermediateField_iff fL).2 hB.closure
  refine IsIndepOver.mono_left rfl (isRkFinite_range c) fA fB ?_ (subset_closure_mono_right
    (leastSupport_subset_closure (S.isHomogeneousMatroidAction_stabilizer hinf y₀) (S.hasBoundedSupport_finiteRankSupportSubgroup y₀) (isRkFinite_range c) hs) subset_union_right)
  rw [isIndepOver_iff_relativeRank_le rfl (isRkFinite_range c) fA fB, relativeRank_matroid_intermediateField fL (isRkFinite_range c) (fL.closure.union hB.closure),
    (isGenericOver_iff_relativeRank_eq_card (fL.union (fL.closure.union hB.closure)) c).1 (hc.of_subset_closure hB
      (union_subset (subset_closure_of_subset rfl hL) (union_subset
        ((AlgebraicIndependent.matroid k κ).closure_subset_closure hL) subset_rfl)))]
  exact relativeRank_range_le_card fA c

lemma exists_mem_typeOrbit_of_mem_genericConjugatePerms (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) {g : S.finiteRankSupportSubgroup y₀}
    (h : extendByIdentity S y₀ g ∈ genericConjugatePerms R (S.xi y₀) B ℓ i) (h' : γ ∈ genericConjugatePerms R (S.xi y₀) B ℓ i) :
    ∃ g' ∈ typeOrbit (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g,
      extendByIdentity S y₀ g' = γ := by
  obtain ⟨σ, e1, e2, e3⟩ := exists_conjByActing_eq_of_mem_genericConjugatePerms hB.closure (subset_closure_of_subset rfl hL) (genericConjugatePerms_subset_of_subset_closure hB subset_rfl h)
    (genericConjugatePerms_subset_of_subset_closure hB subset_rfl h')
  exact ⟨_, ⟨MoveSystem.Stabilizer.mk S σ e1, mem_fixingSubgroup_iff.2 e2, rfl⟩, (extendByIdentity_smul _ _).trans e3⟩

lemma map_connectedSubgroup_eq_closure_genericConjugatePerms (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.IsGradedTrivialFamily i) (hG : S.HasComposableMoves i)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) {g : S.finiteRankSupportSubgroup y₀}
    (h : extendByIdentity S y₀ g ∈ genericConjugatePerms R (S.xi y₀) B ℓ i) :
    (connectedSubgroup (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g).map (extendByIdentity S y₀) =
      Subgroup.closure (genericConjugatePerms R (S.xi y₀) B ℓ i) := by
  apply le_antisymm
  · have key : ∀ z ∈ typeOrbit (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g,
        extendByIdentity S y₀ z ∈ Subgroup.closure (genericConjugatePerms R (S.xi y₀) B ℓ i) := by
      rintro _ ⟨σ, hσ, rfl⟩
      have := conjByActing_mem_genericConjugatePerms_smul hB σ.val h
      rw [stabilizer_smul_grade, ← extendByIdentity_smul, show S.res σ.val '' B = B from
        smul_eq_self_of_mem_fixingSubgroup (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl))] at this
      exact Subgroup.subset_closure this
    rw [Subgroup.map_le_iff_le_comap]
    refine connectedSubgroup_le_of_forall_mul_inv_mem fun z hz z' hz' => ?_
    rw [Subgroup.mem_comap, map_mul, map_inv]
    exact mul_mem (key z hz) (inv_mem (key z' hz'))
  · rw [Subgroup.closure_le]
    intro γ hγ
    obtain ⟨γ₁, h1, γ₂, h2, rfl⟩ := exists_eq_mul_inv_of_mem_genericConjugatePerms hinf hi hG hB (subset_closure_of_subset rfl hL) hγ
    obtain ⟨g₁, o1, rfl⟩ := exists_mem_typeOrbit_of_mem_genericConjugatePerms hB hL h h1
    obtain ⟨g₂, o2, rfl⟩ := exists_mem_typeOrbit_of_mem_genericConjugatePerms hB hL h h2
    exact ⟨_, mul_inv_mem_connectedSubgroup o1 o2, by simp⟩

lemma exists_isConnectedSubgroup_map_eq_closure (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.IsGradedTrivialFamily i) (hG : S.HasComposableMoves i) (y₀ : Y)
    (ℓ : Fin r → I × Bool) : ∃ H : Subgroup (S.finiteRankSupportSubgroup y₀),
    IsConnectedSubgroup (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) H ∧
    ∀ B, (AlgebraicIndependent.matroid k κ).IsRkFinite B → (S.L (S.xi y₀) : Set κ) ⊆ B →
      H.map (extendByIdentity S y₀) = Subgroup.closure (genericConjugatePerms R (S.xi y₀) B ℓ i) := by
  have fL := S.L_fin (S.xi y₀)
  obtain ⟨γ₀, h0⟩ := genericConjugatePerms_nonempty (R := R) (ℓ := ℓ) (y₀ := y₀) hinf hi fL (subset_closure_of_subset rfl subset_rfl)
  obtain ⟨g₀, rfl, -⟩ := exists_isIndepOver_preimage_of_mem_genericConjugatePerms hinf fL subset_rfl h0
  have bA := isFiniteRankFlat_closure fL fL subset_rfl
  refine ⟨_, ⟨_, g₀, bA, rfl⟩, fun B hB hL => ?_⟩
  obtain ⟨γ₁, h1⟩ := genericConjugatePerms_nonempty (R := R) (ℓ := ℓ) (y₀ := y₀) hinf hi hB (subset_closure_of_subset rfl hL)
  obtain ⟨g₁, rfl, hI⟩ := exists_isIndepOver_preimage_of_mem_genericConjugatePerms hinf hB hL h1
  obtain ⟨g', o, e⟩ := exists_mem_typeOrbit_of_mem_genericConjugatePerms fL subset_rfl h0 (genericConjugatePerms_subset_of_subset_closure hB (subset_closure_of_subset rfl hL) h1)
  obtain rfl := extendByIdentity_injective y₀ e
  rw [← ((genericsOfConnectedSubgroup κ _ _ (S.isHomogeneousMatroidAction_stabilizer hinf y₀) _ n (S.hasBoundedSupport_finiteRankSupportSubgroup y₀) _ g₀ bA).2 _
    (isFiniteRankFlat_closure fL hB hL)
    ((AlgebraicIndependent.matroid k κ).closure_subset_closure hL)).2.2.2.2.2 g' o hI]
  exact map_connectedSubgroup_eq_closure_genericConjugatePerms hinf hi hG hB hL h1

variable (R) in
def genericConjugateGenerators (T : Set I) (x : Ξ) (B : Set κ) : Set (Equiv.Perm Y) :=
  {γ | ∃ (r : ℕ) (ℓ : Fin r → I × Bool), ∃ i ∈ T, γ ∈ genericConjugatePerms R x B ℓ i}

variable (R) in
def genericConjugateSubgroup (T : Set I) (x : Ξ) : Subgroup (Equiv.Perm Y) := Subgroup.closure (genericConjugateGenerators R T x (S.L x))

variable {T : Set I}

lemma genericConjugateSubgroup_eq_closure_generators (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hT : ∀ i ∈ T, S.IsGradedTrivialFamily i) (hG : ∀ i, S.HasComposableMoves i)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) :
    genericConjugateSubgroup R T (S.xi y₀) = Subgroup.closure (genericConjugateGenerators R T (S.xi y₀) B) := by
  apply le_antisymm
  · rw [genericConjugateSubgroup, Subgroup.closure_le]
    rintro γ ⟨r, ℓ, i, hi, h⟩
    obtain ⟨H, -, e⟩ := exists_isConnectedSubgroup_map_eq_closure (R := R) hinf (hT i hi) (hG i) y₀ ℓ
    have := Subgroup.subset_closure h
    rw [← e _ (S.L_fin _) subset_rfl, e B hB hL] at this
    exact Subgroup.closure_mono (k := genericConjugateGenerators R T _ B) (fun z hz => ⟨r, ℓ, i, hi, hz⟩) this
  · refine Subgroup.closure_mono ?_
    rintro γ ⟨r, ℓ, i, hi, h⟩
    exact ⟨r, ℓ, i, hi, genericConjugatePerms_subset_of_subset_closure hB (subset_closure_of_subset rfl hL) h⟩

lemma isNilpotent_genericConjugateSubgroup (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hT : ∀ i ∈ T, S.IsGradedTrivialFamily i) (hG : ∀ i, S.HasComposableMoves i)
    (hN : S.ConnectedSubgroupsNilpotent) (y₀ : Y) : Group.IsNilpotent (genericConjugateSubgroup R T (S.xi y₀)) := by
  let 𝒮 : Set (Subgroup (S.finiteRankSupportSubgroup y₀)) :=
    {H | IsConnectedSubgroup (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) H ∧
      H.map (extendByIdentity S y₀) ≤ genericConjugateSubgroup R T (S.xi y₀)}
  have hK := hN y₀ _ (connectedSubgroupSupClosed κ _ _ (S.isHomogeneousMatroidAction_stabilizer hinf y₀) _ n (S.hasBoundedSupport_finiteRankSupportSubgroup y₀) 𝒮
    fun _ h => h.1).1
  have e : genericConjugateSubgroup R T (S.xi y₀) = (sSup 𝒮).map (extendByIdentity S y₀) := by
    apply le_antisymm
    · rw [genericConjugateSubgroup, Subgroup.closure_le]
      rintro γ ⟨r, ℓ, i, hi, h⟩
      obtain ⟨H, hH, e⟩ := exists_isConnectedSubgroup_map_eq_closure (R := R) hinf (hT i hi) (hG i) y₀ ℓ
      have := Subgroup.subset_closure h
      rw [← e _ (S.L_fin _) subset_rfl] at this
      refine Subgroup.map_mono (le_sSup (s := 𝒮) ⟨hH, ?_⟩) this
      rw [e _ (S.L_fin _) subset_rfl]
      exact Subgroup.closure_mono fun z hz => ⟨r, ℓ, i, hi, hz⟩
    · rw [Subgroup.map_le_iff_le_comap]
      exact sSup_le fun H hH => Subgroup.map_le_iff_le_comap.1 hH.2
  rw [e]
  exact Group.nilpotent_of_surjective _ ((extendByIdentity S y₀).subgroupMap_surjective _)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
