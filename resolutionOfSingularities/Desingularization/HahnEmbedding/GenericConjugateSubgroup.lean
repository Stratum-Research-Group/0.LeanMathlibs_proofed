import Desingularization.HahnEmbedding.ConjugateLoops
import Desingularization.HahnEmbedding.ConnectedSubgroupSup

open Set

namespace Desingularization.AbsorbingWords.GenericWords
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y' y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {B B' : Set κ} {r : ℕ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I}

open Classical in
variable (S) in
noncomputable def permExtendHom (y₀ : Y) : S.finiteRankSupportSubgroup y₀ →* Equiv.Perm Y :=
  (Equiv.Perm.ofSubtype (p := fun y => S.xi y = S.xi y₀)).comp (S.finiteRankSupportSubgroup y₀).subtype

lemma permExtendHom_apply_of_index_eq (g : S.finiteRankSupportSubgroup y₀) (h : S.xi y = S.xi y₀) : permExtendHom S y₀ g y = (g.1 ⟨y, h⟩).1 := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => S.xi y = S.xi y₀) g.1 h

lemma permExtendHom_apply_of_index_ne (g : S.finiteRankSupportSubgroup y₀) (h : ¬ S.xi y = S.xi y₀) : permExtendHom S y₀ g y = y := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => S.xi y = S.xi y₀) g.1 h

lemma permExtendHom_injective (y₀ : Y) : Function.Injective (permExtendHom S y₀) := fun g g' h =>
  MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S (Subtype.ext (by
    have := congrArg (· y₀) h
    simp only [permExtendHom_apply_of_index_eq (y := y₀) _ rfl] at this
    exact this))

lemma stabilizer_smul_index (σ : S.Stabilizer y₀) : σ.val • S.xi y₀ = S.xi y₀ := by rw [← S.xi_smul, σ.val_smul_eq]

lemma permExtendHom_smul (σ : S.Stabilizer y₀) (g : S.finiteRankSupportSubgroup y₀) : permExtendHom S y₀ (σ • g) = permConj σ.val (permExtendHom S y₀ g) := by
  ext y
  rw [permConj_apply]
  by_cases h : S.xi y = S.xi y₀
  · have h' : S.xi (σ.val⁻¹ • y) = S.xi y₀ := by rw [S.xi_smul, h, inv_smul_eq_iff, stabilizer_smul_index]
    rw [permExtendHom_apply_of_index_eq _ h, permExtendHom_apply_of_index_eq _ h']
    rfl
  · have h' : ¬ S.xi (σ.val⁻¹ • y) = S.xi y₀ := by rwa [S.xi_smul, inv_smul_eq_iff, stabilizer_smul_index]
    rw [permExtendHom_apply_of_index_ne _ h, permExtendHom_apply_of_index_ne _ h', smul_inv_smul]

lemma exists_permExtendHom_eq_supports_of_isLegalLoop {w : List (Letter I κ N)} (h : IsLegalLoop R (S.xi y₀) w γ) {T : Set κ}
    (hT : (AlgebraicIndependent.matroid k κ).IsRkFinite T)
    (hw : ∀ τ : κ ≃ₐ[k] κ, (∀ c ∈ T, τ c = c) → w.map (mapLetter τ) = w) :
    ∃ g : S.finiteRankSupportSubgroup y₀, permExtendHom S y₀ g = γ ∧ MulAction.Supports (S.Stabilizer y₀) T g := by
  have hp : ∀ y, S.xi (γ y) = S.xi y₀ ↔ S.xi y = S.xi y₀ := fun y =>
    ⟨fun e => by simpa using h.inv.index_apply e, h.index_apply⟩
  have key : ∀ σ : S.Stabilizer y₀, (∀ c ∈ T, σ • c = c) → permConj σ.val γ = γ := fun σ hσ => by
    have := h.smul σ.val
    rw [hw _ hσ, stabilizer_smul_index] at this
    exact this.eq_of_runWord_eq h fun _ _ => rfl
  let g : S.finiteRankSupportSubgroup y₀ := ⟨γ.subtypePerm hp, fun g hg y y' e => ?_, T, hT, fun σ hσ y => ?_⟩
  · have e : permExtendHom S y₀ g = γ := by
      ext y
      by_cases q : S.xi y = S.xi y₀
      · rw [permExtendHom_apply_of_index_eq _ q]; rfl
      · rw [permExtendHom_apply_of_index_ne _ q, h.2 y q]
    refine ⟨g, e, fun σ hσ => permExtendHom_injective y₀ ?_⟩
    rw [permExtendHom_smul, e, key σ fun c hc => hσ hc]
  · change γ y'.1 = g • γ y.1
    rw [(h.1 _ y'.2).2, (h.1 _ y.2).2, e, ((h.1 _ y.2).1.smul_of_mem_fiberGroup hg).2]
  · refine Subtype.ext ?_
    change γ (σ.val • y.1) = σ.val • γ y.1
    conv_lhs => rw [← key σ hσ, permConj_apply, inv_smul_smul]

lemma isFiniteRankFlat_closure {L : IntermediateField k κ} (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : (L : Set κ) ⊆ B) :
    IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) ((AlgebraicIndependent.matroid k κ).closure B) := by
  have := Desingularization.AbsorbingWords.isFiniteRankFlat_closure ((isRkFinite_matroid_intermediateField_iff hL).2 hB)
  rwa [closure_matroid_intermediateField, union_eq_self_of_subset_left h] at this

variable [IsAlgClosed κ]

lemma exists_permExtendHom_eq_indepOver_leastSupport (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) (h : γ ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) :
    ∃ g : S.finiteRankSupportSubgroup y₀, permExtendHom S y₀ g = γ ∧ IndepOver (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ)
      (leastSupport (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) g)
      ((AlgebraicIndependent.matroid k κ).closure (S.L (S.xi y₀)))
      ((AlgebraicIndependent.matroid k κ).closure B) := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have fL := S.L_fin (S.xi y₀)
  have hc := IsGenericOver.of_range_eq_union hB h1 h2 (Sum.elim_range _ _) (by simp)
  set c := Sum.elim (fun x : Fin r × Fin N => a x.1 x.2) b with hcd
  obtain ⟨g, e, hs⟩ := exists_permExtendHom_eq_supports_of_isLegalLoop h3 (isRkFinite_range (k := k) c) fun τ hτ => by
    rw [map_mapLetter_conjugateWord, mapLetter, show (fun j m => τ (a j m)) = a from
      funext₂ fun j m => hτ _ ⟨.inl (j, m), rfl⟩,
      show (fun m => τ (b m)) = b from funext fun m => hτ _ ⟨.inr m, rfl⟩]
  refine ⟨g, e, ?_⟩
  have fA := (isRkFinite_matroid_intermediateField_iff fL).2 fL.closure
  have fB := (isRkFinite_matroid_intermediateField_iff fL).2 hB.closure
  refine IndepOver.mono_left rfl (isRkFinite_range c) fA fB ?_ (subset_closure_mono
    (leastSupport_subset_closure (S.isHomogeneousMatroidAction_stabilizer hinf y₀) (S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀) (isRkFinite_range c) hs)
    subset_union_right)
  rw [indepOver_iff_relRkNat_le rfl (isRkFinite_range c) fA fB, relRkNat_matroid_intermediateField fL (isRkFinite_range c) (fL.closure.union hB.closure),
    (isGenericOver_iff_relRkNat_eq_card (fL.union (fL.closure.union hB.closure)) c).1 (hc.of_subset_closure hB
      (union_subset (subset_closure_of_subset rfl hL)
        (union_subset ((AlgebraicIndependent.matroid k κ).closure_subset_closure hL)
          subset_rfl)))]
  exact relRkNat_range_le_card fA c

lemma exists_mem_fixingOrbit_permExtendHom_eq (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) {g : S.finiteRankSupportSubgroup y₀}
    (h : permExtendHom S y₀ g ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) (h' : γ ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) :
    ∃ g' ∈ fixingOrbit (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g,
      permExtendHom S y₀ g' = γ := by
  obtain ⟨σ, e1, e2, e3⟩ := exists_smul_eq_permConj_of_mem_genericConjugateLoops hB.closure (subset_closure_of_subset rfl hL) (genericConjugateLoops_subset_of_subset_closure hB subset_rfl h)
    (genericConjugateLoops_subset_of_subset_closure hB subset_rfl h')
  exact ⟨_, ⟨MoveSystem.Stabilizer.ofSmulEq S σ e1, mem_fixingSubgroup_iff.2 e2, rfl⟩, (permExtendHom_smul _ _).trans e3⟩

lemma map_typeRatioSubgroup_permExtendHom (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.MovePreservesIndex i) (hG : S.MovesCompose i)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) {g : S.finiteRankSupportSubgroup y₀}
    (h : permExtendHom S y₀ g ∈ genericConjugateLoops R (S.xi y₀) B ℓ i) :
    (typeRatioSubgroup (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g).map (permExtendHom S y₀) =
      Subgroup.closure (genericConjugateLoops R (S.xi y₀) B ℓ i) := by
  apply le_antisymm
  · have key : ∀ z ∈ fixingOrbit (S.Stabilizer y₀) ((AlgebraicIndependent.matroid k κ).closure B) g,
        permExtendHom S y₀ z ∈ Subgroup.closure (genericConjugateLoops R (S.xi y₀) B ℓ i) := by
      rintro _ ⟨σ, hσ, rfl⟩
      have := permConj_mem_genericConjugateLoops_smul hB σ.val h
      rw [stabilizer_smul_index, ← permExtendHom_smul, show S.res σ.val '' B = B from
        smul_eq_self_of_mem_fixingSubgroup (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl))] at this
      exact Subgroup.subset_closure this
    rw [Subgroup.map_le_iff_le_comap]
    refine typeRatioSubgroup_le fun z hz z' hz' => ?_
    rw [Subgroup.mem_comap, map_mul, map_inv]
    exact mul_mem (key z hz) (inv_mem (key z' hz'))
  · rw [Subgroup.closure_le]
    intro γ hγ
    obtain ⟨γ₁, h1, γ₂, h2, rfl⟩ := exists_eq_mul_inv_of_mem_genericConjugateLoops hinf hi hG hB (subset_closure_of_subset rfl hL) hγ
    obtain ⟨g₁, o1, rfl⟩ := exists_mem_fixingOrbit_permExtendHom_eq hB hL h h1
    obtain ⟨g₂, o2, rfl⟩ := exists_mem_fixingOrbit_permExtendHom_eq hB hL h h2
    exact ⟨_, mul_inv_mem_typeRatioSubgroup o1 o2, by simp⟩

lemma exists_isConnected_map_permExtendHom_eq_closure (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hi : S.MovePreservesIndex i) (hG : S.MovesCompose i) (y₀ : Y)
    (ℓ : Fin r → I × Bool) : ∃ H : Subgroup (S.finiteRankSupportSubgroup y₀),
    IsConnected (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) H ∧
    ∀ B, (AlgebraicIndependent.matroid k κ).IsRkFinite B → (S.L (S.xi y₀) : Set κ) ⊆ B →
      H.map (permExtendHom S y₀) = Subgroup.closure (genericConjugateLoops R (S.xi y₀) B ℓ i) := by
  have fL := S.L_fin (S.xi y₀)
  obtain ⟨γ₀, h0⟩ := genericConjugateLoops_nonempty (R := R) (ℓ := ℓ) (y₀ := y₀) hinf hi fL (subset_closure_of_subset rfl subset_rfl)
  obtain ⟨g₀, rfl, -⟩ := exists_permExtendHom_eq_indepOver_leastSupport hinf fL subset_rfl h0
  have bA := isFiniteRankFlat_closure fL fL subset_rfl
  refine ⟨_, ⟨_, g₀, bA, rfl⟩, fun B hB hL => ?_⟩
  obtain ⟨γ₁, h1⟩ := genericConjugateLoops_nonempty (R := R) (ℓ := ℓ) (y₀ := y₀) hinf hi hB (subset_closure_of_subset rfl hL)
  obtain ⟨g₁, rfl, hI⟩ := exists_permExtendHom_eq_indepOver_leastSupport hinf hB hL h1
  obtain ⟨g', o, e⟩ := exists_mem_fixingOrbit_permExtendHom_eq fL subset_rfl h0 (genericConjugateLoops_subset_of_subset_closure hB (subset_closure_of_subset rfl hL) h1)
  obtain rfl := permExtendHom_injective y₀ e
  rw [← ((connectedHullGenericProperties κ _ _ (S.isHomogeneousMatroidAction_stabilizer hinf y₀) _ n (S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀) _ g₀ bA).2 _
    (isFiniteRankFlat_closure fL hB hL)
      ((AlgebraicIndependent.matroid k κ).closure_subset_closure hL)).2.2.2.2.2 g' o hI]
  exact map_typeRatioSubgroup_permExtendHom hinf hi hG hB hL h1

variable (R) in
def genericConjugateGenerators (T : Set I) (x : Ξ) (B : Set κ) : Set (Equiv.Perm Y) :=
  {γ | ∃ (r : ℕ) (ℓ : Fin r → I × Bool), ∃ i ∈ T, γ ∈ genericConjugateLoops R x B ℓ i}

variable (R) in
def genericConjugateSubgroup (T : Set I) (x : Ξ) : Subgroup (Equiv.Perm Y) := Subgroup.closure (genericConjugateGenerators R T x (S.L x))

variable {T : Set I}

lemma genericConjugateSubgroup_eq_closure (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hT : ∀ i ∈ T, S.MovePreservesIndex i) (hG : ∀ i, S.MovesCompose i)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y₀) : Set κ) ⊆ B) :
    genericConjugateSubgroup R T (S.xi y₀) = Subgroup.closure (genericConjugateGenerators R T (S.xi y₀) B) := by
  apply le_antisymm
  · rw [genericConjugateSubgroup, Subgroup.closure_le]
    rintro γ ⟨r, ℓ, i, hi, h⟩
    obtain ⟨H, -, e⟩ := exists_isConnected_map_permExtendHom_eq_closure (R := R) hinf (hT i hi) (hG i) y₀ ℓ
    have := Subgroup.subset_closure h
    rw [← e _ (S.L_fin _) subset_rfl, e B hB hL] at this
    exact Subgroup.closure_mono (k := genericConjugateGenerators R T _ B) (fun z hz => ⟨r, ℓ, i, hi, hz⟩) this
  · refine Subgroup.closure_mono ?_
    rintro γ ⟨r, ℓ, i, hi, h⟩
    exact ⟨r, ℓ, i, hi, genericConjugateLoops_subset_of_subset_closure hB (subset_closure_of_subset rfl hL) h⟩

lemma isNilpotent_genericConjugateSubgroup (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hT : ∀ i ∈ T, S.MovePreservesIndex i) (hG : ∀ i, S.MovesCompose i)
    (hN : S.ConnectedNilpotent) (y₀ : Y) : Group.IsNilpotent (genericConjugateSubgroup R T (S.xi y₀)) := by
  let 𝒮 : Set (Subgroup (S.finiteRankSupportSubgroup y₀)) :=
    {H | IsConnected (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) H ∧
      H.map (permExtendHom S y₀) ≤ genericConjugateSubgroup R T (S.xi y₀)}
  have hK := hN y₀ _ (sSupConnectedSubgroups κ _ _ (S.isHomogeneousMatroidAction_stabilizer hinf y₀) _ n (S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀) 𝒮
    fun _ h => h.1).1
  have e : genericConjugateSubgroup R T (S.xi y₀) = (sSup 𝒮).map (permExtendHom S y₀) := by
    apply le_antisymm
    · rw [genericConjugateSubgroup, Subgroup.closure_le]
      rintro γ ⟨r, ℓ, i, hi, h⟩
      obtain ⟨H, hH, e⟩ := exists_isConnected_map_permExtendHom_eq_closure (R := R) hinf (hT i hi) (hG i) y₀ ℓ
      have := Subgroup.subset_closure h
      rw [← e _ (S.L_fin _) subset_rfl] at this
      refine Subgroup.map_mono (le_sSup (s := 𝒮) ⟨hH, ?_⟩) this
      rw [e _ (S.L_fin _) subset_rfl]
      exact Subgroup.closure_mono fun z hz => ⟨r, ℓ, i, hi, hz⟩
    · rw [Subgroup.map_le_iff_le_comap]
      exact sSup_le fun H hH => Subgroup.map_le_iff_le_comap.1 hH.2
  rw [e]
  exact Group.nilpotent_of_surjective _ ((permExtendHom S y₀).subgroupMap_surjective _)

end Desingularization.AbsorbingWords.GenericWords
