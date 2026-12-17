import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StabilizerInvariantSubfield

open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
universe u v

section
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {A B S : Set κ} {H K : Subgroup G}
  {G' : Type*} [Group G'] [MulDistribMulAction Γ G']

lemma map_connectedSubgroup (f : G →* G') (hf : ∀ σ ∈ fixingSubgroup Γ B, ∀ x, f (σ • x) = σ • f x) (g : G) :
    (connectedSubgroup Γ B g).map f = connectedSubgroup Γ B (f g) := by
  rw [connectedSubgroup, MonoidHom.map_closure, connectedSubgroup]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, by rw [map_mul, map_inv, hf σ hσ, hf τ hτ]⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, rfl⟩, by rw [map_mul, map_inv, hf σ hσ, hf τ hτ]⟩

theorem IsConnectedSubgroup.map (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hH : IsConnectedSubgroup Γ M H)
    (fS : M.IsRkFinite S) (f : G →* G')
    (hf : ∀ σ ∈ fixingSubgroup Γ S, ∀ x, f (σ • x) = σ • f x) : IsConnectedSubgroup Γ M (H.map f) := by
  obtain ⟨B, hB, hSB, g, rfl⟩ := exists_isConnectedOver_superset hG hF hH fS
  exact ⟨B, f g, hB, map_connectedSubgroup f (fun σ hσ => hf σ (mem_fixingSubgroup_of_subset hσ hSB)) g⟩

lemma natRelRank_map_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {n' : ℕ} (hF' : HasBoundedSupport Γ M G' n')
    (fB : M.IsRkFinite B) (f : G → G')
    (hf : ∀ σ ∈ fixingSubgroup Γ B, ∀ x, f (σ • x) = σ • f x) (x : G) :
    natRelRank Γ M B (f x) ≤ natRelRank Γ M B x :=
  relativeRank_le_of_subset_closure (isRkFinite_leastSupport hG hF x) fB (subset_closure_of_subset hG.ground subset_rfl)
    (leastSupport_subset_closure hG hF' ((isRkFinite_leastSupport hG hF x).union fB) (supports_iff_forall_fixingSubgroup.2 fun σ hσ => by
      rw [← hf σ (mem_fixingSubgroup_of_subset hσ subset_union_right),
        smul_eq_self_of_leastSupport_subset hG hF hσ subset_union_left]))

theorem IsConnectedSubgroup.genericDim_map_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {n' : ℕ}
    (hF' : HasBoundedSupport Γ M G' n') (hH : IsConnectedSubgroup Γ M H) (fS : M.IsRkFinite S) (f : G →* G')
    (hf : ∀ σ ∈ fixingSubgroup Γ S, ∀ x, f (σ • x) = σ • f x) :
    genericDim Γ M (H.map f) ≤ genericDim Γ M H := by
  obtain ⟨B, hB, hSB, o⟩ := exists_isConnectedOver_superset hG hF hH fS
  have hf' : ∀ σ ∈ fixingSubgroup Γ B, ∀ x, f (σ • x) = σ • f x :=
    fun σ hσ => hf σ (mem_fixingSubgroup_of_subset hσ hSB)
  have o' : IsConnectedOver Γ B (H.map f) := by
    obtain ⟨g, rfl⟩ := o
    exact ⟨f g, map_connectedSubgroup f hf' g⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := o'.exists_isGenericOver hG hF' hB
  refine e ▸ le_trans ?_ (o.relRank_le_genericDim hG hF hB hx)
  rw [← cast_natRelRank hG hF' hB.isRkFinite, ← cast_natRelRank hG hF hB.isRkFinite]
  exact_mod_cast natRelRank_map_le hG hF hF' hB.isRkFinite f hf' x

lemma identityComponent_le (S : Subgroup G) : identityComponent Γ M S ≤ S := sSup_le fun _ h => h.2

lemma IsConnectedSubgroup.le_identityComponent (hH : IsConnectedSubgroup Γ M H) (h : H ≤ K) : H ≤ identityComponent Γ M K := le_sSup ⟨hH, h⟩

lemma identityComponent_mono (h : H ≤ K) : identityComponent Γ M H ≤ identityComponent Γ M K :=
  sSup_le_sSup fun _ h' => ⟨h'.1, h'.2.trans h⟩

theorem isConnectedSubgroup_identityComponent (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (S : Subgroup G) :
    IsConnectedSubgroup Γ M (identityComponent Γ M S) := (connectedSubgroupSupClosed κ Γ M hG G n hF _ fun H (h : H ∈ {H : Subgroup G | IsConnectedSubgroup Γ M H ∧ H ≤ S}) => h.1).1

lemma connectedSubgroup_le_of_stable (hK : ∀ σ ∈ fixingSubgroup Γ B, ∀ x ∈ K, σ • x ∈ K) {g : G} (hg : g ∈ K) :
    connectedSubgroup Γ B g ≤ K := by
  refine connectedSubgroup_le_of_forall_mul_inv_mem ?_
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
  exact mul_mem (hK σ hσ g hg) (inv_mem (hK τ hτ g hg))

theorem smul_mul_inv_mem_identityComponent (hB : IsFiniteRankFlat M B)
    (hK : ∀ σ ∈ fixingSubgroup Γ B, ∀ x ∈ K, σ • x ∈ K) {g : G} (hg : g ∈ K) {σ : Γ}
    (hσ : σ ∈ fixingSubgroup Γ B) : σ • g * g⁻¹ ∈ identityComponent Γ M K :=
  IsConnectedSubgroup.le_identityComponent ⟨B, g, hB, rfl⟩ (connectedSubgroup_le_of_stable hK hg)
    (mul_inv_mem_connectedSubgroup ⟨σ, hσ, rfl⟩ (mem_typeOrbit_self _ _))

lemma smul_mem_connectedSubgroup_smul (σ : Γ) (A : Set κ) (g : G) {x : G} (hx : x ∈ connectedSubgroup Γ A g) :
    σ • x ∈ connectedSubgroup Γ (σ • A) (σ • g) := by
  have key : ∀ y ∈ typeOrbit Γ A g, σ • y ∈ typeOrbit Γ (σ • A) (σ • g) := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨σ * τ * σ⁻¹, mem_fixingSubgroup_iff.2 ?_, by simp [mul_smul]⟩
    rintro _ ⟨a, ha, rfl⟩
    simp [mul_smul, mem_fixingSubgroup_iff.1 hτ a ha]
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [smul_mul', smul_inv']
    exact mul_inv_mem_connectedSubgroup (key a ha) (key b hb)
  | one => rw [smul_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [smul_mul']; exact mul_mem hx hy
  | inv x _ hx => rw [smul_inv']; exact inv_mem hx

theorem smul_mem_identityComponent (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {σ : Γ} (hK : ∀ x ∈ K, σ • x ∈ K)
    {x : G} (hx : x ∈ identityComponent Γ M K) : σ • x ∈ identityComponent Γ M K := by
  obtain ⟨A, g, hA, e⟩ := isConnectedSubgroup_identityComponent hG hF K
  refine IsConnectedSubgroup.le_identityComponent ⟨_, _, hG.isFiniteRankFlat_smul σ hA, rfl⟩ (fun y hy => ?_)
    (smul_mem_connectedSubgroup_smul σ A g (e ▸ hx))
  have := smul_mem_connectedSubgroup_smul σ⁻¹ _ _ hy
  rw [inv_smul_smul, inv_smul_smul, ← e] at this
  simpa using hK _ (identityComponent_le K this)

theorem IsConnectedSubgroup.le_of_subset_mul_finite (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hH : IsConnectedSubgroup Γ M H)
    (fS : M.IsRkFinite S) (hK : ∀ σ ∈ fixingSubgroup Γ S, ∀ x ∈ K, σ • x ∈ K) {F : Set G}
    (fF : F.Finite) (h : ∀ x ∈ H, ∃ k ∈ K, ∃ f ∈ F, x = k * f) : H ≤ K := by
  obtain ⟨B, hB, hSB, o⟩ := exists_isConnectedOver_superset hG hF hH (fS.union (isRkFinite_biUnion_leastSupport hG hF fF))
  obtain ⟨x, hx⟩ := o.exists_isGenericOver hG hF hB
  obtain ⟨k, hk, f, hf, rfl⟩ := h x hx.1
  rw [← o.connectedSubgroup_eq hG hF hB hx]
  refine connectedSubgroup_le_of_forall_mul_inv_mem ?_
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
  have s : leastSupport Γ M f ⊆ B :=
    ((subset_biUnion_of_mem (u := fun h => leastSupport Γ M h) hf).trans subset_union_right).trans hSB
  have s' : S ⊆ B := subset_union_left.trans hSB
  rw [smul_mul', smul_mul', smul_eq_self_of_leastSupport_subset hG hF hσ s, smul_eq_self_of_leastSupport_subset hG hF hτ s]
  simpa [mul_assoc] using mul_mem (hK σ (mem_fixingSubgroup_of_subset hσ s') k hk)
    (inv_mem (hK τ (mem_fixingSubgroup_of_subset hτ s') k hk))

end

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] {ι : Type*}

@[simp] lemma toAdd_smul_apply (σ : κ ≃ₐ[L] κ) (z : Multiplicative (ι → κ)) (i : ι) :
    (σ • z).toAdd i = σ (z.toAdd i) := rfl

lemma multiplicative_pi_ext {x y : Multiplicative (ι → κ)} (h : ∀ i, x.toAdd i = y.toAdd i) : x = y :=
  Multiplicative.toAdd.injective (funext h)

lemma eRk_range_le_card [Fintype ι] (z : ι → κ) :
    (AlgebraicIndependent.matroid L κ).eRk (range z) ≤ Fintype.card ι := by
  refine ((AlgebraicIndependent.matroid L κ).eRk_le_encard _).trans ?_
  rw [← image_univ]
  exact (encard_image_le _ _).trans (by simp)

lemma isRkFinite_range_of_finite [Finite ι] (z : ι → κ) :
    (AlgebraicIndependent.matroid L κ).IsRkFinite (range z) :=
  (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range z)

lemma supports_of_range_subset (z : Multiplicative (ι → κ)) {S : Set κ} (h : range z.toAdd ⊆ S) :
    MulAction.Supports (κ ≃ₐ[L] κ) S z :=
  supports_iff_forall_fixingSubgroup.2 fun _ hσ => multiplicative_pi_ext fun i => mem_fixingSubgroup_iff.1 hσ _ (h ⟨i, rfl⟩)

theorem hasBoundedSupport_pi [Fintype ι] : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
    (Multiplicative (ι → κ)) (Fintype.card ι) :=
  fun z => ⟨(AlgebraicIndependent.matroid L κ).closure (range z.toAdd),
    (AlgebraicIndependent.matroid L κ).isFlat_closure _,
    by rw [Matroid.eRk_closure_eq]; exact eRk_range_le_card _,
    supports_of_range_subset z (subset_closure_of_subset rfl subset_rfl)⟩

theorem leastSupport_pi [IsAlgClosed κ] [Finite ι] (z : Multiplicative (ι → κ)) :
    leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) z =
      (AlgebraicIndependent.matroid L κ).closure (range z.toAdd) := by
  refine subset_antisymm (sInter_subset_of_mem ⟨isFiniteRankFlat_closure (isRkFinite_range_of_finite _),
    supports_of_range_subset z (subset_closure_of_subset rfl subset_rfl)⟩) (subset_sInter fun A hA => ?_)
  rw [← hA.1.closure_eq]
  refine Matroid.closure_subset_closure _ ?_
  rintro _ ⟨i, rfl⟩
  rw [← coe_stabilizerInvariantField_of_isFiniteRankFlat hA.1]
  exact mem_stabilizerInvariantField_iff.2 fun σ hσ => congrArg (fun y => y.toAdd i) (supports_iff_forall_fixingSubgroup.1 hA.2 σ hσ)

theorem relRank_pi [IsAlgClosed κ] [Finite ι] (A : Set κ) (z : Multiplicative (ι → κ)) :
    relRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) A z =
      (AlgebraicIndependent.matroid L κ).eRk (range z.toAdd ∪ A) -
        (AlgebraicIndependent.matroid L κ).eRk A := by
  simp [relRank, leastSupport_pi]

lemma exists_notMem_closure (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {S : Set κ} (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) :
    ∃ t, t ∉ (AlgebraicIndependent.matroid L κ).closure S := by
  by_contra h
  push Not at h
  exact hinf (fS.closure.subset fun t _ => h t)

theorem isConnectedSubgroup_top [IsAlgClosed κ] [Finite ι]
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) :
    IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (⊤ : Subgroup (Multiplicative (ι → κ))) := by
  classical
  have := Fintype.ofFinite ι
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have h := isConnectedSubgroup_identityComponent hG (hasBoundedSupport_pi (ι := ι)) ⊤
  suffices e : identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (⊤ : Subgroup (Multiplicative (ι → κ))) = ⊤ by rwa [e] at h
  refine top_le_iff.1 fun z _ => ?_
  have e : z = ∏ i, Multiplicative.ofAdd (Pi.single i (z.toAdd i)) := by
    rw [← ofAdd_sum, Finset.univ_sum_single]; rfl
  rw [e]
  refine prod_mem fun i _ => ?_
  have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite {z.toAdd i} :=
    (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_singleton _)
  obtain ⟨t, ht⟩ := exists_notMem_closure hinf fS
  obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_transcendental (z := z.toAdd i) (transcendental_matroidClosureField ht)
    (by rw [← SetLike.mem_coe, AlgebraicMatroid.coe_matroidClosureField]; exact subset_closure_of_subset rfl subset_rfl rfl)
  rw [AlgebraicMatroid.coe_matroidClosureField] at hσ
  have := smul_mul_inv_mem_identityComponent (K := ⊤) (isFiniteRankFlat_closure fS) (fun _ _ _ _ => trivial)
    (g := Multiplicative.ofAdd (Pi.single i t : ι → κ)) trivial hσ
  convert this using 1
  refine multiplicative_pi_ext fun j => ?_
  by_cases hj : j = i
  · subst hj; simp [e]
  · simp [hj]

theorem isConnectedSubgroup_range [IsAlgClosed κ] [Finite ι]
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {S : Set κ}
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {G : Type*} [Group G]
    [MulDistribMulAction (κ ≃ₐ[L] κ) G]
    (f : Multiplicative (ι → κ) →* G)
    (hf : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ x, f (σ • x) = σ • f x) :
    IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) f.range := by
  have := Fintype.ofFinite ι
  rw [MonoidHom.range_eq_map]
  exact (isConnectedSubgroup_top hinf).map (algebraicMatroidIsHomogeneous L κ hinf) hasBoundedSupport_pi fS f hf

lemma exists_isRkFinite_coeffsMem [Finite ι] (χ : ι → κ[X]) :
    ∃ S : Set κ, (AlgebraicIndependent.matroid L κ).IsRkFinite S ∧ ∀ i, CoeffsMem S (χ i) := by
  refine ⟨⋃ i, insert 0 ((χ i).coeffs : Set κ),
    (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite
    (finite_iUnion fun i => (Finset.finite_toSet _).insert 0), fun i k => mem_iUnion.2 ⟨i, ?_⟩⟩
  by_cases h : (χ i).coeff k = 0
  · simp [h]
  · exact Or.inr (coeff_mem_coeffs h)

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
