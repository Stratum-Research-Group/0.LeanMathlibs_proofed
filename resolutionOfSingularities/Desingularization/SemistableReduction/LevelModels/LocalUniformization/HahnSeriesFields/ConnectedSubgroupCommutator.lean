import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroupLattice
open Set Pointwise
open scoped commutatorElement

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

namespace ConnectedSubgroup
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {A B D : Set κ} {H : Subgroup G}

lemma smul_commutatorElement (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {b : G} (hb : leastSupport Γ M b ⊆ B) {σ : Γ}
    (hσ : σ ∈ fixingSubgroup Γ B) (x : G) : σ • ⁅x, b⁆ = ⁅σ • x, b⁆ := by
  simp only [commutatorElement_def, smul_mul', smul_inv', smul_eq_self_of_leastSupport_subset hG hF hσ hb]

lemma isConnectedSubgroup_closure_commutator (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hH : IsConnectedSubgroup Γ M H) (b : G) :
    IsConnectedSubgroup Γ M (Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆}) := by
  have hE := hG.ground
  obtain ⟨B, hB, hb, o⟩ := exists_isConnectedOver_superset hG hF hH (isRkFinite_leastSupport hG hF b)
  have fB := hB.isRkFinite
  obtain ⟨x, hx⟩ := o.exists_isGenericOver hG hF hB
  have horb : ∀ y, IsGenericOver Γ M B H y → ⁅y, b⁆ ∈ typeOrbit Γ B ⁅x, b⁆ := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := o.mem_typeOrbit_of_isGenericOver hG hF hB hx hy
    exact ⟨σ, hσ, smul_commutatorElement hG hF hb hσ x⟩
  have hnorm : ∀ h ∈ H, ∀ c ∈ connectedSubgroup Γ B ⁅x, b⁆, h * c * h⁻¹ ∈ connectedSubgroup Γ B ⁅x, b⁆ := by
    intro h hh
    have fh := isRkFinite_leastSupport hG hF h
    have b' := isFiniteRankFlat_closure (fB.union fh)
    have s : B ⊆ M.closure (B ∪ leastSupport Γ M h) := subset_closure_of_subset hE subset_union_left
    have o' := o.mono hG hF hB b' s
    obtain ⟨y, hy'⟩ := o'.exists_isGenericOver hG hF b'
    have hy := o.isGenericOver_of_superset hG hF hB b'.isRkFinite s hy'
    have fy := isRkFinite_leastSupport hG hF y
    have i : IsIndepOver M (leastSupport Γ M ⁅y, b⁆) B (M.closure (B ∪ leastSupport Γ M h)) := by
      refine (isIndepOver_of_isGenericOver hG hF fB b'.isRkFinite s hy hy').mono_left hE fy fB b'.isRkFinite
        (leastSupport_subset_closure hG hF (fB.union fy) (supports_iff_forall_fixingSubgroup.2 fun σ hσ => ?_))
      rw [smul_commutatorElement hG hF hb (mem_fixingSubgroup_of_subset hσ subset_union_left),
        smul_eq_self_of_leastSupport_subset hG hF hσ subset_union_right]
    have e : connectedSubgroup Γ (M.closure (B ∪ leastSupport Γ M h)) ⁅y, b⁆ = connectedSubgroup Γ B ⁅x, b⁆ := by
      rw [connectedSubgroup_eq_of_isIndepOver hG hF hB b' s i, connectedSubgroup, typeOrbit_eq_of_mem (horb y hy), connectedSubgroup]
    have key : ∀ σ ∈ fixingSubgroup Γ (M.closure (B ∪ leastSupport Γ M h)),
        IsGenericOver Γ M B H (h * σ • y) := fun σ hσ => by
      have g := o'.isGenericOver_of_mem_typeOrbit hG hF b' hy' ⟨σ, hσ, rfl⟩
      refine o.isGenericOver_of_superset hG hF hB b'.isRkFinite s ⟨mul_mem hh g.1, ?_⟩
      rw [relRank_mul_left hG hF b'.isRkFinite (subset_closure_of_subset hE (subset_closure_of_subset hE subset_union_right)), g.2]
    have : connectedSubgroup Γ (M.closure (B ∪ leastSupport Γ M h)) ⁅y, b⁆ ≤
        (connectedSubgroup Γ B ⁅x, b⁆).comap (MulAut.conj h).toMonoidHom := by
      refine connectedSubgroup_le_of_forall_mul_inv_mem ?_
      rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
      have := mul_inv_mem_connectedSubgroup (horb _ (key σ hσ)) (horb _ (key τ hτ))
      rw [smul_commutatorElement hG hF (hb.trans s) hσ, smul_commutatorElement hG hF (hb.trans s) hτ,
        Subgroup.mem_comap]
      convert this using 1
      simp only [commutatorElement_def, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    rw [e] at this
    exact fun c hc => this hc
  refine ⟨B, ⁅x, b⁆, hB, le_antisymm ((Subgroup.closure_le _).2 ?_) (connectedSubgroup_le_of_forall_mul_inv_mem ?_)⟩
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := o.exists_eq_mul_inv hG hF hB hh
    have inv : ∀ y, IsGenericOver Γ M B H y → IsGenericOver Γ M B H y⁻¹ := fun y hy =>
      ⟨inv_mem hy.1, by rw [relRank, leastSupport_inv]; exact hy.2⟩
    have := hnorm y hy.1 _ (mul_inv_mem_connectedSubgroup (horb _ (inv z hz)) (horb _ (inv y hy)))
    change _ ∈ connectedSubgroup Γ B ⁅x, b⁆
    convert this using 1
    simp only [commutatorElement_def]
    group
  · rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
    rw [smul_commutatorElement hG hF hb hσ, smul_commutatorElement hG hF hb hτ]
    exact mul_mem (Subgroup.subset_closure ⟨_, o.smul_mem hσ hx.1, rfl⟩)
      (inv_mem (Subgroup.subset_closure ⟨_, o.smul_mem hτ hx.1, rfl⟩))

lemma commutator_eq_sSup_closure (H K : Subgroup G) : ⁅H, K⁆ =
    sSup {C | ∃ b ∈ K, C = Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆}} := by
  refine le_antisymm (Subgroup.commutator_le.2 fun h hh b hb => ?_) (sSup_le ?_)
  · exact le_sSup (s := {C | ∃ b ∈ K, C = Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆}})
      ⟨b, hb, rfl⟩ (Subgroup.subset_closure ⟨h, hh, rfl⟩)
  · rintro _ ⟨b, hb, rfl⟩
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨h, hh, rfl⟩
    exact Subgroup.commutator_mem_commutator hh hb

lemma isConnectedSubgroup_commutator (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hH : IsConnectedSubgroup Γ M H)
    (K : Subgroup G) : IsConnectedSubgroup Γ M ⁅H, K⁆ := by
  rw [commutator_eq_sSup_closure]
  refine (connectedSubgroupSupClosed κ Γ M hG G n hF _ ?_).1
  rintro _ ⟨b, -, rfl⟩
  exact isConnectedSubgroup_closure_commutator hG hF hH b

lemma exists_finite_commutator_le_closure (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hH : IsConnectedSubgroup Γ M H)
    (K : Subgroup G) : ∃ s : Set G, s.Finite ∧ s ⊆ K ∧
      ⁅H, K⁆ ≤ Subgroup.closure {z | ∃ h ∈ H, ∃ b ∈ s, z = ⁅h, b⁆} := by
  obtain ⟨T, hT, fT, e⟩ := (connectedSubgroupSupClosed κ Γ M hG G n hF
    {C | ∃ b ∈ K, C = Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆}}
    (by rintro _ ⟨b, -, rfl⟩; exact isConnectedSubgroup_closure_commutator hG hF hH b)).2
  have hT' : ∀ C : T, ∃ b ∈ K, C.1 = Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, b⁆} :=
    fun C => hT C.2
  choose f hf ef using hT'
  have := fT.to_subtype
  refine ⟨range f, finite_range f, range_subset_iff.2 hf, ?_⟩
  rw [commutator_eq_sSup_closure, ← e]
  refine sSup_le fun C hC => (ef ⟨C, hC⟩).le.trans (Subgroup.closure_mono ?_)
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, hh, _, mem_range_self _, rfl⟩

lemma pow_mul_inv_mul_inv_mem_commutator {y z : G} (hy : y ∈ H) (hz : z ∈ H) (p : ℕ) :
    (y * z⁻¹) ^ p * (y ^ p * (z ^ p)⁻¹)⁻¹ ∈ ⁅H, H⁆ := by
  have h1 : ((⟨y, hy⟩ : H) * ⟨z, hz⟩⁻¹) ^ p * (⟨y, hy⟩ ^ p * (⟨z, hz⟩ ^ p)⁻¹)⁻¹ ∈
      commutator H := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    simp only [map_mul, map_pow, map_inv, mul_pow, inv_pow, mul_inv_cancel]
  have h2 := Subgroup.mem_map_of_mem H.subtype h1
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.subtype_range] at h2
  simpa using h2

end ConnectedSubgroup

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup

universe u v w

theorem connectedSubgroupCommutatorClosed : ConnectedSubgroupCommutatorClosed.{u, v, w} := by
  intro κ Γ _ _ M hG G _ _ n hF H hH
  refine ⟨isConnectedSubgroup_closure_commutator hG hF hH, isConnectedSubgroup_commutator hG hF hH, fun p => ?_⟩
  obtain ⟨B, hB, -, o⟩ := exists_isConnectedOver_superset hG hF hH (.empty M)
  obtain ⟨x, hx⟩ := o.exists_isGenericOver hG hF hB
  have e : Subgroup.closure {z | ∃ h ∈ H, z = h ^ p} ⊔ ⁅H, H⁆ = connectedSubgroup Γ B (x ^ p) ⊔ ⁅H, H⁆ := by
    refine le_antisymm (sup_le ((Subgroup.closure_le _).2 ?_) le_sup_right)
      (sup_le_sup_right (connectedSubgroup_le_of_forall_mul_inv_mem ?_) _)
    · rintro _ ⟨h, hh, rfl⟩
      obtain ⟨y, z, hy, hz, rfl⟩ := o.exists_eq_mul_inv hG hF hB hh
      have horb : ∀ y, IsGenericOver Γ M B H y → y ^ p ∈ typeOrbit Γ B (x ^ p) := fun y hy => by
        obtain ⟨σ, hσ, rfl⟩ := o.mem_typeOrbit_of_isGenericOver hG hF hB hx hy
        exact ⟨σ, hσ, smul_pow' σ x p⟩
      have := mul_mem (Subgroup.mem_sup_right (S := connectedSubgroup Γ B (x ^ p))
        (pow_mul_inv_mul_inv_mem_commutator hy.1 hz.1 p))
        (Subgroup.mem_sup_left (mul_inv_mem_connectedSubgroup (horb y hy) (horb z hz)))
      rwa [inv_mul_cancel_right] at this
    · rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
      rw [smul_pow', smul_pow']
      exact mul_mem (Subgroup.subset_closure ⟨_, o.smul_mem hσ hx.1, rfl⟩)
        (inv_mem (Subgroup.subset_closure ⟨_, o.smul_mem hτ hx.1, rfl⟩))
  rw [e]
  exact isConnectedSubgroup_sup hG hF ⟨B, _, hB, rfl⟩ (isConnectedSubgroup_commutator hG hF hH H)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
