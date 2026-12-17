import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicCoefficientClosure
open Set
open scoped commutatorElement

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

variable {k K F : Type*} [Field k] [Field K] [NormedField F] [IsUltrametricDist F]
  [Algebra k K] [Algebra k F]

def basePoint (P : K →ₐ[k] F) : gradedClasses P := ⟨toNearQuotient P, toNearQuotient_mem_gradedClasses P⟩

def toAlgEquiv {P : K →ₐ[k] F} : gradedStabilizer P →* (F ≃ₐ[k] F) := (isometries k F).subtype.comp (gradedStabilizer P).subtype

theorem norm_toAlgEquiv_apply {P : K →ₐ[k] F} (g : gradedStabilizer P) (x : F) : ‖toAlgEquiv g x‖ = ‖x‖ := (g : isometries k F).2 x

theorem smul_basePoint_eq_of_forall_apply_eq {P : K →ₐ[k] F} {g : gradedStabilizer P} (h : ∀ f, toAlgEquiv g (P f) = P f) : g • basePoint P = basePoint P :=
  Subtype.ext (congrArg toNearQuotient (AlgHom.ext h))

theorem equivariantPerms_apply_smul {P : K →ₐ[k] F} (γ : equivariantPerms P) {g : gradedStabilizer P} (hg : toAlgEquiv g ∈ gradedTrivial k F) (y : gradedClasses P) :
    γ.1 (g • y) = g • γ.1 y := γ.2 g hg y

def ofMemSubgroup (P : K →ₐ[k] F) {ρ : F ≃ₐ[k] F} (h : ρ ∈ gradedTrivial k F) : gradedStabilizer P :=
  ⟨⟨ρ, gradedTrivial_le_isometries h⟩, mem_gradedStabilizer_of_mem_gradedTrivial P h⟩

theorem exists_gradedTrivial_smul_basePoint_eq [IsAlgClosed F] (hS : SphericallyComplete F) {P : K →ₐ[k] F} (y : gradedClasses P) :
    ∃ g : gradedStabilizer P, toAlgEquiv g ∈ gradedTrivial k F ∧ g • basePoint P = y := by
  obtain ⟨_, Q, hQ, rfl⟩ := y
  let e : K ≃+* (P : K →+* F).fieldRange :=
    RingEquiv.ofBijective (P : K →+* F).rangeRestrictField (P : K →+* F).rangeRestrictField_bijective
  let σ : (P : K →+* F).fieldRange →+* F := (Q : K →+* F).comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = Q z := fun z => congrArg Q (e.symm_apply_apply z)
  obtain ⟨ρ, h1, h2⟩ := extendsNearIdentityEmbedding F hS _ σ fun x hx => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ]
    exact hQ z (by simpa using hx)
  have h3 : ∀ z, ρ (P z) = Q z := fun z => (h2 (e z)).trans (hσ z)
  let ρ' : F ≃ₐ[k] F := AlgEquiv.ofRingEquiv (f := ρ) fun a => by
    rw [← P.commutes, h3, P.commutes, Q.commutes]
  exact ⟨ofMemSubgroup P (ρ := ρ') h1, h1, Subtype.ext (congrArg toNearQuotient (AlgHom.ext h3))⟩

theorem equivariantPerms_ext_of_apply_basePoint [IsAlgClosed F] (hS : SphericallyComplete F) {P : K →ₐ[k] F} {γ γ' : equivariantPerms P}
    (h : γ.1 (basePoint P) = γ'.1 (basePoint P)) : γ = γ' :=
  Subtype.ext (Equiv.ext fun y => by
    obtain ⟨g, hg, rfl⟩ := exists_gradedTrivial_smul_basePoint_eq hS y
    rw [equivariantPerms_apply_smul γ hg, equivariantPerms_apply_smul γ' hg, h])

def basePointStabilizer (P : K →ₐ[k] F) (T : Set K) : Subgroup (equivariantPerms P × gradedStabilizer P) where
  carrier := {x | toAlgEquiv x.2 ∈ gradedTrivial k F ∧ x.1.1 (x.2 • basePoint P) = basePoint P ∧ ∀ t ∈ T, toAlgEquiv x.2 (P t) = P t}
  one_mem' := ⟨(gradedTrivial k F).one_mem, by simp, fun _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb => by
    refine ⟨(gradedTrivial k F).mul_mem ha.1 hb.1, ?_, fun t ht => ?_⟩
    · change a.1.1 (b.1.1 ((a.2 * b.2) • basePoint P)) = _
      rw [mul_smul, equivariantPerms_apply_smul b.1 ha.1, hb.2.1, ha.2.1]
    · change toAlgEquiv a.2 (toAlgEquiv b.2 (P t)) = _
      rw [hb.2.2 t ht, ha.2.2 t ht]
  inv_mem' := fun {a} ha => by
    refine ⟨(gradedTrivial k F).inv_mem ha.1, ?_, fun t ht => ?_⟩
    · change a.1.1.symm (a.2⁻¹ • basePoint P) = _
      rw [Equiv.symm_apply_eq, inv_smul_eq_iff, ← equivariantPerms_apply_smul a.1 ha.1, ha.2.1]
    · change (toAlgEquiv a.2).symm (P t) = _
      rw [AlgEquiv.symm_apply_eq, ha.2.2 t ht]

theorem mem_basePointStabilizer_empty_map_fst [IsAlgClosed F] (hS : SphericallyComplete F) {P : K →ₐ[k] F} (γ : equivariantPerms P) :
    γ ∈ (basePointStabilizer P ∅).map (MonoidHom.fst _ _) := by
  obtain ⟨g, hg, h⟩ := exists_gradedTrivial_smul_basePoint_eq hS (γ.1.symm (basePoint P))
  exact ⟨(γ, g), ⟨hg, by simp [h], by simp⟩, rfl⟩

theorem basePointStabilizer_map_fst_finite [IsAlgClosed F] (hS : SphericallyComplete F) [Algebra.EssFiniteType k K]
    (P : K →ₐ[k] F) {T : Set K} (hf : ∀ f : K, IsAlgebraic (Algebra.adjoin k T) f) :
    ((basePointStabilizer P T).map (MonoidHom.fst _ _) : Set (equivariantPerms P)).Finite := by
  refine Set.Finite.of_finite_image (f := fun γ : equivariantPerms P => (γ⁻¹.1 (basePoint P) : NearQuotient k K F))
    (((finite_algHom_eqOn_of_isAlgebraic hf P).image toNearQuotient).subset ?_) fun _ _ _ _ h =>
      inv_injective (equivariantPerms_ext_of_apply_basePoint hS (Subtype.ext h))
  rintro _ ⟨_, ⟨⟨γ, g⟩, h, rfl⟩, rfl⟩
  refine ⟨(toAlgEquiv g : F →ₐ[k] F).comp P, h.2.2, ?_⟩
  have : γ⁻¹.1 (basePoint P) = g • basePoint P := (Equiv.symm_apply_eq _).2 h.2.1.symm
  exact (congrArg Subtype.val this).symm

def openDisc (F : Type*) [NormedField F] [IsUltrametricDist F] (s : ℝ) : AddSubgroup F where
  carrier := {e | ‖e‖ < s ∨ e = 0}
  zero_mem' := Or.inr rfl
  add_mem' := by
    rintro a b (ha | rfl) (hb | rfl)
    · exact Or.inl ((IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb))
    · simpa using Or.inl ha
    · simpa using Or.inl hb
    · simp
  neg_mem' := fun h => by simpa using h

def boundedDisplacementStabilizer (P : K →ₐ[k] F) (T : Set K) (τ : F) (s : ℝ) (hs : 0 ≤ s) : Subgroup (equivariantPerms P × gradedStabilizer P) where
  carrier := {x | x ∈ basePointStabilizer P T ∧ ‖toAlgEquiv x.2 τ - τ‖ ≤ s}
  one_mem' := ⟨one_mem _, by simpa using hs⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1,
    (norm_sub_le_max _ (toAlgEquiv a.2 τ) _).trans (max_le (by
      change ‖toAlgEquiv a.2 (toAlgEquiv b.2 τ) - _‖ ≤ s
      rw [← map_sub, norm_toAlgEquiv_apply]
      exact hb.2) ha.2)⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    rw [← norm_toAlgEquiv_apply a.2, map_sub, norm_sub_rev]
    change ‖_ - toAlgEquiv a.2 ((toAlgEquiv a.2).symm τ)‖ ≤ s
    rw [AlgEquiv.apply_symm_apply]
    exact ha.2⟩

def displacementHom (P : K →ₐ[k] F) (T : Set K) (τ : F) (s : ℝ) (hs : 0 ≤ s) :
    boundedDisplacementStabilizer P T τ s hs →* Multiplicative (F ⧸ openDisc F s) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd ((toAlgEquiv x.1.2 τ - τ : F) : F ⧸ openDisc F s))
    fun a b => by
      rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
      refine congrArg _ (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
      change toAlgEquiv a.1.2 (toAlgEquiv b.1.2 τ) - τ - _ ∈ _
      have e : toAlgEquiv a.1.2 (toAlgEquiv b.1.2 τ) - τ - (toAlgEquiv a.1.2 τ - τ + (toAlgEquiv b.1.2 τ - τ)) =
          toAlgEquiv a.1.2 (toAlgEquiv b.1.2 τ - τ) - (toAlgEquiv b.1.2 τ - τ) := by
        rw [map_sub]; ring
      rw [e]
      by_cases h : toAlgEquiv b.1.2 τ - τ = 0
      · exact Or.inr (by simp [h])
      · exact Or.inl ((a.2.1.1 _ h).trans_le b.2.2)

def powSupCommutator {G : Type*} [Group G] (p : ℕ) (H : Subgroup G) : Subgroup G :=
  Subgroup.closure {z | ∃ h ∈ H, z = h ^ p} ⊔ ⁅H, H⁆

theorem powSupCommutator_le_basePointStabilizer_insert (p : ℕ) [CharP F p] (P : K →ₐ[k] F) (T : Set K) (t : K) (s : ℝ) (hs : 0 ≤ s)
    (H : Subgroup (equivariantPerms P))
    (hE : ∀ e : F, ‖e‖ < s → ∃ h, (1, h) ∈ basePointStabilizer P T ∧ toAlgEquiv h (P t) = P t + e)
    (hH : H ≤ (boundedDisplacementStabilizer P T (P t) s hs).map (MonoidHom.fst _ _)) :
    powSupCommutator p H ≤ (basePointStabilizer P (insert t T)).map (MonoidHom.fst _ _) := by
  have key : ∀ x : boundedDisplacementStabilizer P T (P t) s hs, displacementHom P T (P t) s hs x = 1 →
      x.1.1 ∈ (basePointStabilizer P (insert t T)).map (MonoidHom.fst _ _) := by
    rintro ⟨⟨γ, g⟩, hx⟩ h
    rcases (QuotientAddGroup.eq_zero_iff (N := openDisc F s) _).1 h with h | h
    · obtain ⟨h', h1, h2⟩ := hE (toAlgEquiv g (P t) - P t) h
      have h3 := mul_mem (inv_mem h1) hx.1
      refine ⟨_, ⟨h3.1, h3.2.1, ?_⟩, by simp⟩
      rintro u (rfl | hu)
      · change (toAlgEquiv h').symm (toAlgEquiv g (P u)) = _
        rw [AlgEquiv.symm_apply_eq, h2, add_sub_cancel]
      · exact h3.2.2 u hu
    · refine ⟨_, ⟨hx.1.1, hx.1.2.1, ?_⟩, rfl⟩
      rintro u (rfl | hu)
      · exact sub_eq_zero.1 h
      · exact hx.1.2.2 u hu
  refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.commutator_le.2 fun a ha b hb => ?_)
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hH hh
    refine key (⟨x, hx⟩ ^ p) ?_
    rw [map_pow]
    change Multiplicative.ofAdd (p • ((toAlgEquiv x.2 (P t) - P t : F) : F ⧸ openDisc F s)) = 1
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rfl
  · obtain ⟨x, hx, rfl⟩ := hH ha
    obtain ⟨y, hy, rfl⟩ := hH hb
    refine key ⁅(⟨x, hx⟩ : boundedDisplacementStabilizer P T (P t) s hs), ⟨y, hy⟩⁆ ?_
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

theorem isSolvable_and_pow_eq_one_of_powSupCommutator_iterate_eq_bot {G : Type*} [Group G] (p : ℕ) (j : ℕ) : ∀ H : Subgroup G, (powSupCommutator p)^[j] H = ⊥ →
    Group.IsSolvable H ∧ ∀ h ∈ H, h ^ p ^ j = 1 := by
  induction j with
  | zero =>
    rintro H (rfl : H = ⊥)
    exact ⟨inferInstance, fun h hh => by simpa using hh⟩
  | succ j ih =>
    intro H hH
    obtain ⟨h1, h2⟩ := ih (powSupCommutator p H) hH
    have hle : powSupCommutator p H ≤ H := sup_le ((Subgroup.closure_le _).2 (by
      rintro _ ⟨h, hh, rfl⟩
      exact pow_mem hh p)) (Subgroup.commutator_le.2 fun a ha b hb =>
        mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb))
    refine ⟨Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle) Group.Abelianization.of ?_,
      fun h hh => ?_⟩
    · rw [Group.Abelianization.ker_of, commutator_def, Subgroup.commutator_le]
      intro a _ b _
      exact ⟨⟨⁅(a : G), (b : G)⁆, (le_sup_right : ⁅H, H⁆ ≤ powSupCommutator p H)
        (Subgroup.commutator_mem_commutator a.2 b.2)⟩, rfl⟩
    · rw [pow_succ', pow_mul]
      exact h2 _ ((le_sup_left : _ ≤ powSupCommutator p H) (Subgroup.subset_closure ⟨h, hh, rfl⟩))

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
