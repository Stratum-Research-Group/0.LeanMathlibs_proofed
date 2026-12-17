import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HomogeneousMatroidAction

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

namespace SphericallyComplete
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_sub_le_max (a b c : F) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  simpa using IsUltrametricDist.norm_add_le_max (a - b) (b - c)

theorem norm_sub_lt_of_lt_of_lt {a b c : F} {r : ℝ} (h1 : ‖a - b‖ < r) (h2 : ‖b - c‖ < r) : ‖a - c‖ < r :=
  (norm_sub_le_max a b c).trans_lt (max_lt h1 h2)

theorem norm_eq_of_norm_sub_lt {a b : F} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) h.ne
  rw [sub_add_cancel, max_eq_right h.le] at this
  exact this

theorem norm_eq_of_norm_sub_le_mul {a b : F} {θ : ℝ} (hθ : θ < 1) (h : ‖a - b‖ ≤ θ * ‖b‖) :
    ‖a‖ = ‖b‖ := by
  by_cases hb : b = 0
  · subst hb
    simpa using h
  · refine norm_eq_of_norm_sub_lt (h.trans_lt ?_)
    have := norm_pos_iff.2 hb
    nlinarith

end SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

variable (k : Type*) {K : Type*} (F : Type*) [Field k] [Field K] [NormedField F]
  [IsUltrametricDist F] [Algebra k K] [Algebra k F]

def isometries : Subgroup (F ≃ₐ[k] F) where
  carrier := {g | ∀ x, ‖g x‖ = ‖x‖}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => by
    rw [AlgEquiv.mul_apply, ha, hb]
  inv_mem' := fun {a} ha x => by
    rw [← ha, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

def gradedTrivial : Subgroup (F ≃ₐ[k] F) where
  carrier := {g | ∀ x, x ≠ 0 → ‖g x - x‖ < ‖x‖}
  one_mem' := fun x hx => by simpa using hx
  mul_mem' := fun {a b} ha hb x hx => by
    have h1 := hb x hx
    have h2 := ha (b x) (by simpa using hx)
    rw [norm_eq_of_norm_sub_lt h1] at h2
    exact norm_sub_lt_of_lt_of_lt h2 h1
  inv_mem' := fun {a} ha x hx => by
    have h1 := ha (a⁻¹ x) (by simpa using hx)
    have h2 := norm_eq_of_norm_sub_lt h1
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h1 h2
    rw [norm_sub_rev, h2]
    exact h1

variable {k F}

omit [IsUltrametricDist F] in
@[simp] theorem isometries.norm_apply (g : isometries k F) (x : F) : ‖(g : F ≃ₐ[k] F) x‖ = ‖x‖ := g.2 x

omit [IsUltrametricDist F] in
theorem isometries.norm_map_sub (g : isometries k F) (x y : F) :
    ‖(g : F ≃ₐ[k] F) x - (g : F ≃ₐ[k] F) y‖ = ‖x - y‖ := by
  rw [← map_sub, isometries.norm_apply]

theorem gradedTrivial_le_isometries : gradedTrivial k F ≤ isometries k F := fun g hg x => by
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

theorem conj_mem_gradedTrivial {g h : F ≃ₐ[k] F} (hg : g ∈ isometries k F) (hh : h ∈ gradedTrivial k F) :
    g * h * g⁻¹ ∈ gradedTrivial k F := fun x hx => by
  have h1 := hh (g⁻¹ x) (by simpa using hx)
  have h2 : x = g (g⁻¹ x) := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [(isometries k F).inv_mem hg x, ← hg, map_sub, ← h2] at h1
  exact h1

theorem conj_inv_mem_gradedTrivial {g h : F ≃ₐ[k] F} (hg : g ∈ isometries k F) (hh : h ∈ gradedTrivial k F) :
    g⁻¹ * h * g ∈ gradedTrivial k F := by
  simpa using conj_mem_gradedTrivial ((isometries k F).inv_mem hg) hh

instance instNormalGradedTrivialSubgroupOfIsometries : ((gradedTrivial k F).subgroupOf (isometries k F)).Normal :=
  ⟨fun _ hn g => conj_mem_gradedTrivial g.2 hn⟩

def IsNear (P Q : K →ₐ[k] F) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖

omit [IsUltrametricDist F] in
theorem IsNear.refl (P : K →ₐ[k] F) : IsNear P P := ⟨0, zero_lt_one, fun f => by simp⟩

theorem IsNear.norm_eq {P Q : K →ₐ[k] F} (h : IsNear P Q) (f : K) : ‖Q f‖ = ‖P f‖ := by
  obtain ⟨θ, h1, h2⟩ := h
  exact norm_eq_of_norm_sub_le_mul h1 (h2 f)

theorem IsNear.symm {P Q : K →ₐ[k] F} (h : IsNear P Q) : IsNear Q P := by
  have h0 := h.norm_eq
  obtain ⟨θ, h1, h2⟩ := h
  exact ⟨θ, h1, fun f => by rw [norm_sub_rev, h0]; exact h2 f⟩

theorem IsNear.trans {P Q R : K →ₐ[k] F} (h : IsNear P Q) (h' : IsNear Q R) : IsNear P R := by
  have h0 := h.norm_eq
  obtain ⟨θ, h1, h2⟩ := h
  obtain ⟨θ', h1', h2'⟩ := h'
  refine ⟨max θ θ', max_lt h1 h1', fun f => (norm_sub_le_max _ (Q f) _).trans (max_le ?_ ?_)⟩
  · refine (h2' f).trans ?_
    rw [h0]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · exact (h2 f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

omit [IsUltrametricDist F] in
theorem IsNear.comp_isometry {P Q : K →ₐ[k] F} (h : IsNear P Q) (g : isometries k F) :
    IsNear (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := by
  obtain ⟨θ, h1, h2⟩ := h
  refine ⟨θ, h1, fun f => ?_⟩
  have := h2 f
  rw [← isometries.norm_map_sub g, ← isometries.norm_apply g (P f)] at this
  exact this

def nearSetoid (k K F : Type*) [Field k] [Field K] [NormedField F] [IsUltrametricDist F]
    [Algebra k K] [Algebra k F] : Setoid (K →ₐ[k] F) where
  r := IsNear
  iseqv := ⟨IsNear.refl, IsNear.symm, IsNear.trans⟩

def NearQuotient (k K F : Type*) [Field k] [Field K] [NormedField F] [IsUltrametricDist F]
    [Algebra k K] [Algebra k F] := Quotient (nearSetoid k K F)

def toNearQuotient (Q : K →ₐ[k] F) : NearQuotient k K F := Quotient.mk _ Q

instance instMulActionIsometriesNearQuotient : MulAction (isometries k F) (NearQuotient k K F) where
  smul g := Quotient.map (fun Q => ((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q)
    (fun _ _ h => IsNear.comp_isometry h g)
  one_smul := fun y => Quotient.inductionOn y fun _ => rfl
  mul_smul := fun _ _ y => Quotient.inductionOn y fun _ => rfl

theorem toNearQuotient_eq_iff {P Q : K →ₐ[k] F} : toNearQuotient P = toNearQuotient Q ↔ IsNear P Q := Quotient.eq

theorem toNearQuotient_surjective (y : NearQuotient k K F) : ∃ Q, y = toNearQuotient Q := Quotient.inductionOn y fun Q => ⟨Q, rfl⟩

@[simp] theorem smul_toNearQuotient (g : isometries k F) (Q : K →ₐ[k] F) :
    g • toNearQuotient Q = toNearQuotient (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := rfl

def HasSameLeadingTerms (P Q : K →ₐ[k] F) : Prop := ∀ f, f ≠ 0 → ‖Q f - P f‖ < ‖P f‖

omit [IsUltrametricDist F] in
theorem HasSameLeadingTerms.refl (P : K →ₐ[k] F) : HasSameLeadingTerms P P := fun f hf => by simpa using hf

theorem HasSameLeadingTerms.norm_eq {P Q : K →ₐ[k] F} (h : HasSameLeadingTerms P Q) (f : K) : ‖Q f‖ = ‖P f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  · exact norm_eq_of_norm_sub_lt (h f hf)

theorem HasSameLeadingTerms.symm {P Q : K →ₐ[k] F} (h : HasSameLeadingTerms P Q) : HasSameLeadingTerms Q P := fun f hf => by
  rw [norm_sub_rev, h.norm_eq]
  exact h f hf

theorem HasSameLeadingTerms.trans {P Q R : K →ₐ[k] F} (h : HasSameLeadingTerms P Q) (h' : HasSameLeadingTerms Q R) : HasSameLeadingTerms P R :=
  fun f hf => norm_sub_lt_of_lt_of_lt (h.norm_eq f ▸ h' f hf) (h f hf)

omit [IsUltrametricDist F] in
theorem HasSameLeadingTerms.comp_isometry {P Q : K →ₐ[k] F} (h : HasSameLeadingTerms P Q) (g : isometries k F) :
    HasSameLeadingTerms (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := by
  intro f hf
  have := h f hf
  rw [← isometries.norm_map_sub g, ← isometries.norm_apply g (P f)] at this
  exact this

omit [IsUltrametricDist F] in
theorem IsNear.hasSameLeadingTerms {P Q : K →ₐ[k] F} (h : IsNear P Q) : HasSameLeadingTerms P Q := fun f hf => by
  obtain ⟨θ, h1, h2⟩ := h
  refine (h2 f).trans_lt ?_
  have : 0 < ‖P f‖ := norm_pos_iff.2 (by simpa using hf)
  nlinarith

theorem hasSameLeadingTerms_comp_of_mem_gradedTrivial (P : K →ₐ[k] F) {g : F ≃ₐ[k] F}
    (hg : g ∈ gradedTrivial k F) : HasSameLeadingTerms P ((g : F →ₐ[k] F).comp P) :=
  fun f hf => hg (P f) (by simpa using hf)

def gradedClasses (P : K →ₐ[k] F) : Set (NearQuotient k K F) := {y | ∃ Q, HasSameLeadingTerms P Q ∧ y = toNearQuotient Q}

def gradedStabilizer (P : K →ₐ[k] F) : Subgroup (isometries k F) where
  carrier := {g | HasSameLeadingTerms P (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P)}
  one_mem' := HasSameLeadingTerms.refl P
  mul_mem' := fun {a _} ha hb => HasSameLeadingTerms.trans ha (HasSameLeadingTerms.comp_isometry hb a)
  inv_mem' := fun {a} ha => by
    have h := (HasSameLeadingTerms.comp_isometry ha a⁻¹).symm
    have e : (((a⁻¹ : isometries k F) : F ≃ₐ[k] F) : F →ₐ[k] F).comp
        (((a : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) = P := by
      ext f
      exact (a : F ≃ₐ[k] F).symm_apply_apply (P f)
    rw [e] at h
    exact h

theorem mem_gradedStabilizer {P : K →ₐ[k] F} {g : isometries k F} :
    g ∈ gradedStabilizer P ↔ HasSameLeadingTerms P (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) := Iff.rfl

theorem mem_gradedStabilizer_of_mem_gradedTrivial (P : K →ₐ[k] F) {g : isometries k F} (hg : (g : F ≃ₐ[k] F) ∈ gradedTrivial k F) :
    g ∈ gradedStabilizer P := hasSameLeadingTerms_comp_of_mem_gradedTrivial P hg

theorem toNearQuotient_mem_gradedClasses (P : K →ₐ[k] F) : toNearQuotient P ∈ gradedClasses P := ⟨P, HasSameLeadingTerms.refl P, rfl⟩

theorem toNearQuotient_mem_gradedClasses_iff {P Q : K →ₐ[k] F} : toNearQuotient Q ∈ gradedClasses P ↔ HasSameLeadingTerms P Q :=
  ⟨fun ⟨_, h, e⟩ => h.trans (toNearQuotient_eq_iff.1 e).symm.hasSameLeadingTerms, fun h => ⟨Q, h, rfl⟩⟩

theorem smul_mem_gradedClasses {P : K →ₐ[k] F} {g : isometries k F} (hg : g ∈ gradedStabilizer P) {y : NearQuotient k K F}
    (hy : y ∈ gradedClasses P) : g • y ∈ gradedClasses P := by
  obtain ⟨Q, h, rfl⟩ := hy
  exact ⟨_, HasSameLeadingTerms.trans hg (h.comp_isometry g), rfl⟩

instance instMulActionGradedStabilizerGradedClasses (P : K →ₐ[k] F) :
    MulAction (gradedStabilizer P) (gradedClasses P) where
  smul g y := ⟨(g : isometries k F) • (y : NearQuotient k K F), smul_mem_gradedClasses g.2 y.2⟩
  one_smul := fun y => Subtype.ext (one_smul (isometries k F) (y : NearQuotient k K F))
  mul_smul := fun a b y => Subtype.ext (mul_smul (a : isometries k F) (b : isometries k F) (y : NearQuotient k K F))

@[simp] theorem gradedClasses.coe_smul {P : K →ₐ[k] F} (g : gradedStabilizer P) (y : gradedClasses P) :
    ((g • y : gradedClasses P) : NearQuotient k K F) = (g : isometries k F) • (y : NearQuotient k K F) := rfl

def equivariantPerms (P : K →ₐ[k] F) : Subgroup (Equiv.Perm (gradedClasses P)) where
  carrier := {γ | ∀ g : gradedStabilizer P, ((g : isometries k F) : F ≃ₐ[k] F) ∈ gradedTrivial k F → ∀ y, γ (g • y) = g • γ y}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun {a b} ha hb g hg y => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb g hg, ha g hg]
  inv_mem' := fun {a} ha g hg y => by
    apply a.injective
    rw [ha g hg]
    simp

theorem conj_mem_equivariantPerms {P : K →ₐ[k] F} (g : gradedStabilizer P) {γ : Equiv.Perm (gradedClasses P)} (hγ : γ ∈ equivariantPerms P) :
    MulAction.toPerm g * γ * (MulAction.toPerm g)⁻¹ ∈ equivariantPerms P := fun h hh y => by
  have h1 := hγ (g⁻¹ * h * g) (conj_inv_mem_gradedTrivial (g : isometries k F).2 hh) (g⁻¹ • y)
  change g • γ (g⁻¹ • h • y) = h • g • γ (g⁻¹ • y)
  rw [mul_smul, mul_smul, smul_inv_smul] at h1
  rw [h1, mul_smul, mul_smul, smul_inv_smul]

instance instMulDistribMulActionGradedStabilizerEquivariantPerms
    (P : K →ₐ[k] F) : MulDistribMulAction (gradedStabilizer P) (equivariantPerms P) where
  smul g γ := ⟨MulAction.toPerm g * (γ : Equiv.Perm (gradedClasses P)) * (MulAction.toPerm g)⁻¹,
    conj_mem_equivariantPerms g γ.2⟩
  one_smul := fun γ => Subtype.ext (Equiv.ext fun y => by
    change (1 : gradedStabilizer P) • (γ : Equiv.Perm (gradedClasses P)) ((1 : gradedStabilizer P)⁻¹ • y) = _
    simp)
  mul_smul := fun a b γ => Subtype.ext (Equiv.ext fun y => by
    change (a * b) • (γ : Equiv.Perm (gradedClasses P)) ((a * b)⁻¹ • y) =
      a • b • (γ : Equiv.Perm (gradedClasses P)) (b⁻¹ • a⁻¹ • y)
    rw [mul_inv_rev, mul_smul, mul_smul])
  smul_mul := fun g a b => Subtype.ext (by
    change MulAction.toPerm g * ((a : Equiv.Perm (gradedClasses P)) * (b : Equiv.Perm (gradedClasses P))) * (MulAction.toPerm g)⁻¹ =
      MulAction.toPerm g * (a : Equiv.Perm (gradedClasses P)) * (MulAction.toPerm g)⁻¹ *
        (MulAction.toPerm g * (b : Equiv.Perm (gradedClasses P)) * (MulAction.toPerm g)⁻¹)
    group)
  smul_one := fun g => Subtype.ext (by
    change MulAction.toPerm g * (1 : Equiv.Perm (gradedClasses P)) * (MulAction.toPerm g)⁻¹ = 1
    group)

theorem equivariantPerms.coe_smul {P : K →ₐ[k] F} (g : gradedStabilizer P) (γ : equivariantPerms P) :
    ((g • γ : equivariantPerms P) : Equiv.Perm (gradedClasses P)) =
      MulAction.toPerm g * (γ : Equiv.Perm (gradedClasses P)) * (MulAction.toPerm g)⁻¹ := rfl

theorem equivariantPerms.smul_apply {P : K →ₐ[k] F} (g : gradedStabilizer P) (γ : equivariantPerms P) (y : gradedClasses P) :
    ((g • γ : equivariantPerms P) : Equiv.Perm (gradedClasses P)) y = g • (γ : Equiv.Perm (gradedClasses P)) (g⁻¹ • y) := rfl

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
