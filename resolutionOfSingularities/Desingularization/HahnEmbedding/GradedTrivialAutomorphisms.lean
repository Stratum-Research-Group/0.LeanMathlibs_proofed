import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry

open Set

namespace Desingularization.AbsorbingWords

namespace HahnSeriesApproximation
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_sub_le_max_norm_sub (a b c : F) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  simpa using IsUltrametricDist.norm_add_le_max (a - b) (b - c)

theorem norm_sub_lt_of_lt_of_lt {a b c : F} {r : ℝ} (h1 : ‖a - b‖ < r) (h2 : ‖b - c‖ < r) : ‖a - c‖ < r :=
  (norm_sub_le_max_norm_sub a b c).trans_lt (max_lt h1 h2)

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

end HahnSeriesApproximation
open Desingularization.AbsorbingWords.HahnSeriesApproximation

variable (k : Type*) {K : Type*} (F : Type*) [Field k] [Field K] [NormedField F]
  [IsUltrametricDist F] [Algebra k K] [Algebra k F]

def isometricAut : Subgroup (F ≃ₐ[k] F) where
  carrier := {g | ∀ x, ‖g x‖ = ‖x‖}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => by
    rw [AlgEquiv.mul_apply, ha, hb]
  inv_mem' := fun {a} ha x => by
    rw [← ha, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

def grTrivialAut : Subgroup (F ≃ₐ[k] F) where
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
@[simp] theorem isometricAut.norm_apply (g : isometricAut k F) (x : F) : ‖(g : F ≃ₐ[k] F) x‖ = ‖x‖ := g.2 x

omit [IsUltrametricDist F] in
theorem isometricAut.norm_apply_sub_apply (g : isometricAut k F) (x y : F) :
    ‖(g : F ≃ₐ[k] F) x - (g : F ≃ₐ[k] F) y‖ = ‖x - y‖ := by
  rw [← map_sub, isometricAut.norm_apply]

theorem grTrivialAut_le_isometricAut : grTrivialAut k F ≤ isometricAut k F := fun g hg x => by
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

theorem conj_mem_grTrivialAut {g h : F ≃ₐ[k] F} (hg : g ∈ isometricAut k F) (hh : h ∈ grTrivialAut k F) :
    g * h * g⁻¹ ∈ grTrivialAut k F := fun x hx => by
  have h1 := hh (g⁻¹ x) (by simpa using hx)
  have h2 : x = g (g⁻¹ x) := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [(isometricAut k F).inv_mem hg x, ← hg, map_sub, ← h2] at h1
  exact h1

theorem inv_mul_mul_mem_grTrivialAut {g h : F ≃ₐ[k] F} (hg : g ∈ isometricAut k F) (hh : h ∈ grTrivialAut k F) :
    g⁻¹ * h * g ∈ grTrivialAut k F := by
  simpa using conj_mem_grTrivialAut ((isometricAut k F).inv_mem hg) hh

instance instNormalGradedTrivialAut : ((grTrivialAut k F).subgroupOf (isometricAut k F)).Normal :=
  ⟨fun _ hn g => conj_mem_grTrivialAut g.2 hn⟩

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
  refine ⟨max θ θ', max_lt h1 h1', fun f => (norm_sub_le_max_norm_sub _ (Q f) _).trans (max_le ?_ ?_)⟩
  · refine (h2' f).trans ?_
    rw [h0]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · exact (h2 f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

omit [IsUltrametricDist F] in
theorem IsNear.comp {P Q : K →ₐ[k] F} (h : IsNear P Q) (g : isometricAut k F) :
    IsNear (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := by
  obtain ⟨θ, h1, h2⟩ := h
  refine ⟨θ, h1, fun f => ?_⟩
  have := h2 f
  rw [← isometricAut.norm_apply_sub_apply g, ← isometricAut.norm_apply g (P f)] at this
  exact this

def nearSetoid (k K F : Type*) [Field k] [Field K] [NormedField F] [IsUltrametricDist F]
    [Algebra k K] [Algebra k F] : Setoid (K →ₐ[k] F) where
  r := IsNear
  iseqv := ⟨IsNear.refl, IsNear.symm, IsNear.trans⟩

def EmbeddingClass (k K F : Type*) [Field k] [Field K] [NormedField F] [IsUltrametricDist F]
    [Algebra k K] [Algebra k F] := Quotient (nearSetoid k K F)

def embeddingClass (Q : K →ₐ[k] F) : EmbeddingClass k K F := Quotient.mk _ Q

instance instMulActionIsometricAutEmbeddingClass : MulAction (isometricAut k F) (EmbeddingClass k K F) where
  smul g := Quotient.map (fun Q => ((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q)
    (fun _ _ h => IsNear.comp h g)
  one_smul := fun y => Quotient.inductionOn y fun _ => rfl
  mul_smul := fun _ _ y => Quotient.inductionOn y fun _ => rfl

theorem embeddingClass_eq_iff {P Q : K →ₐ[k] F} : embeddingClass P = embeddingClass Q ↔ IsNear P Q := Quotient.eq

theorem embeddingClass_surjective (y : EmbeddingClass k K F) : ∃ Q, y = embeddingClass Q := Quotient.inductionOn y fun Q => ⟨Q, rfl⟩

@[simp] theorem smul_embeddingClass (g : isometricAut k F) (Q : K →ₐ[k] F) :
    g • embeddingClass Q = embeddingClass (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := rfl

def SameGraded (P Q : K →ₐ[k] F) : Prop := ∀ f, f ≠ 0 → ‖Q f - P f‖ < ‖P f‖

omit [IsUltrametricDist F] in
theorem SameGraded.refl (P : K →ₐ[k] F) : SameGraded P P := fun f hf => by simpa using hf

theorem SameGraded.norm_eq {P Q : K →ₐ[k] F} (h : SameGraded P Q) (f : K) : ‖Q f‖ = ‖P f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  · exact norm_eq_of_norm_sub_lt (h f hf)

theorem SameGraded.symm {P Q : K →ₐ[k] F} (h : SameGraded P Q) : SameGraded Q P := fun f hf => by
  rw [norm_sub_rev, h.norm_eq]
  exact h f hf

theorem SameGraded.trans {P Q R : K →ₐ[k] F} (h : SameGraded P Q) (h' : SameGraded Q R) : SameGraded P R :=
  fun f hf => norm_sub_lt_of_lt_of_lt (h.norm_eq f ▸ h' f hf) (h f hf)

omit [IsUltrametricDist F] in
theorem SameGraded.comp {P Q : K →ₐ[k] F} (h : SameGraded P Q) (g : isometricAut k F) :
    SameGraded (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := by
  intro f hf
  have := h f hf
  rw [← isometricAut.norm_apply_sub_apply g, ← isometricAut.norm_apply g (P f)] at this
  exact this

omit [IsUltrametricDist F] in
theorem IsNear.sameGraded {P Q : K →ₐ[k] F} (h : IsNear P Q) : SameGraded P Q := fun f hf => by
  obtain ⟨θ, h1, h2⟩ := h
  refine (h2 f).trans_lt ?_
  have : 0 < ‖P f‖ := norm_pos_iff.2 (by simpa using hf)
  nlinarith

theorem sameGraded_comp_of_mem_grTrivialAut (P : K →ₐ[k] F) {g : F ≃ₐ[k] F}
    (hg : g ∈ grTrivialAut k F) : SameGraded P ((g : F →ₐ[k] F).comp P) :=
  fun f hf => hg (P f) (by simpa using hf)

def sameGradedClasses (P : K →ₐ[k] F) : Set (EmbeddingClass k K F) := {y | ∃ Q, SameGraded P Q ∧ y = embeddingClass Q}

def isometricAutStabilizer (P : K →ₐ[k] F) : Subgroup (isometricAut k F) where
  carrier := {g | SameGraded P (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P)}
  one_mem' := SameGraded.refl P
  mul_mem' := fun {a _} ha hb => SameGraded.trans ha (SameGraded.comp hb a)
  inv_mem' := fun {a} ha => by
    have h := (SameGraded.comp ha a⁻¹).symm
    have e : (((a⁻¹ : isometricAut k F) : F ≃ₐ[k] F) : F →ₐ[k] F).comp
        (((a : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) = P := by
      ext f
      exact (a : F ≃ₐ[k] F).symm_apply_apply (P f)
    rw [e] at h
    exact h

theorem mem_isometricAutStabilizer {P : K →ₐ[k] F} {g : isometricAut k F} :
    g ∈ isometricAutStabilizer P ↔ SameGraded P (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) := Iff.rfl

theorem mem_isometricAutStabilizer_of_mem_grTrivialAut (P : K →ₐ[k] F) {g : isometricAut k F} (hg : (g : F ≃ₐ[k] F) ∈ grTrivialAut k F) :
    g ∈ isometricAutStabilizer P := sameGraded_comp_of_mem_grTrivialAut P hg

theorem embeddingClass_mem_sameGradedClasses (P : K →ₐ[k] F) : embeddingClass P ∈ sameGradedClasses P := ⟨P, SameGraded.refl P, rfl⟩

theorem embeddingClass_mem_sameGradedClasses_iff {P Q : K →ₐ[k] F} : embeddingClass Q ∈ sameGradedClasses P ↔ SameGraded P Q :=
  ⟨fun ⟨_, h, e⟩ => h.trans (embeddingClass_eq_iff.1 e).symm.sameGraded, fun h => ⟨Q, h, rfl⟩⟩

theorem smul_mem_sameGradedClasses {P : K →ₐ[k] F} {g : isometricAut k F} (hg : g ∈ isometricAutStabilizer P) {y : EmbeddingClass k K F}
    (hy : y ∈ sameGradedClasses P) : g • y ∈ sameGradedClasses P := by
  obtain ⟨Q, h, rfl⟩ := hy
  exact ⟨_, SameGraded.trans hg (h.comp g), rfl⟩

instance instMulActionSubtypeAlgEquivMemSubgroupIsoIsoPElemClZb (P : K →ₐ[k] F) :
    MulAction (isometricAutStabilizer P) (sameGradedClasses P) where
  smul g y := ⟨(g : isometricAut k F) • (y : EmbeddingClass k K F), smul_mem_sameGradedClasses g.2 y.2⟩
  one_smul := fun y => Subtype.ext (one_smul (isometricAut k F) (y : EmbeddingClass k K F))
  mul_smul := fun a b y => Subtype.ext (mul_smul (a : isometricAut k F) (b : isometricAut k F) (y : EmbeddingClass k K F))

@[simp] theorem sameGradedClasses.coe_smul {P : K →ₐ[k] F} (g : isometricAutStabilizer P) (y : sameGradedClasses P) :
    ((g • y : sameGradedClasses P) : EmbeddingClass k K F) = (g : isometricAut k F) • (y : EmbeddingClass k K F) := rfl

def equivariantPerm (P : K →ₐ[k] F) : Subgroup (Equiv.Perm (sameGradedClasses P)) where
  carrier := {γ | ∀ g : isometricAutStabilizer P, ((g : isometricAut k F) : F ≃ₐ[k] F) ∈ grTrivialAut k F → ∀ y, γ (g • y) = g • γ y}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun {a b} ha hb g hg y => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb g hg, ha g hg]
  inv_mem' := fun {a} ha g hg y => by
    apply a.injective
    rw [ha g hg]
    simp

theorem conj_mem_equivariantPerm {P : K →ₐ[k] F} (g : isometricAutStabilizer P) {γ : Equiv.Perm (sameGradedClasses P)} (hγ : γ ∈ equivariantPerm P) :
    MulAction.toPerm g * γ * (MulAction.toPerm g)⁻¹ ∈ equivariantPerm P := fun h hh y => by
  have h1 := hγ (g⁻¹ * h * g) (inv_mul_mul_mem_grTrivialAut (g : isometricAut k F).2 hh) (g⁻¹ • y)
  change g • γ (g⁻¹ • h • y) = h • g • γ (g⁻¹ • y)
  rw [mul_smul, mul_smul, smul_inv_smul] at h1
  rw [h1, mul_smul, mul_smul, smul_inv_smul]

instance instMulDistribMulActionSubtypeAlgEquivMemSubgroupIsoIsoPPermElemClZbNN
    (P : K →ₐ[k] F) : MulDistribMulAction (isometricAutStabilizer P) (equivariantPerm P) where
  smul g γ := ⟨MulAction.toPerm g * (γ : Equiv.Perm (sameGradedClasses P)) * (MulAction.toPerm g)⁻¹,
    conj_mem_equivariantPerm g γ.2⟩
  one_smul := fun γ => Subtype.ext (Equiv.ext fun y => by
    change (1 : isometricAutStabilizer P) • (γ : Equiv.Perm (sameGradedClasses P)) ((1 : isometricAutStabilizer P)⁻¹ • y) = _
    simp)
  mul_smul := fun a b γ => Subtype.ext (Equiv.ext fun y => by
    change (a * b) • (γ : Equiv.Perm (sameGradedClasses P)) ((a * b)⁻¹ • y) =
      a • b • (γ : Equiv.Perm (sameGradedClasses P)) (b⁻¹ • a⁻¹ • y)
    rw [mul_inv_rev, mul_smul, mul_smul])
  smul_mul := fun g a b => Subtype.ext (by
    change MulAction.toPerm g * ((a : Equiv.Perm (sameGradedClasses P)) * (b : Equiv.Perm (sameGradedClasses P))) * (MulAction.toPerm g)⁻¹ =
      MulAction.toPerm g * (a : Equiv.Perm (sameGradedClasses P)) * (MulAction.toPerm g)⁻¹ *
        (MulAction.toPerm g * (b : Equiv.Perm (sameGradedClasses P)) * (MulAction.toPerm g)⁻¹)
    group)
  smul_one := fun g => Subtype.ext (by
    change MulAction.toPerm g * (1 : Equiv.Perm (sameGradedClasses P)) * (MulAction.toPerm g)⁻¹ = 1
    group)

theorem equivariantPerm.coe_smul {P : K →ₐ[k] F} (g : isometricAutStabilizer P) (γ : equivariantPerm P) :
    ((g • γ : equivariantPerm P) : Equiv.Perm (sameGradedClasses P)) =
      MulAction.toPerm g * (γ : Equiv.Perm (sameGradedClasses P)) * (MulAction.toPerm g)⁻¹ := rfl

theorem equivariantPerm.smul_apply {P : K →ₐ[k] F} (g : isometricAutStabilizer P) (γ : equivariantPerm P) (y : sameGradedClasses P) :
    ((g • γ : equivariantPerm P) : Equiv.Perm (sameGradedClasses P)) y = g • (γ : Equiv.Perm (sameGradedClasses P)) (g⁻¹ • y) := rfl

end Desingularization.AbsorbingWords
