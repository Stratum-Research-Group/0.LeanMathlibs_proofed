import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
open Set

namespace Desingularization.SemistableReduction.RegularModels.GeometricFields

namespace SphericallyComplete
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_sub_le_max (a b c : F) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  simpa using IsUltrametricDist.norm_add_le_max (a - b) (b - c)

theorem norm_sub_lt {a b c : F} {r : ℝ} (h1 : ‖a - b‖ < r) (h2 : ‖b - c‖ < r) : ‖a - c‖ < r :=
  (norm_sub_le_max a b c).trans_lt (max_lt h1 h2)

theorem norm_eq_of_sub_lt {a b : F} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) h.ne
  rw [sub_add_cancel, max_eq_right h.le] at this
  exact this

theorem norm_eq_of_sub_le {a b : F} {θ : ℝ} (hθ : θ < 1) (h : ‖a - b‖ ≤ θ * ‖b‖) :
    ‖a‖ = ‖b‖ := by
  by_cases hb : b = 0
  · subst hb
    simpa using h
  · refine norm_eq_of_sub_lt (h.trans_lt ?_)
    have := norm_pos_iff.2 hb
    nlinarith

end SphericallyComplete
open Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete

variable (k : Type*) {K : Type*} (F : Type*) [Field k] [Field K] [NormedField F]
  [IsUltrametricDist F] [Algebra k K] [Algebra k F]

def IsIsometric : Subgroup (F ≃ₐ[k] F) where
  carrier := {g | ∀ x, ‖g x‖ = ‖x‖}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => by
    rw [AlgEquiv.mul_apply, ha, hb]
  inv_mem' := fun {a} ha x => by
    rw [← ha, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

def fixingSubgroup : Subgroup (F ≃ₐ[k] F) where
  carrier := {g | ∀ x, x ≠ 0 → ‖g x - x‖ < ‖x‖}
  one_mem' := fun x hx => by simpa using hx
  mul_mem' := fun {a b} ha hb x hx => by
    have h1 := hb x hx
    have h2 := ha (b x) (by simpa using hx)
    rw [norm_eq_of_sub_lt h1] at h2
    exact norm_sub_lt h2 h1
  inv_mem' := fun {a} ha x hx => by
    have h1 := ha (a⁻¹ x) (by simpa using hx)
    have h2 := norm_eq_of_sub_lt h1
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h1 h2
    rw [norm_sub_rev, h2]
    exact h1

variable {k F}

omit [IsUltrametricDist F] in
@[simp] theorem IsIsometric.norm_apply (g : IsIsometric k F) (x : F) : ‖(g : F ≃ₐ[k] F) x‖ = ‖x‖ := g.2 x

omit [IsUltrametricDist F] in
theorem IsIsometric.norm_sub (g : IsIsometric k F) (x y : F) :
    ‖(g : F ≃ₐ[k] F) x - (g : F ≃ₐ[k] F) y‖ = ‖x - y‖ := by
  rw [← map_sub, IsIsometric.norm_apply]

theorem conj_mem_subgroup {g h : F ≃ₐ[k] F} (hg : g ∈ IsIsometric k F) (hh : h ∈ fixingSubgroup k F) :
    g * h * g⁻¹ ∈ fixingSubgroup k F := fun x hx => by
  have h1 := hh (g⁻¹ x) (by simpa using hx)
  have h2 : x = g (g⁻¹ x) := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [(IsIsometric k F).inv_mem hg x, ← hg, map_sub, ← h2] at h1
  exact h1

theorem inv_conj_mem_subgroup {g h : F ≃ₐ[k] F} (hg : g ∈ IsIsometric k F) (hh : h ∈ fixingSubgroup k F) :
    g⁻¹ * h * g ∈ fixingSubgroup k F := by
  simpa using conj_mem_subgroup ((IsIsometric k F).inv_mem hg) hh

instance instNormalFixingSubgroup : ((fixingSubgroup k F).subgroupOf (IsIsometric k F)).Normal :=
  ⟨fun _ hn g => conj_mem_subgroup g.2 hn⟩

def AreClose (P Q : K →ₐ[k] F) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖

omit [IsUltrametricDist F] in
theorem AreClose.refl (P : K →ₐ[k] F) : AreClose P P := ⟨0, zero_lt_one, fun f => by simp⟩

theorem AreClose.norm_eq {P Q : K →ₐ[k] F} (h : AreClose P Q) (f : K) : ‖Q f‖ = ‖P f‖ := by
  obtain ⟨θ, h1, h2⟩ := h
  exact norm_eq_of_sub_le h1 (h2 f)

theorem AreClose.symm {P Q : K →ₐ[k] F} (h : AreClose P Q) : AreClose Q P := by
  have h0 := h.norm_eq
  obtain ⟨θ, h1, h2⟩ := h
  exact ⟨θ, h1, fun f => by rw [norm_sub_rev, h0]; exact h2 f⟩

theorem AreClose.trans {P Q R : K →ₐ[k] F} (h : AreClose P Q) (h' : AreClose Q R) : AreClose P R := by
  have h0 := h.norm_eq
  obtain ⟨θ, h1, h2⟩ := h
  obtain ⟨θ', h1', h2'⟩ := h'
  refine ⟨max θ θ', max_lt h1 h1', fun f => (norm_sub_le_max _ (Q f) _).trans (max_le ?_ ?_)⟩
  · refine (h2' f).trans ?_
    rw [h0]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · exact (h2 f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

omit [IsUltrametricDist F] in
theorem AreClose.comp {P Q : K →ₐ[k] F} (h : AreClose P Q) (g : IsIsometric k F) :
    AreClose (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := by
  obtain ⟨θ, h1, h2⟩ := h
  refine ⟨θ, h1, fun f => ?_⟩
  have := h2 f
  rw [← IsIsometric.norm_sub g, ← IsIsometric.norm_apply g (P f)] at this
  exact this

def closenessSetoid (k K F : Type*) [Field k] [Field K] [NormedField F] [IsUltrametricDist F]
    [Algebra k K] [Algebra k F] : Setoid (K →ₐ[k] F) where
  r := AreClose
  iseqv := ⟨AreClose.refl, AreClose.symm, AreClose.trans⟩

def Closure (k K F : Type*) [Field k] [Field K] [NormedField F] [IsUltrametricDist F]
    [Algebra k K] [Algebra k F] := Quotient (closenessSetoid k K F)

def closure (Q : K →ₐ[k] F) : Closure k K F := Quotient.mk _ Q

instance instMulActionIsIsometricClosure : MulAction (IsIsometric k F) (Closure k K F) where
  smul g := Quotient.map (fun Q => ((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q)
    (fun _ _ h => AreClose.comp h g)
  one_smul := fun y => Quotient.inductionOn y fun _ => rfl
  mul_smul := fun _ _ y => Quotient.inductionOn y fun _ => rfl

@[simp] theorem smul_mk (g : IsIsometric k F) (Q : K →ₐ[k] F) :
    g • closure Q = closure (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := rfl

def HasSameGradedImage (P Q : K →ₐ[k] F) : Prop := ∀ f, f ≠ 0 → ‖Q f - P f‖ < ‖P f‖

omit [IsUltrametricDist F] in
theorem HasSameGradedImage.refl (P : K →ₐ[k] F) : HasSameGradedImage P P := fun f hf => by simpa using hf

theorem HasSameGradedImage.norm_eq {P Q : K →ₐ[k] F} (h : HasSameGradedImage P Q) (f : K) : ‖Q f‖ = ‖P f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  · exact norm_eq_of_sub_lt (h f hf)

theorem HasSameGradedImage.symm {P Q : K →ₐ[k] F} (h : HasSameGradedImage P Q) : HasSameGradedImage Q P := fun f hf => by
  rw [norm_sub_rev, h.norm_eq]
  exact h f hf

theorem HasSameGradedImage.trans {P Q R : K →ₐ[k] F} (h : HasSameGradedImage P Q) (h' : HasSameGradedImage Q R) : HasSameGradedImage P R :=
  fun f hf => norm_sub_lt (h.norm_eq f ▸ h' f hf) (h f hf)

omit [IsUltrametricDist F] in
theorem HasSameGradedImage.comp {P Q : K →ₐ[k] F} (h : HasSameGradedImage P Q) (g : IsIsometric k F) :
    HasSameGradedImage (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp Q) := by
  intro f hf
  have := h f hf
  rw [← IsIsometric.norm_sub g, ← IsIsometric.norm_apply g (P f)] at this
  exact this

def IntegerRing (P : K →ₐ[k] F) : Set (Closure k K F) := {y | ∃ Q, HasSameGradedImage P Q ∧ y = closure Q}

def IsIsometricPolynomial (P : K →ₐ[k] F) : Subgroup (IsIsometric k F) where
  carrier := {g | HasSameGradedImage P (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P)}
  one_mem' := HasSameGradedImage.refl P
  mul_mem' := fun {a _} ha hb => HasSameGradedImage.trans ha (HasSameGradedImage.comp hb a)
  inv_mem' := fun {a} ha => by
    have h := (HasSameGradedImage.comp ha a⁻¹).symm
    have e : (((a⁻¹ : IsIsometric k F) : F ≃ₐ[k] F) : F →ₐ[k] F).comp
        (((a : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) = P := by
      ext f
      exact (a : F ≃ₐ[k] F).symm_apply_apply (P f)
    rw [e] at h
    exact h

theorem mem_isometrySubgroup {P : K →ₐ[k] F} {g : IsIsometric k F} :
    g ∈ IsIsometricPolynomial P ↔ HasSameGradedImage P (((g : F ≃ₐ[k] F) : F →ₐ[k] F).comp P) := Iff.rfl

theorem smul_mem {P : K →ₐ[k] F} {g : IsIsometric k F} (hg : g ∈ IsIsometricPolynomial P) {y : Closure k K F}
    (hy : y ∈ IntegerRing P) : g • y ∈ IntegerRing P := by
  obtain ⟨Q, h, rfl⟩ := hy
  exact ⟨_, HasSameGradedImage.trans hg (h.comp g), rfl⟩

instance instMulActionIsIsometricPolynomialIntegerRing (P : K →ₐ[k] F) :
    MulAction (IsIsometricPolynomial P) (IntegerRing P) where
  smul g y := ⟨(g : IsIsometric k F) • (y : Closure k K F), smul_mem g.2 y.2⟩
  one_smul := fun y => Subtype.ext (one_smul (IsIsometric k F) (y : Closure k K F))
  mul_smul := fun a b y => Subtype.ext (mul_smul (a : IsIsometric k F) (b : IsIsometric k F) (y : Closure k K F))

@[simp] theorem IntegerRing.coe_smul {P : K →ₐ[k] F} (g : IsIsometricPolynomial P) (y : IntegerRing P) :
    ((g • y : IntegerRing P) : Closure k K F) = (g : IsIsometric k F) • (y : Closure k K F) := rfl

def NonnegativeValues (P : K →ₐ[k] F) : Subgroup (Equiv.Perm (IntegerRing P)) where
  carrier := {γ | ∀ g : IsIsometricPolynomial P, ((g : IsIsometric k F) : F ≃ₐ[k] F) ∈ fixingSubgroup k F → ∀ y, γ (g • y) = g • γ y}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun {a b} ha hb g hg y => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb g hg, ha g hg]
  inv_mem' := fun {a} ha g hg y => by
    apply a.injective
    rw [ha g hg]
    simp

theorem conj_mem_normalSubgroup {P : K →ₐ[k] F} (g : IsIsometricPolynomial P) {γ : Equiv.Perm (IntegerRing P)} (hγ : γ ∈ NonnegativeValues P) :
    MulAction.toPerm g * γ * (MulAction.toPerm g)⁻¹ ∈ NonnegativeValues P := fun h hh y => by
  have h1 := hγ (g⁻¹ * h * g) (inv_conj_mem_subgroup (g : IsIsometric k F).2 hh) (g⁻¹ • y)
  change g • γ (g⁻¹ • h • y) = h • g • γ (g⁻¹ • y)
  rw [mul_smul, mul_smul, smul_inv_smul] at h1
  rw [h1, mul_smul, mul_smul, smul_inv_smul]

instance instMulDistribMulActionIsIsometricPolynomialNonnegativeValues
    (P : K →ₐ[k] F) : MulDistribMulAction (IsIsometricPolynomial P) (NonnegativeValues P) where
  smul g γ := ⟨MulAction.toPerm g * (γ : Equiv.Perm (IntegerRing P)) * (MulAction.toPerm g)⁻¹,
    conj_mem_normalSubgroup g γ.2⟩
  one_smul := fun γ => Subtype.ext (Equiv.ext fun y => by
    change (1 : IsIsometricPolynomial P) • (γ : Equiv.Perm (IntegerRing P)) ((1 : IsIsometricPolynomial P)⁻¹ • y) = _
    simp)
  mul_smul := fun a b γ => Subtype.ext (Equiv.ext fun y => by
    change (a * b) • (γ : Equiv.Perm (IntegerRing P)) ((a * b)⁻¹ • y) =
      a • b • (γ : Equiv.Perm (IntegerRing P)) (b⁻¹ • a⁻¹ • y)
    rw [mul_inv_rev, mul_smul, mul_smul])
  smul_mul := fun g a b => Subtype.ext (by
    change MulAction.toPerm g * ((a : Equiv.Perm (IntegerRing P)) * (b : Equiv.Perm (IntegerRing P))) * (MulAction.toPerm g)⁻¹ =
      MulAction.toPerm g * (a : Equiv.Perm (IntegerRing P)) * (MulAction.toPerm g)⁻¹ *
        (MulAction.toPerm g * (b : Equiv.Perm (IntegerRing P)) * (MulAction.toPerm g)⁻¹)
    group)
  smul_one := fun g => Subtype.ext (by
    change MulAction.toPerm g * (1 : Equiv.Perm (IntegerRing P)) * (MulAction.toPerm g)⁻¹ = 1
    group)

theorem NonnegativeValues.coe_smul {P : K →ₐ[k] F} (g : IsIsometricPolynomial P) (γ : NonnegativeValues P) :
    ((g • γ : NonnegativeValues P) : Equiv.Perm (IntegerRing P)) =
      MulAction.toPerm g * (γ : Equiv.Perm (IntegerRing P)) * (MulAction.toPerm g)⁻¹ := rfl

theorem NonnegativeValues.smul_apply {P : K →ₐ[k] F} (g : IsIsometricPolynomial P) (γ : NonnegativeValues P) (y : IntegerRing P) :
    ((g • γ : NonnegativeValues P) : Equiv.Perm (IntegerRing P)) y = g • (γ : Equiv.Perm (IntegerRing P)) (g⁻¹ • y) := rfl

end Desingularization.SemistableReduction.RegularModels.GeometricFields
