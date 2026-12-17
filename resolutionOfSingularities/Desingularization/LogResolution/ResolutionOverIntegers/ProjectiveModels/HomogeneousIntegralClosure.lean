import Mathlib

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜] (S : Subalgebra R B)

def integralHomogeneousComponent (n : ℕ) : Submodule R B where
  carrier := {b | b ∈ 𝒜 n ∧ IsIntegral S b}
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨zero_mem _, isIntegral_zero⟩
  smul_mem' := fun r _ hb => ⟨Submodule.smul_mem _ r hb.1, hb.2.smul r⟩

variable {𝒜 S}

theorem one_mem_integralHomogeneousComponent : (1 : B) ∈ integralHomogeneousComponent 𝒜 S 0 := ⟨SetLike.GradedOne.one_mem, isIntegral_one⟩

theorem mul_mem_integralHomogeneousComponent {i j : ℕ} {a b : B} (ha : a ∈ integralHomogeneousComponent 𝒜 S i) (hb : b ∈ integralHomogeneousComponent 𝒜 S j) :
    a * b ∈ integralHomogeneousComponent 𝒜 S (i + j) := ⟨SetLike.GradedMul.mul_mem ha.1 hb.1, ha.2.mul hb.2⟩

instance instGradedMonoidNatSubmoduleH : SetLike.GradedMonoid (integralHomogeneousComponent 𝒜 S) where
  one_mem := one_mem_integralHomogeneousComponent
  mul_mem := fun _ _ _ _ ha hb => mul_mem_integralHomogeneousComponent ha hb

theorem mul_mem_iSup_integralHomogeneousComponent {x y : B} (hx : x ∈ ⨆ n, integralHomogeneousComponent 𝒜 S n) (hy : y ∈ ⨆ n, integralHomogeneousComponent 𝒜 S n) :
    x * y ∈ ⨆ n, integralHomogeneousComponent 𝒜 S n := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ n, integralHomogeneousComponent 𝒜 S n) hx ?_ ?_ ?_
  · intro i x hx
    refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ n, integralHomogeneousComponent 𝒜 S n) hy ?_ ?_ ?_
    · intro j y hy; exact Submodule.mem_iSup_of_mem (i + j) (mul_mem_integralHomogeneousComponent hx hy)
    · simp
    · intro a b ha hb; rw [mul_add]; exact add_mem ha hb
  · simp
  · intro a b ha hb; rw [add_mul]; exact add_mem ha hb

variable (𝒜 S)

def homogeneousIntegralClosure : Subalgebra R B :=
  (⨆ n, integralHomogeneousComponent 𝒜 S n).toSubalgebra (Submodule.mem_iSup_of_mem 0 one_mem_integralHomogeneousComponent) fun _ _ => mul_mem_iSup_integralHomogeneousComponent

theorem mem_homogeneousIntegralClosure {b : B} : b ∈ homogeneousIntegralClosure 𝒜 S ↔ b ∈ ⨆ n, integralHomogeneousComponent 𝒜 S n := Iff.rfl

theorem integralHomogeneousComponent_le_homogeneousIntegralClosure (n : ℕ) : integralHomogeneousComponent 𝒜 S n ≤ Subalgebra.toSubmodule (homogeneousIntegralClosure 𝒜 S) :=
  fun _ hb => Submodule.mem_iSup_of_mem n hb

def homogeneousIntegralClosureGrading (n : ℕ) : Submodule R (homogeneousIntegralClosure 𝒜 S) := (integralHomogeneousComponent 𝒜 S n).comap (homogeneousIntegralClosure 𝒜 S).val.toLinearMap

variable {𝒜 S}

instance instGradedMonoidHomogeneousIntegralClosureGrading : SetLike.GradedMonoid (homogeneousIntegralClosureGrading 𝒜 S) where
  one_mem := one_mem_integralHomogeneousComponent (𝒜 := 𝒜) (S := S)
  mul_mem := fun _ _ _ _ ha hb => mul_mem_integralHomogeneousComponent (𝒜 := 𝒜) (S := S) ha hb

theorem map_homogeneousIntegralClosureGrading (n : ℕ) : (homogeneousIntegralClosureGrading 𝒜 S n).map (homogeneousIntegralClosure 𝒜 S).val.toLinearMap = integralHomogeneousComponent 𝒜 S n := by
  rw [homogeneousIntegralClosureGrading, Submodule.map_comap_eq, inf_eq_right.2]
  intro b hb
  exact ⟨⟨b, integralHomogeneousComponent_le_homogeneousIntegralClosure 𝒜 S n hb⟩, rfl⟩

theorem homogeneousIntegralClosure_val_injective : Function.Injective (homogeneousIntegralClosure 𝒜 S).val.toLinearMap := Subtype.val_injective

theorem isInternal_homogeneousIntegralClosureGrading : DirectSum.IsInternal (homogeneousIntegralClosureGrading 𝒜 S) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    have hA := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep
    rw [iSupIndep_def] at hA
    rw [disjoint_iff]
    have hA' := fun i => disjoint_iff.1 (hA i)
    apply (Submodule.map_injective_of_injective (homogeneousIntegralClosure_val_injective (𝒜 := 𝒜) (S := S)))
    rw [Submodule.map_inf _ homogeneousIntegralClosure_val_injective, Submodule.map_bot, map_homogeneousIntegralClosureGrading, Submodule.map_iSup]
    refine eq_bot_iff.2 (le_trans (inf_le_inf (fun b hb => hb.1) ?_) (hA' i).le)
    refine iSup_mono fun j => ?_
    rw [Submodule.map_iSup]
    refine iSup_mono fun _ => ?_
    rw [map_homogeneousIntegralClosureGrading]
    exact fun b hb => hb.1
  · apply Submodule.map_injective_of_injective (homogeneousIntegralClosure_val_injective (𝒜 := 𝒜) (S := S))
    rw [Submodule.map_iSup, Submodule.map_top]
    simp_rw [map_homogeneousIntegralClosureGrading]
    ext b
    constructor
    · intro hb; exact ⟨⟨b, hb⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact x.2

set_option backward.isDefEq.respectTransparency.types false in
noncomputable instance instGradedAlgebraHomogeneousIntegralClosureGrading : GradedAlgebra (homogeneousIntegralClosureGrading 𝒜 S) :=
  DirectSum.IsInternal.gradedAlgebra (M := homogeneousIntegralClosureGrading 𝒜 S) isInternal_homogeneousIntegralClosureGrading

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
