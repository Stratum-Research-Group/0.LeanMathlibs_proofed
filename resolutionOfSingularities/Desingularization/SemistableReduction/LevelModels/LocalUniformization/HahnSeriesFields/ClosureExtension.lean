import Mathlib

open Set Topology

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

section
variable {F : Type*} [NormedField F] [CompleteSpace F]

theorem inv_mem_of_isClosed_of_norm_one_sub_lt_one {S : Subring F} (hS : IsClosed (S : Set F)) {x : F} (hx : x ∈ S)
    (h : ‖1 - x‖ < 1) : x⁻¹ ∈ S := by
  have h1 := hasSum_geometric_of_norm_lt_one h
  rw [sub_sub_cancel] at h1
  refine hS.mem_of_tendsto h1.tendsto_sum_nat (Filter.Eventually.of_forall fun n => ?_)
  exact S.sum_mem fun i _ => S.pow_mem (S.sub_mem S.one_mem hx) i

variable {R : Type*} [CommRing R]

def rangeClosure (j₀ : R →+* F) : Subring F := j₀.range.topologicalClosure

theorem mem_rangeClosure (j₀ : R →+* F) (r : R) : j₀ r ∈ rangeClosure j₀ :=
  Subring.le_topologicalClosure _ ⟨r, rfl⟩

theorem isClosed_rangeClosure (j₀ : R →+* F) : IsClosed (rangeClosure j₀ : Set F) :=
  Subring.isClosed_topologicalClosure _

def PulledBackSource (_j₀ : R →+* F) : Type _ := R

instance instCommRingPulledBackSource (j₀ : R →+* F) : CommRing (PulledBackSource j₀) := inferInstanceAs (CommRing R)

noncomputable instance instPseudoMetricSpacePulledBackSource (j₀ : R →+* F) : PseudoMetricSpace (PulledBackSource j₀) :=
  PseudoMetricSpace.induced (j₀ : R → F) inferInstance

def toRangeClosure (j₀ : R →+* F) : PulledBackSource j₀ →+* rangeClosure j₀ :=
  (j₀ : R →+* F).codRestrict (rangeClosure j₀) (mem_rangeClosure j₀)

theorem isUniformInducing_toRangeClosure (j₀ : R →+* F) : IsUniformInducing (toRangeClosure j₀) :=
  (Isometry.of_dist_eq (f := toRangeClosure j₀) fun _ _ => rfl).isUniformInducing

theorem denseRange_toRangeClosure (j₀ : R →+* F) : DenseRange (toRangeClosure j₀) := by
  rw [DenseRange, dense_iff_closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    eq_univ_iff_forall]
  rintro ⟨x, hx⟩
  refine closure_mono ?_ hx
  rintro _ ⟨r, rfl⟩
  exact ⟨_, ⟨r, rfl⟩, rfl⟩

variable {j₀ j₁ : R →+* F}

theorem uniformContinuous_of_norm_le (h : ∀ r, ‖j₁ r‖ ≤ ‖j₀ r‖) :
    UniformContinuous (show PulledBackSource j₀ →+* F from j₁) := by
  refine (LipschitzWith.of_dist_le_mul fun a b => ?_).uniformContinuous (K := 1)
  show dist (j₁ a) (j₁ b) ≤ ((1 : NNReal) : ℝ) * dist (j₀ a) (j₀ b)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  have := h ((show R from a) - (show R from b))
  rwa [map_sub, map_sub] at this

noncomputable def extendToClosure (j₀ j₁ : R →+* F) (h : ∀ r, ‖j₁ r‖ ≤ ‖j₀ r‖) : rangeClosure j₀ →+* F :=
  IsDenseInducing.extendRingHom (isUniformInducing_toRangeClosure j₀) (denseRange_toRangeClosure j₀) (uniformContinuous_of_norm_le h)

theorem extendToClosure_apply (h : ∀ r, ‖j₁ r‖ ≤ ‖j₀ r‖) (r : R) :
    extendToClosure j₀ j₁ h ⟨j₀ r, mem_rangeClosure j₀ r⟩ = j₁ r :=
  ((isUniformInducing_toRangeClosure j₀).isDenseInducing (denseRange_toRangeClosure j₀)).extend_eq
    (uniformContinuous_of_norm_le h).continuous (show PulledBackSource j₀ from r)

theorem continuous_extendToClosure (h : ∀ r, ‖j₁ r‖ ≤ ‖j₀ r‖) : Continuous (extendToClosure j₀ j₁ h) :=
  (uniformContinuous_uniformly_extend (isUniformInducing_toRangeClosure j₀) (denseRange_toRangeClosure j₀)
    (uniformContinuous_of_norm_le h)).continuous

theorem rangeClosure_induction {p : rangeClosure j₀ → Prop} (hp : IsClosed {x | p x})
    (h : ∀ r, p ⟨j₀ r, mem_rangeClosure j₀ r⟩) (x : rangeClosure j₀) : p x :=
  DenseRange.induction_on (denseRange_toRangeClosure j₀) x hp fun r => h r

theorem norm_extendToClosure_le (h : ∀ r, ‖j₁ r‖ ≤ ‖j₀ r‖) (x : rangeClosure j₀) : ‖extendToClosure j₀ j₁ h x‖ ≤ ‖(x : F)‖ :=
  rangeClosure_induction (p := fun x => ‖extendToClosure j₀ j₁ h x‖ ≤ ‖(x : F)‖)
    (isClosed_le (continuous_norm.comp (continuous_extendToClosure h))
      (continuous_norm.comp continuous_subtype_val))
    (fun r => by rw [extendToClosure_apply]; exact h r) x

theorem norm_extendToClosure_sub_le {j₂ : R →+* F} (h₁ : ∀ r, ‖j₁ r‖ ≤ ‖j₀ r‖) (h₂ : ∀ r, ‖j₂ r‖ ≤ ‖j₀ r‖)
    {θ : ℝ} (hθ : ∀ r, ‖j₁ r - j₂ r‖ ≤ θ * ‖j₀ r‖) (x : rangeClosure j₀) :
    ‖extendToClosure j₀ j₁ h₁ x - extendToClosure j₀ j₂ h₂ x‖ ≤ θ * ‖(x : F)‖ :=
  rangeClosure_induction (p := fun x => ‖extendToClosure j₀ j₁ h₁ x - extendToClosure j₀ j₂ h₂ x‖ ≤ θ * ‖(x : F)‖)
    (isClosed_le (continuous_norm.comp ((continuous_extendToClosure h₁).sub (continuous_extendToClosure h₂)))
      (continuous_const.mul (continuous_norm.comp continuous_subtype_val)))
    (fun r => by rw [extendToClosure_apply, extendToClosure_apply]; exact hθ r) x

theorem map_extendToClosure (g : F →+* F) (hg : Continuous g)
    {j₂ : R →+* F} (h₁ : ∀ r, ‖j₁ r‖ ≤ ‖j₀ r‖) (h₂ : ∀ r, ‖j₂ r‖ ≤ ‖j₀ r‖)
    (hc : ∀ r, g (j₁ r) = j₂ r) (x : rangeClosure j₀) : g (extendToClosure j₀ j₁ h₁ x) = extendToClosure j₀ j₂ h₂ x :=
  rangeClosure_induction (p := fun x => g (extendToClosure j₀ j₁ h₁ x) = extendToClosure j₀ j₂ h₂ x)
    (isClosed_eq (hg.comp (continuous_extendToClosure h₁)) (continuous_extendToClosure h₂))
    (fun r => by rw [extendToClosure_apply, extendToClosure_apply, hc]) x

theorem extendToClosure_self (h : ∀ r, ‖j₀ r‖ ≤ ‖j₀ r‖) (x : rangeClosure j₀) : extendToClosure j₀ j₀ h x = x :=
  rangeClosure_induction (p := fun x => extendToClosure j₀ j₀ h x = x)
    (isClosed_eq (continuous_extendToClosure h) continuous_subtype_val)
    (fun r => by rw [extendToClosure_apply]) x

theorem extendToClosure_mem {T : Set F} (hT : IsClosed T) (h : ∀ r, ‖j₁ r‖ ≤ ‖j₀ r‖) (hr : ∀ r, j₁ r ∈ T)
    (x : rangeClosure j₀) : extendToClosure j₀ j₁ h x ∈ T :=
  rangeClosure_induction (p := fun x => extendToClosure j₀ j₁ h x ∈ T) (hT.preimage (continuous_extendToClosure h))
    (fun r => by rw [extendToClosure_apply]; exact hr r) x

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
