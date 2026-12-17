import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductBoundaryIdeal
open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isMonomialIdealAt_idealMul {π J₁ J₂ : IdealSheaf k K} {R : Subalgebra k K} {T₁ T₂ : Set K} (h1 : T₁ ⊆ J₁ R ∩ boundaryMonoid π R)
    (h1' : J₁ R ⊆ spanIn R T₁) (h2 : T₂ ⊆ J₂ R ∩ boundaryMonoid π R) (h2' : J₂ R ⊆ spanIn R T₂) :
    IsMonomialIdealAt π (idealMul J₁ J₂) R := by
  refine isMonomialIdealAt_of_subset_spanIn ⟨_, rfl⟩ (T := T₁ * T₂) ?_ ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨Submodule.subset_span ⟨a, (h1 ha).1, b, (h2 hb).1, rfl⟩, mul_mem_boundaryMonoid (h1 ha).2 (h2 hb).2⟩
  · intro x hx
    have hx' : x ∈ Submodule.span R {f | ∃ a ∈ J₁ R, ∃ b ∈ J₂ R, f = a * b} := hx
    show x ∈ Submodule.span R (T₁ * T₂)
    refine (Submodule.span_le.2 ?_) hx'
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hab := Submodule.mul_mem_mul (h1' ha) (h2' hb)
    rw [Submodule.span_mul_span] at hab
    exact hab

theorem idealPow_one {M : IdealSheaf k K} {R : Subalgebra k K} (h : ∃ S, M R = spanIn R S) :
    idealPow M 1 R = M R := by
  obtain ⟨S, hS⟩ := h
  unfold idealPow
  rw [pow_one, hS]
  show ((Submodule.span R ((Submodule.span R S : Submodule R K) : Set K) : Submodule R K) : Set K) = _
  rw [Submodule.span_eq]
  rfl

end

section

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem pullToExtension_subset_spanIn_boundaryMonoid {X : PointSpace k K} {J π : IdealSheaf k K} (hJ : ∀ R ∈ X, IsMonomialIdealAt π J R) (R' : Subalgebra k K') :
    pullToExtension X J R' ⊆ spanIn R' (algebraMap K K' '' {m | ∃ R ∈ X, Dominates (comapBase R') R ∧ m ∈ J R ∩ boundaryMonoid π R}) := by
  intro x hx
  have hx' : x ∈ Submodule.span R' (algebraMap K K' '' {f | ∃ R ∈ X, Dominates (comapBase R') R ∧ f ∈ J R}) := hx
  show x ∈ Submodule.span R' _
  refine (Submodule.span_le.2 ?_) hx'
  rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
  have hf' : f ∈ spanIn R (J R ∩ boundaryMonoid π R) := (hJ R hR) ▸ hf
  have h := algebraMap_mem_spanIn_image (K := K) (K' := K') (R := R) (R' := R') (fun a ha => hd.1 ha) hf'
  have hsub : algebraMap K K' '' (J R ∩ boundaryMonoid π R) ⊆
      algebraMap K K' '' {m | ∃ R ∈ X, Dominates (comapBase R') R ∧ m ∈ J R ∩ boundaryMonoid π R} :=
    Set.image_mono fun m hm => ⟨R, hR, hd, hm⟩
  exact Submodule.span_mono hsub h

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality
