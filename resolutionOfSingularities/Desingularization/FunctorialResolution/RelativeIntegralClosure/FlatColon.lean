import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Colon
universe u

open TensorProduct

namespace Desingularization.FunctorialResolution.RelativeIntegralClosure

variable {A C B : Type u} [CommRing A] [CommRing C] [CommRing B] [Algebra A C] [Algebra A B]

theorem mem_map_includeLeft_iff (M : Ideal C) (z : C ⊗[A] B) :
    z ∈ M.map (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B) ↔
      LinearMap.rTensor B (M.restrictScalars A).mkQ z = 0 := by
  refine Iff.trans (Submodule.restrictScalars_mem A _ z).symm ?_
  rw [Ideal.map_includeLeft_eq, LinearMap.mem_range]
  exact ((rTensor_exact B (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)) z).symm

theorem rTensor_mulRight (l : C) (z : C ⊗[A] B) :
    LinearMap.rTensor B (LinearMap.mulRight A l) z =
      z * (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B) l := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_mul]

theorem map_colon_of_flat [Module.Flat A B] (M L : Ideal C) (hL : L.FG) :
    (M.colon (L : Set C)).map (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B) =
      (M.map (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B)).colon
        ((L.map (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B) : Ideal (C ⊗[A] B)) :
          Set (C ⊗[A] B)) := by
  classical
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    rw [Ideal.mem_comap, Submodule.mem_colon]
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨l, hl, rfl⟩
      rw [smul_eq_mul, ← map_mul]
      exact Ideal.mem_map_of_mem _ ((Submodule.mem_colon.mp hc) l hl)
    · simp
    · intro x y _ _ hx hy
      rw [smul_add]
      exact add_mem hx hy
    · intro a x _ hx
      rw [smul_comm]
      exact Submodule.smul_mem _ a hx
  · obtain ⟨S, hS⟩ := hL
    intro z hz
    rw [Submodule.mem_colon] at hz
    have hgen : ∀ s : S, LinearMap.rTensor B
        ((M.restrictScalars A).mkQ ∘ₗ LinearMap.mulRight A (s : C)) z = 0 := by
      intro s
      rw [LinearMap.rTensor_comp_apply, rTensor_mulRight, ← mem_map_includeLeft_iff]
      have hs : (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B) s ∈
          ((L.map (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B) : Ideal (C ⊗[A] B)) :
            Set (C ⊗[A] B)) := by
        apply Ideal.mem_map_of_mem
        rw [← hS]
        exact Submodule.subset_span s.2
      have := hz _ hs
      rwa [smul_eq_mul] at this
    let φ : C →ₗ[A] (S → C ⧸ M.restrictScalars A) :=
      LinearMap.pi (fun s : S => (M.restrictScalars A).mkQ ∘ₗ LinearMap.mulRight A (s : C))
    have hφ : LinearMap.rTensor B φ z = 0 := by
      apply (TensorProduct.piLeft A B (fun _ : S => C ⧸ M.restrictScalars A)).injective
      rw [map_zero]
      funext s
      have key : ∀ w : C ⊗[A] B,
          TensorProduct.piLeft A B (fun _ : S => C ⧸ M.restrictScalars A)
              (LinearMap.rTensor B φ w) s =
            LinearMap.rTensor B ((M.restrictScalars A).mkQ ∘ₗ LinearMap.mulRight A (s : C)) w := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul c b => simp [φ]
        | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
      rw [key, hgen s]
      rfl
    have hker : LinearMap.ker φ = (M.colon (L : Set C)).restrictScalars A := by
      ext c
      simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Submodule.mem_colon]
      constructor
      · intro h x hx
        rw [← hS] at hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro s hs
          have := congr_fun h ⟨s, hs⟩
          simpa [φ, Submodule.Quotient.mk_eq_zero] using this
        · simp
        · intro x y _ _ hx hy
          rw [smul_add]
          exact add_mem hx hy
        · intro a x _ hx
          rw [smul_comm]
          exact Submodule.smul_mem _ a hx
      · intro h
        funext s
        have hs : (s : C) ∈ (L : Set C) := by
          rw [← hS]
          exact Submodule.subset_span s.2
        have := h s hs
        simpa [φ, Submodule.Quotient.mk_eq_zero] using this
    have hex : Function.Exact ((M.colon (L : Set C)).restrictScalars A).subtype φ := by
      rw [LinearMap.exact_iff, Submodule.range_subtype]
      exact hker
    obtain ⟨w, hw⟩ := (Module.Flat.rTensor_exact B hex z).mp hφ
    refine (Submodule.restrictScalars_mem A _ z).mp ?_
    rw [Ideal.map_includeLeft_eq]
    exact ⟨w, hw⟩

theorem comap_map_includeLeft_of_flat [Module.Flat A B] (N : Ideal C) :
    (N.map (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B)).comap
        (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B) =
      Ideal.span (algebraMap A B '' (N.comap (algebraMap A C))) := by
  apply le_antisymm
  · intro b hb
    rw [Ideal.mem_comap, Algebra.TensorProduct.includeRight_apply, mem_map_includeLeft_iff,
      LinearMap.rTensor_tmul] at hb
    set N' := N.comap (algebraMap A C) with hN'
    let g : A →ₗ[A] C ⧸ N.restrictScalars A :=
      (N.restrictScalars A).mkQ ∘ₗ Algebra.linearMap A C
    have hg : LinearMap.ker g = N' := by
      ext a
      simp [g, N', Submodule.Quotient.mk_eq_zero]
    have hj : Function.Injective (N'.liftQ g hg.ge) :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hg.le)
    have h1 : LinearMap.rTensor B N'.mkQ ((1 : A) ⊗ₜ[A] b) = 0 := by
      apply Module.Flat.rTensor_preserves_injective_linearMap _ hj
      rw [map_zero, ← LinearMap.rTensor_comp_apply, Submodule.liftQ_mkQ, LinearMap.rTensor_tmul]
      simpa [g] using hb
    obtain ⟨w, hw⟩ :=
      (rTensor_exact B (LinearMap.exact_subtype_mkQ N') (Submodule.mkQ_surjective N') _).mp h1
    have key : ∀ w : N' ⊗[A] B,
        TensorProduct.lid A B (LinearMap.rTensor B N'.subtype w) ∈
          Ideal.span (algebraMap A B '' (N' : Set A)) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b' =>
        rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Submodule.subtype_apply, Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, a.2, rfl⟩)
      | add x y hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
    simpa [hw] using key w
  · rw [Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.commutes,
      ← AlgHom.commutes (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B)]
    exact Ideal.mem_map_of_mem _ ha

end Desingularization.FunctorialResolution.RelativeIntegralClosure
