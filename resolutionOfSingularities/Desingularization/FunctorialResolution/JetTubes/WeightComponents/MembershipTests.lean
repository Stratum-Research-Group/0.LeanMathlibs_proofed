import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.CombinationSteps
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace WeightComponents

variable {k : Type u} [Field k]

theorem mem_of_forall_local_algHom {R : Type u} [CommRing R] [Algebra k R] (I : Ideal R) (z : R)
    (h : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ψ : R →ₐ[k] Λ), I ≤ RingHom.ker ψ → ψ z = 0) :
    z ∈ I := by
  by_contra hzI
  set z' : R ⧸ I := Ideal.Quotient.mk I z with hz'
  have hz0 : z' ≠ 0 := by
    rwa [hz', Ne, Ideal.Quotient.eq_zero_iff_mem]
  set J : Ideal (R ⧸ I) := (Submodule.span (R ⧸ I) {z'}).annihilator with hJdef
  have hJ : J ≠ ⊤ := by
    intro hJ
    apply hz0
    have h1 : (1 : R ⧸ I) ∈ J := hJ ▸ Submodule.mem_top
    simpa using (Submodule.mem_annihilator_span_singleton z' 1).mp h1
  obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hJ
  have := hPmax.isPrime
  have hψ := h (Localization.AtPrime P)
    ((IsScalarTower.toAlgHom k (R ⧸ I) (Localization.AtPrime P)).comp (Ideal.Quotient.mkₐ k I)) (by
      intro x hx
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx])
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk] at hψ
  obtain ⟨⟨s, hs⟩, hsz⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp hψ
  apply hs
  apply hJP
  exact (Submodule.mem_annihilator_span_singleton z' s).mpr (by simpa [smul_eq_mul, hz'] using hsz)

variable {K : Type u} [Field K] [Algebra k K] {r L : ℕ}

theorem comb_iff_mem_span {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {T : Set K} (hT : ∀ y ∈ T, algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) y ∈ R)
    {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hz : z ∈ R) :
    IsCombinationOf R T z ↔ (⟨z, hz⟩ : R) ∈ Ideal.span {x : R | ∃ y ∈ T, (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) y} := by
  constructor
  · rintro ⟨E, _, y, d, hy, hd, rfl⟩
    have hsum : (⟨∑ e, d e * algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (y e), hz⟩ : R) =
        ∑ e, (⟨d e, hd e⟩ : R) * ⟨algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (y e), hT _ (hy e)⟩ := by
      apply Subtype.ext
      push_cast
      rfl
    rw [hsum]
    exact Ideal.sum_mem _ fun e _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨y e, hy e, rfl⟩)
  · intro hmem
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hmem
    choose y hy hyg using fun i => (g i).2
    refine ⟨Fin n, inferInstance, y, fun i => ((f i : R) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), hy, fun i => (f i).2, ?_⟩
    have key := congrArg (fun x : R => (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) hfg
    simp only [smul_eq_mul] at key
    push_cast at key
    simp only [hyg] at key
    exact key.symm

end WeightComponents

end

end Desingularization.FunctorialResolution.JetTubes
