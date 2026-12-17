import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.NormalizationLocalization
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormalizationLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isIntegral_map (hb : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {C : Subalgebra k K} {C' : Subalgebra k K'}
    (hC : ∀ x ∈ C, i x ∈ C') {x : K} (hx : IsIntegral C x) : IsIntegral C' (i x) := by
  refine hb.normal_val.2 fun O hO hCO => ?_
  have hO0 : IsValuationSubalgebra (O.comap i) := fun y => by
    rcases hO (i y) with h | h
    · exact Or.inl h
    · right
      show i y⁻¹ ∈ O
      rw [map_inv₀]
      exact h
  exact hb.normal_val.1 hx (O.comap i) hO0 fun y hy => hCO (hC y hy)

theorem map_mem_normalization (hb : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {C : Subalgebra k K} {C' : Subalgebra k K'}
    (hC : ∀ x ∈ C, i x ∈ C') {x : K} (hx : x ∈ GlobalPresentations.normalization C) : i x ∈ GlobalPresentations.normalization C' :=
  mem_normalization_iff.2 (isIntegral_map hb i hC (mem_normalization_iff.1 hx))
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (S : Set K) :
    spanIn R (spanIn R₀ S) = spanIn R S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul r x _ a =>
      have : ((⟨(r : K), h r.2⟩ : R) • x) ∈ Submodule.span R S := Submodule.smul_mem _ _ a
      exact this
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_boundaryIdeal_generator (L : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} {R : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s) :
    ∃ p : A.K, ∀ S : Subalgebra k A.K, IsLocalSubalgebra S → Dominates S R → A.boundaryIdeal S = spanIn S {p} := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
  obtain ⟨p, hp⟩ := A.pp R₀ hR₀
  refine ⟨p, fun S hS hSR => ?_⟩
  have hd' : Dominates S R₀ := ⟨hd.1.trans hSR.1, hd.2.trans hSR.2⟩
  show pullback A.F.X A.F.π S = _
  rw [L.idls.pull_at A.F.var hR₀ hS hd', hp, spanIn_spanIn hd'.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormalizationLocalization
