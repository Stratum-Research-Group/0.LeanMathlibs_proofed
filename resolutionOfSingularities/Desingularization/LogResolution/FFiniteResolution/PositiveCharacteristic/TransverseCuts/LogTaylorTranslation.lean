import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MonomialIdealOperations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isLogRegular_congr_boundary {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) (g : IsLogRegular π R) : IsLogRegular π' R := by
  unfold IsLogRegular at *
  rw [← e]
  exact g

theorem monomials_congr_boundary {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : monomials π R = monomials π' R := by
  unfold monomials
  rw [e]

theorem isMonomialIdeal_congr_boundary {π π' J : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) (h : IsMonomialIdeal π J R) :
    IsMonomialIdeal π' J R := by
  unfold IsMonomialIdeal at *
  rw [← monomials_congr_boundary e]
  exact h

theorem isMonomialIdeal_congr_ideal {π I J : IdealSheaf k K} {R : Subalgebra k K} (e : I R = J R) (h : IsMonomialIdeal π I R) :
    IsMonomialIdeal π J R := by
  unfold IsMonomialIdeal at *
  rw [← e]
  exact h

theorem isAdmissibleIdeal_of_subset {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (hV : V ⊆ F.X) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A a s => hJ.1 A a (s.trans hV), fun A a i s => hJ.2.1 A a i (s.trans hV),
    fun R hR => hJ.2.2 R (hV hR)⟩

theorem hasCoeffsIn_spanIn_of_isLogTaylorTranslation (H : LocalResolutionHypotheses k) {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : IsLogRegular (pullback F.X F.π) R) {T : Set K} (hT : T ⊆ monomials (pullback F.X F.π) R) (c : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTaylorTranslation c 1 τ) : ∀ f ∈ spanIn R T, HasCoeffsIn (spanIn R T) (τ f) := by
  intro f hf d
  have key := (H.ms K j F F.X R T (H.sm K j F) hR g hT).1
    (spanIn R {g | ∃ f ∈ spanIn R T, ∃ d, g = coeff d (τ f)}) ⟨c, τ, t0, tay, rfl⟩
  rw [← key]
  exact subset_span ⟨f, hf, d, rfl⟩

theorem one_mem_monomials_pullback {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K} : (1 : K) ∈ monomials (pullback F.X F.π) R := by
  refine ⟨one_mem R, one_ne_zero, fun x hx => ?_⟩
  have xR : x ∈ R := mem_of_mem_span_of_subset (fun y hy => by
    obtain ⟨R', hR', d, e⟩ := hy
    exact d.1 (ideal_subset F.inv F.idl hR' e)) x hx
  exact ⟨xR, 1, by rw [pow_one, spanIn_one]; exact xR⟩

theorem preserves_of_isLogTaylorTranslation (H : LocalResolutionHypotheses k) {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : IsLogRegular (pullback F.X F.π) R) (c : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTaylorTranslation c 1 τ) : Preserves τ R := by
  intro f hf d
  have key := hasCoeffsIn_spanIn_of_isLogTaylorTranslation H hR g (Set.singleton_subset_iff.2 (one_mem_monomials_pullback (F := F))) c τ t0 tay f
    (by rw [spanIn_one]; exact hf) d
  rwa [spanIn_one] at key

theorem isTaylorCoeffIdeal_eq_of_isMonomialIdeal (H : LocalResolutionHypotheses k) {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K} (hR : R ∈ F.X) (g : IsLogRegular (pullback F.X F.π) R)
    {I MI : IdealSheaf k K} (hm : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal (pullback F.X F.π) I MI R) (hI : IsMonomialIdeal (pullback F.X F.π) I R) : MI R = I R := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have key := (H.ms K j F F.X R (I R ∩ monomials (pullback F.X F.π) R) (H.sm K j F) hR g
    Set.inter_subset_right).1 (MI R) ⟨c, τ, t0, tay, by beta_reduce; rw [e, ← hI]⟩
  rw [key, ← hI]

theorem isTaylorCoeffIdeal_integralClosureIdeal_eq (H : LocalResolutionHypotheses k) (hB : SubalgebraSpecProperties k) (hIc : IntegralClosureProperties k) (hK : PreservationProperties k) {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K}
    (hR : R ∈ F.X) (g : IsLogRegular (pullback F.X F.π) R) {J MI : IdealSheaf k K} (hm : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal (pullback F.X F.π) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) MI R)
    (hJ : IsMonomialIdeal (pullback F.X F.π) J R) (sub : J R ⊆ R) : MI R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have kR := preserves_of_isLogTaylorTranslation H hR g c τ t0 tay
  have kJ : ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) (τ f) := fun f hf d => by
    have hJ' : J R = spanIn R (J R ∩ monomials (pullback F.X F.π) R) := hJ
    have key := hasCoeffsIn_spanIn_of_isLogTaylorTranslation H hR g Set.inter_subset_right c τ t0 tay f (hJ' ▸ hf) d
    exact subset_integralClosure R (J R) (hJ' ▸ key)
  have pt : IsPoint R := by
    obtain ⟨A, a, -, b, -⟩ := F.inv R hR
    exact ⟨A, a, b⟩
  obtain ⟨-, nR, -, noe, -⟩ := hB.pt pt
  have kI := hK.kicl τ noe nR kR sub kJ
  rw [e]
  refine Set.Subset.antisymm ?_ ?_
  · rw [← (hIc.span (R := R) (I := J R)).1]
    exact span_mono (by rintro _ ⟨f, hf, d, rfl⟩; exact kI f hf d)
  · intro f hf
    refine subset_span ⟨f, hf, 0, ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply, t0]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus
