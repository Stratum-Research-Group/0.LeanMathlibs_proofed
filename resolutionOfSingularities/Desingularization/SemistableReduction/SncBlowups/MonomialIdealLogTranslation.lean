import Desingularization.SemistableReduction.SncBlowups.MonomialIdealOperations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isLogRegular_of_eq {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) (g : Desingularization.LogRegularModels.IsLogRegular π R) : Desingularization.LogRegularModels.IsLogRegular π' R := by
  unfold Desingularization.LogRegularModels.IsLogRegular at *; rw [← e]; exact g

theorem monomials_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : Desingularization.LogRegularModels.monomials π R = Desingularization.LogRegularModels.monomials π' R := by
  unfold Desingularization.LogRegularModels.monomials; rw [e]

theorem isMonomialIdeal_congr_boundary {π π' J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) (h : Desingularization.LogRegularModels.IsMonomialIdeal π J R) :
    Desingularization.LogRegularModels.IsMonomialIdeal π' J R := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal at *; rw [← monomials_congr e]; exact h

theorem isMonomialIdeal_congr {π I J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : I R = J R) (h : Desingularization.LogRegularModels.IsMonomialIdeal π I R) :
    Desingularization.LogRegularModels.IsMonomialIdeal π J R := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal at *; rw [← e]; exact h

theorem isAdmissibleIdeal_of_subset {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (hV : V ⊆ F.X) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A a s => hJ.1 A a (s.trans hV), fun A a i s => hJ.2.1 A a i (s.trans hV),
    fun R hR => hJ.2.2 R (hV hR)⟩

theorem hasCoeffsIn_span_monomials_of_isLogTranslation (H : Hypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) {T : Set K} (hT : T ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTranslation c 1 τ) : ∀ f ∈ Desingularization.LogRegularModels.spanIn R T, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f) := by
  intro f hf d
  have := (H.ms K j F F.X R T (H.sm K j F) hR g hT).1
    (Desingularization.LogRegularModels.spanIn R {g | ∃ f ∈ Desingularization.LogRegularModels.spanIn R T, ∃ d, g = coeff d (τ f)})
    ⟨c, τ, t0, tay, rfl⟩
  rw [← this]; exact subset_span ⟨f, hf, d, rfl⟩

theorem one_mem_monomials_pullback {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} : (1 : K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  refine ⟨one_mem R, one_ne_zero, fun x hx => ?_⟩
  have xR : x ∈ R := mem_of_mem_span_of_subset (fun y hy => by
    obtain ⟨R', hR', d, e⟩ := hy; exact d.1 (subset_of_isCoherentIdeal F.inv F.idl hR' e)) x hx
  exact ⟨xR, 1, by rw [pow_one, spanIn_singleton_one]; exact xR⟩

theorem preservesCoeffs_of_isLogTranslation (H : Hypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTranslation c 1 τ) : PreservesCoeffs τ R := by
  intro f hf d
  have := hasCoeffsIn_span_monomials_of_isLogTranslation H hR g (Set.singleton_subset_iff.2 (one_mem_monomials_pullback (F := F))) c τ t0 tay f
    (by rw [spanIn_singleton_one]; exact hf) d
  rwa [spanIn_singleton_one] at this

theorem isTaylorCoeffIdeal_eq_of_isMonomialIdeal (H : Hypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R)
    {I MI : Desingularization.LogRegularModels.IdealSheaf k K} (hm : IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I MI R) (hI : Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I R) :
    MI R = I R := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have := (H.ms K j F F.X R (I R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) (H.sm K j F) hR g Set.inter_subset_right).1 (MI R)
    ⟨c, τ, t0, tay, by beta_reduce; rw [e, ← hI]⟩
  rw [this, ← hI]

theorem isTaylorCoeffIdeal_integralClosure_eq_of_isMonomialIdeal (H : Hypotheses k) (hB : SubalgebraSpectrumProperties k) (hIc : IntegralClosureProperties k) (hK : CoeffPreservationProperties k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K}
    (hR : R ∈ F.X) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) {J MI : Desingularization.LogRegularModels.IdealSheaf k K} (hm : IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) MI R)
    (hJ : Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) (sub : J R ⊆ R) : MI R = Desingularization.LogRegularModels.integralClosureIdeal R (J R) := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have kR := preservesCoeffs_of_isLogTranslation H hR g c τ t0 tay
  have kJ : ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (τ f) := fun f hf d => by
    have hJ' : J R = Desingularization.LogRegularModels.spanIn R (J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) := hJ
    have := hasCoeffsIn_span_monomials_of_isLogTranslation H hR g Set.inter_subset_right c τ t0 tay f (hJ' ▸ hf) d
    exact subset_integralClosureIdeal R (J R) (hJ' ▸ this)
  have pt : IsPoint R := by obtain ⟨A, a, -, b, -⟩ := F.inv R hR; exact ⟨A, a, b⟩
  obtain ⟨-, nR, -, noe, -⟩ := hB.pt pt
  have kI := hK.kicl τ noe nR kR sub kJ
  rw [e]
  refine Set.Subset.antisymm ?_ ?_
  · rw [← (hIc.span (R := R) (I := J R)).1]
    exact span_mono (by rintro _ ⟨f, hf, d, rfl⟩; exact kI f hf d)
  · intro f hf
    refine subset_span ⟨f, hf, 0, ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply, t0]

end Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
