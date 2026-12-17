import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AdmissibleInvolution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeLocalSubstitution
universe u

namespace DegreeLocalSubstitution
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {η : SeminormPoint vk K} {σ : Type}

theorem apply_mk_eq_of_eq (ι : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] Ω) {x y : MvPowerSeries σ K} (hx : x ∈ boundedAlgebraicSeriesAlgebra η σ) (hy : y ∈ boundedAlgebraicSeriesAlgebra η σ)
    (h : x = y) : ι ⟨x, hx⟩ = ι ⟨y, hy⟩ := by subst h; rfl
end DegreeLocalSubstitution

theorem inverseRepresentsInverseDeformation (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : InverseRepresentsInverseDeformation vk := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g hEmb hBig hP hL hfin hga _ hc hm hF hgiso hgfix hRep
  have hR : η.R = ⊤ := hP.1
  have gPs := isAdmissibleInvolution_inverseSubstAlgHom hP hF
  have gPh := isAdmissibleInvolution_substMapAlgHom hP hF
  refine ⟨fun f => ?_, fun ι hι f h => ?_⟩
  · rw [← inverseSubstAlgHom_expansion]; exact apply_mem_boundedAlgebraicSeriesAlgebra hR gPs (expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f)
  have hsvE : ∀ i, groupLawInverse p i ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) := fun i => by
    rw [← inverseSubstAlgHom_X]; exact apply_mem_boundedAlgebraicSeriesAlgebra hR gPs (X_mem_boundedAlgebraicSeriesAlgebra hR hP i)
  set b : Fin p.N → Ω := fun i => ι ⟨groupLawInverse p i, hsvE i⟩ with hb
  have hXi : ∀ i, ι ⟨X i, X_mem_boundedAlgebraicSeriesAlgebra hR hP i⟩ = a (e i) := fun i => hι.2.1 i _
  have hT : g (P p.T) = P p.T := by
    rw [hRep.2 ι hι p.T (expansion_mem_boundedAlgebraicSeriesAlgebra hR hF p.T), ← hι.1 p.T (C_mem_boundedAlgebraicSeriesAlgebra hR hP p.T)]
    exact apply_mk_eq_of_eq ι _ _ p.expansion_radius
  have hgb : ∀ i, g (b i) = b i := by
    intro i
    by_cases hi : p.ε i = true
    · have huE : (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) :=
        add_mem (one_mem _) (mul_mem (C_mem_boundedAlgebraicSeriesAlgebra hR hP _) (X_mem_boundedAlgebraicSeriesAlgebra hR hP i))
      have hu : ι ⟨_, huE⟩ = 1 + P p.T * a (e i) := by
        rw [show (⟨_, huE⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) = 1 + ⟨C p.T, C_mem_boundedAlgebraicSeriesAlgebra hR hP _⟩ * ⟨X i, X_mem_boundedAlgebraicSeriesAlgebra hR hP i⟩ from rfl,
          map_add, map_one, map_mul, hι.1, hXi]
      have hbu : b i * ι ⟨_, huE⟩ = -a (e i) := by
        rw [hb, ← map_mul,
          show (⟨groupLawInverse p i, hsvE i⟩ * ⟨_, huE⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) = -⟨X i, X_mem_boundedAlgebraicSeriesAlgebra hR hP i⟩ from
            Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_neg]; exact groupLawInverse_mul_one_add_radius_mul_X hi),
          map_neg, hXi]
      have hne : ι ⟨_, huE⟩ ≠ 0 := by
        intro h0
        have h1 := hι.2.2 ⟨_, huE⟩
        rw [h0, norm_zero] at h1
        have h2 := le_gaussNorm_of_mem hP huE 0
        rw [← h1, coeff_zero_eq_constantCoeff_apply, constantCoeff_one_add_radius_mul_X, toFun_eq_norm_apply hP, map_one, norm_one] at h2
        exact absurd h2 (by norm_num)
      have hgu : g (ι ⟨_, huE⟩) = ι ⟨_, huE⟩ := by rw [hu, map_add, map_one, map_mul, hT, hgfix]
      apply mul_right_cancel₀ hne
      rw [← hgu, ← map_mul, hbu, map_neg, hgfix, hgu, hbu]
    · have hi' : p.ε i = false := by simpa using hi
      have hbi : b i = -a (e i) := by
        rw [hb]
        show ι ⟨groupLawInverse p i, hsvE i⟩ = _
        rw [apply_mk_eq_of_eq ι (hsvE i) (neg_mem (X_mem_boundedAlgebraicSeriesAlgebra hR hP i)) (groupLawInverse_eq_neg_X p hi'),
          show (⟨-X i, neg_mem (X_mem_boundedAlgebraicSeriesAlgebra hR hP i)⟩ : boundedAlgebraicSeriesAlgebra η (Fin p.N)) = -⟨X i, X_mem_boundedAlgebraicSeriesAlgebra hR hP i⟩ from rfl,
          map_neg, hXi]
      rw [hbi, map_neg, hgfix]
  have hsym : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hgiso (g.symm z), AlgEquiv.apply_symm_apply]
  let ι₁ : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ι.comp (restrictBoundedAlgebraic hR gPs)
  have h₁ : IsIsometricEvaluation η P b ι₁ := by
    refine ⟨fun f' hf' => ?_, fun i hi => ?_, fun F => ?_⟩
    · show ι (restrictBoundedAlgebraic hR gPs ⟨C f', hf'⟩) = P f'
      rw [← hι.1 f' hf']
      exact apply_mk_eq_of_eq ι (apply_mem_boundedAlgebraicSeriesAlgebra hR gPs hf') hf' (inverseSubstAlgHom_C p f')
    · show ι (restrictBoundedAlgebraic hR gPs ⟨X i, hi⟩) = ι ⟨groupLawInverse p i, hsvE i⟩
      exact apply_mk_eq_of_eq ι (apply_mem_boundedAlgebraicSeriesAlgebra hR gPs hi) (hsvE i) (inverseSubstAlgHom_X p i)
    · show ‖ι (restrictBoundedAlgebraic hR gPs F)‖ = gaussNorm η F.1
      rw [hι.2.2, coe_restrictBoundedAlgebraic, gaussNorm_apply_of_isAdmissibleInvolution hP gPs F.2]
  let ι₂ : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := (g.symm : Ω ≃ₐ[k] Ω).toAlgHom.comp (ι.comp (restrictBoundedAlgebraic hR gPh))
  have h₂ : IsIsometricEvaluation η P b ι₂ := by
    refine ⟨fun f' hf' => ?_, fun i hi => ?_, fun F => ?_⟩
    · show g.symm (ι (restrictBoundedAlgebraic hR gPh ⟨C f', hf'⟩)) = P f'
      have : ι (restrictBoundedAlgebraic hR gPh ⟨C f', hf'⟩) = ι ⟨p.τ f', expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f'⟩ :=
        apply_mk_eq_of_eq ι (apply_mem_boundedAlgebraicSeriesAlgebra hR gPh hf') _ (substMapAlgHom_C p f')
      rw [this, ← hRep.2 ι hι f' (expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f'), AlgEquiv.symm_apply_apply]
    · show g.symm (ι (restrictBoundedAlgebraic hR gPh ⟨X i, hi⟩)) = b i
      have : ι (restrictBoundedAlgebraic hR gPh ⟨X i, hi⟩) = ι ⟨groupLawInverse p i, hsvE i⟩ := apply_mk_eq_of_eq ι (apply_mem_boundedAlgebraicSeriesAlgebra hR gPh hi) (hsvE i) (substMapAlgHom_X p i)
      rw [this, AlgEquiv.symm_apply_eq]
      exact (hgb i).symm
    · show ‖g.symm (ι (restrictBoundedAlgebraic hR gPh F))‖ = gaussNorm η F.1
      rw [hsym, hι.2.2, coe_restrictBoundedAlgebraic, gaussNorm_apply_of_isAdmissibleInvolution hP gPh F.2]
  have key := isIsometricEvaluation_apply_expansion_eq hR hP hc hm hF h₁ h₂ f
  have e1 : ι₁ ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = ι ⟨inverseDeformation p f, h⟩ :=
    apply_mk_eq_of_eq ι (apply_mem_boundedAlgebraicSeriesAlgebra hR gPs (expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f)) h (inverseSubstAlgHom_expansion p f)
  have e2 : ι₂ ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = g.symm (P f) := by
    show g.symm (ι (restrictBoundedAlgebraic hR gPh ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩)) = _
    have : ι (restrictBoundedAlgebraic hR gPh ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩) = ι ⟨C f, C_mem_boundedAlgebraicSeriesAlgebra hR hP f⟩ :=
      apply_mk_eq_of_eq ι (apply_mem_boundedAlgebraicSeriesAlgebra hR gPh (expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f)) _ (substMapAlgHom_expansion p hF.grp f)
    rw [this, hι.1]
  rw [← e2, ← key, e1]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
