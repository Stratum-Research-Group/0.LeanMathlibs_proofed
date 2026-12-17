import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InverseSubstitutionGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
universe u

namespace HenselizationField
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {p : LocalPresentation vk K}

theorem inverseSubstAlgHom_C (f : K) : inverseSubstAlgHom p (C f) = C f := by
  rw [inverseSubstAlgHom_apply, subst_C]

theorem inverseSubst_mul_of_multiplicativeLaw (i : Fin p.N) (he : p.ε i = true) : inverseSubst p i * (1 + C p.T * X i) = -X i := by
  have hsbi : inverseSubst p i = -X i * (1 + C p.T * X i)⁻¹ := by simp [inverseSubst, he]
  rw [hsbi, mul_assoc, mul_comm _ (1 + C p.T * X i), one_add_C_mul_X_mul_inv, mul_one]

theorem inverseSubst_of_not_multiplicativeLaw (i : Fin p.N) (he : ¬ p.ε i = true) : inverseSubst p i = -X i := by simp [inverseSubst, he]

theorem map_mem_henselization_adjoinParams_of_isometry {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {N : ℕ}
    {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {a : Fin N → Ω} (hL : IsImageField P L) (h : Ω ≃ₐ[k] Ω)
    (hiso : ∀ z, ‖h z‖ = ‖z‖) (hfa : ∀ i, h (a i) = a i) (hP' : ∀ f, h (P f) ∈ henselization (normValuation Ω) (adjoinParams L a))
    {x : Ω} (hx : x ∈ henselization (normValuation Ω) (adjoinParams L a)) : h x ∈ henselization (normValuation Ω) (adjoinParams L a) := by
  have h1 := mem_henselization_map h hiso hx
  have hle : adjoinParams L a ≤ (henselizationField (adjoinParams L a)).comap (h : Ω →ₐ[k] Ω) := by
    apply sup_le
    · intro z hz
      show (h : Ω →ₐ[k] Ω) z ∈ henselizationField (adjoinParams L a)
      obtain ⟨f, hf⟩ := (hL z).1 hz
      rw [← hf]; exact mem_henselizationField_iff.2 (hP' f)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show (h : Ω →ₐ[k] Ω) (a i) ∈ henselizationField (adjoinParams L a)
      have : (h : Ω →ₐ[k] Ω) (a i) = a i := hfa i
      rw [this]
      exact le_henselizationField _ ((le_sup_right : IntermediateField.adjoin k (Set.range a) ≤ adjoinParams L a)
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩))
  refine henselization_subset_of_forall_mem (F' := (adjoinParams L a).map (h : Ω →ₐ[k] Ω)) ?_ h1
  intro y hy
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
  rw [← hzy]
  exact mem_henselizationField_iff.1 (hle hz)
end HenselizationField

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem representingAutomorphismPreservesHenselization_of_existsIsometricEvaluation (hEv : ExistsIsometricEvaluation vk) (hInvRepresentsInv : InverseRepresentsInverseDeformation vk) : RepresentingAutomorphismPreservesHenselization vk := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g hEmb hBig hP hL hfin hg hloc hc hm hF hgiso hga hRep
  have hR : η.R = ⊤ := hP.1
  have hT : η.v p.T ≤ 1 := hF.T_le
  obtain ⟨ιN, hιN⟩ := hEv η P L a hEmb hBig hP hL hfin hg
  let ι : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ιN.comp (renameAlgHom e η)
  have hι : IsIsometricEvaluation η P (fun i => a (e i)) ι := by
    refine ⟨fun f' hf' => ?_, fun i hi => ?_, fun F => ?_⟩
    · have : renameAlgHom e η ⟨C f', hf'⟩ = ⟨C f', C_mem_boundedAlgebraicSeriesAlgebra hR hP f'⟩ := Subtype.ext (rename_C _ _)
      simp only [ι, AlgHom.comp_apply, this]; exact hιN.1 _ _
    · have : renameAlgHom e η ⟨X i, hi⟩ = ⟨X (e i), X_mem_boundedAlgebraicSeriesAlgebra hR hP (e i)⟩ := Subtype.ext (rename_X _ _)
      simp only [ι, AlgHom.comp_apply, this]; exact hιN.2.1 _ _
    · simp only [ι, AlgHom.comp_apply]
      rw [hιN.2.2, coe_renameAlgHom_apply, gaussNorm_rename e (isBoundedCoeff_of_mem hP F.2)]
  have hLF : ∀ f, P f ∈ adjoinParams L a := fun f =>
    (le_sup_left : L ≤ adjoinParams L a) ((hL (P f)).2 ⟨f, rfl⟩)
  have haF : ∀ i, a i ∈ adjoinParams L a := fun i =>
    (le_sup_right : IntermediateField.adjoin k (Set.range a) ≤ adjoinParams L a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have hfw : ∀ f, g (P f) ∈ henselization (normValuation Ω) (adjoinParams L a) := by
    intro f
    rw [hRep.2 ι hι f (hRep.1 f)]
    exact expansion_mem_henselization hR hP hc hm hF ι hι.2.2 (fun f h _ => by rw [hι.1]; exact hLF f)
      (fun i h => by rw [hι.2.1]; exact haF _) f
  have hRI' := hInvRepresentsInv η P L a R₀ S p e g hEmb hBig hP hL hfin hg hloc hc hm hF hgiso hga hRep
  have hbw : ∀ f, g.symm (P f) ∈ henselization (normValuation Ω) (adjoinParams L a) := by
    intro f
    rw [hRI'.2 ι hι f (hRI'.1 f)]
    let ψ : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ι.comp (inverseSubstOnBoundedAlgebraic hR hT)
    have hψ : ∀ x, ‖ψ x‖ = gaussNorm η x.1 := fun x => by
      simp only [ψ, AlgHom.comp_apply]
      rw [hι.2.2, coe_inverseSubstOnBoundedAlgebraic_apply, gaussNorm_inverseSubstAlgHom hP hT x.2]
    have hψC : ∀ f (h : (C f : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), f ∈ S → ψ ⟨_, h⟩ ∈ adjoinParams L a := by
      intro f h _
      have : inverseSubstOnBoundedAlgebraic hR hT ⟨C f, h⟩ = ⟨C f, h⟩ := Subtype.ext (by rw [coe_inverseSubstOnBoundedAlgebraic_apply]; exact inverseSubstAlgHom_C f)
      simp only [ψ, AlgHom.comp_apply, this]
      rw [hι.1]; exact hLF f
    have hψX : ∀ i (h : (X i : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), ψ ⟨_, h⟩ ∈ adjoinParams L a := by
      intro i h
      have hsv : (inverseSubstOnBoundedAlgebraic hR hT ⟨X i, h⟩ : MvPowerSeries (Fin p.N) K) = inverseSubst p i := by
        rw [coe_inverseSubstOnBoundedAlgebraic_apply, inverseSubstAlgHom_apply, subst_X (hasSubst_inverseSubst p)]
      simp only [ψ, AlgHom.comp_apply]
      by_cases he : p.ε i = true
      · have huE : (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) :=
          add_mem (one_mem _) (mul_mem (C_mem_boundedAlgebraicSeriesAlgebra hR hP _) h)
        set uE : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨_, huE⟩
        have hprod : inverseSubstOnBoundedAlgebraic hR hT ⟨X i, h⟩ * uE = -⟨X i, h⟩ := Subtype.ext (by
          show (inverseSubstOnBoundedAlgebraic hR hT ⟨X i, h⟩ : MvPowerSeries (Fin p.N) K) * (1 + C p.T * X i) = -X i
          rw [hsv, inverseSubst_mul_of_multiplicativeLaw i he])
        have hu : uE = 1 + ⟨C p.T, C_mem_boundedAlgebraicSeriesAlgebra hR hP _⟩ * ⟨X i, h⟩ := Subtype.ext rfl
        have hιu : ι uE = 1 + P p.T * a (e i) := by rw [hu, map_add, map_one, map_mul, hι.1, hι.2.1]
        have hne : ι uE ≠ 0 := by
          intro h0
          have h1 := le_gaussNorm_of_mem hP huE 0
          rw [← hι.2.2 uE, h0, norm_zero] at h1
          have : η.v (coeff 0 (1 + C p.T * X i : MvPowerSeries (Fin p.N) K)) = 1 := by
            simp [η.one]
          linarith
        have hval : ι (inverseSubstOnBoundedAlgebraic hR hT ⟨X i, h⟩) = -a (e i) / (1 + P p.T * a (e i)) := by
          rw [← hιu, eq_div_iff hne, ← map_mul, hprod, map_neg, hι.2.1]
        rw [hval]
        exact div_mem (neg_mem (haF _)) (add_mem (one_mem _) (mul_mem (hLF _) (haF _)))
      · have : inverseSubstOnBoundedAlgebraic hR hT ⟨X i, h⟩ = -⟨X i, h⟩ := Subtype.ext (by rw [hsv, inverseSubst_of_not_multiplicativeLaw i he]; rfl)
        rw [this, map_neg, hι.2.1]
        exact neg_mem (haF _)
    have key := expansion_mem_henselization hR hP hc hm hF ψ hψ hψC hψX f
    have e' : inverseSubstOnBoundedAlgebraic hR hT ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = ⟨inverseDeformation p f, hRI'.1 f⟩ :=
      Subtype.ext (by rw [coe_inverseSubstOnBoundedAlgebraic_apply, inverseSubstAlgHom_apply]; exact (inverseDeformation_eq_subst p f).symm)
    simp only [ψ, AlgHom.comp_apply, e'] at key
    exact key
  have hsiso : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
    have := hgiso (g.symm z); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hsfa : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq g).2 (hga i).symm
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact map_mem_henselization_adjoinParams_of_isometry hL g hgiso hga hfw hy
  · intro hx
    exact ⟨g.symm x, map_mem_henselization_adjoinParams_of_isometry hL g.symm hsiso hsfa hbw hx, AlgEquiv.apply_symm_apply g x⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
