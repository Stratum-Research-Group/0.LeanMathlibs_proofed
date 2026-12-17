import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.GroupInverseBoundedSeries
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries Desingularization.SemistableReduction.CubeTranslations.Henselization
universe u

namespace Henselization
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : LocalPresentation k K}

theorem groupInverseSubstAlgHom_C (f : K) : groupInverseSubstAlgHom p (C f) = C f := by
  rw [groupInverseSubstAlgHom_apply, subst_C]

theorem groupInverseSubst_mul_of_multiplicative (i : Fin p.N) (he : p.ε i = true) : groupInverseSubst p i * (1 + C p.T * X i) = -X i := by
  have hsbi : groupInverseSubst p i = -X i * (1 + C p.T * X i)⁻¹ := by simp [groupInverseSubst, he]
  rw [hsbi, mul_assoc, mul_comm _ (1 + C p.T * X i), one_add_C_mul_X_mul_inv, mul_one]

theorem groupInverseSubst_of_not_multiplicative (i : Fin p.N) (he : ¬ p.ε i = true) : groupInverseSubst p i = -X i := by simp [groupInverseSubst, he]

theorem map_mem_henselization_of_isometry {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {N : ℕ}
    {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {a : Fin N → Ω} (hL : IsImageField P L) (h : Ω ≃ₐ[k] Ω)
    (hiso : ∀ z, ‖h z‖ = ‖z‖) (hfa : ∀ i, h (a i) = a i) (hP' : ∀ f, h (P f) ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple L a))
    {x : Ω} (hx : x ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple L a)) : h x ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple L a) := by
  have h1 := map_mem_henselization_map_of_isometry h hiso hx
  have hle : adjoinTuple L a ≤ (henselization (adjoinTuple L a)).comap (h : Ω →ₐ[k] Ω) := by
    apply sup_le
    · intro z hz
      show (h : Ω →ₐ[k] Ω) z ∈ henselization (adjoinTuple L a)
      obtain ⟨f, hf⟩ := (hL z).1 hz
      rw [← hf]; exact mem_henselization.2 (hP' f)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show (h : Ω →ₐ[k] Ω) (a i) ∈ henselization (adjoinTuple L a)
      have : (h : Ω →ₐ[k] Ω) (a i) = a i := hfa i
      rw [this]
      exact le_henselization _ ((le_sup_right : IntermediateField.adjoin k (Set.range a) ≤ adjoinTuple L a)
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩))
  refine henselization_subset_of_subset_henselization (F' := (adjoinTuple L a).map (h : Ω →ₐ[k] Ω)) ?_ h1
  intro y hy
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
  rw [← hzy]
  exact mem_henselization.1 (hle hz)
end Henselization

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem representingAutPreservesHenselization_of_isometricEvaluationExists (hEv : IsometricEvaluationExists k) (hInvRepresentsInv : InverseAutRepresentsInverse k) : RepresentingAutPreservesHenselization k := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g hEmb hBig hP hL hfin hg hloc hc hm hF hgiso hga hRep
  have hR : η.R = ⊤ := hP.1
  have hT : η.v p.T ≤ 1 := hF.T_le
  obtain ⟨ιN, hιN⟩ := hEv η P L a hEmb hBig hP hL hfin hg
  let ι : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ιN.comp (renameBounded e η)
  have hι : IsIsometricEvaluation η P (fun i => a (e i)) ι := by
    refine ⟨fun f' hf' => ?_, fun i hi => ?_, fun F => ?_⟩
    · have : renameBounded e η ⟨C f', hf'⟩ = ⟨C f', C_mem_boundedAlgebraicSeriesAlgebra hR hP f'⟩ := Subtype.ext (rename_C _ _)
      simp only [ι, AlgHom.comp_apply, this]; exact hιN.1 _ _
    · have : renameBounded e η ⟨X i, hi⟩ = ⟨X (e i), X_mem_boundedAlgebraicSeriesAlgebra hR hP (e i)⟩ := Subtype.ext (rename_X _ _)
      simp only [ι, AlgHom.comp_apply, this]; exact hιN.2.1 _ _
    · simp only [ι, AlgHom.comp_apply]
      rw [hιN.2.2, coe_renameBounded, gaussNorm_rename e (boundedCoeffs_of_mem hP F.2)]
  have hLF : ∀ f, P f ∈ adjoinTuple L a := fun f =>
    (le_sup_left : L ≤ adjoinTuple L a) ((hL (P f)).2 ⟨f, rfl⟩)
  have haF : ∀ i, a i ∈ adjoinTuple L a := fun i =>
    (le_sup_right : IntermediateField.adjoin k (Set.range a) ≤ adjoinTuple L a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have hfw : ∀ f, g (P f) ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple L a) := by
    intro f
    rw [hRep.2 ι hι f (hRep.1 f)]
    exact map_expand_mem_henselization hR hP hc hm hF ι hι.2.2 (fun f h _ => by rw [hι.1]; exact hLF f)
      (fun i h => by rw [hι.2.1]; exact haF _) f
  have hRI' := hInvRepresentsInv η P L a R₀ S p e g hEmb hBig hP hL hfin hg hloc hc hm hF hgiso hga hRep
  have hbw : ∀ f, g.symm (P f) ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple L a) := by
    intro f
    rw [hRI'.2 ι hι f (hRI'.1 f)]
    let ψ : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ι.comp (groupInverseOnBoundedSeries hR hT)
    have hψ : ∀ x, ‖ψ x‖ = gaussNorm η x.1 := fun x => by
      simp only [ψ, AlgHom.comp_apply]
      rw [hι.2.2, coe_groupInverseOnBoundedSeries, gaussNorm_groupInverseSubstAlgHom hP hT x.2]
    have hψC : ∀ f (h : (C f : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), f ∈ S → ψ ⟨_, h⟩ ∈ adjoinTuple L a := by
      intro f h _
      have : groupInverseOnBoundedSeries hR hT ⟨C f, h⟩ = ⟨C f, h⟩ := Subtype.ext (by rw [coe_groupInverseOnBoundedSeries]; exact groupInverseSubstAlgHom_C f)
      simp only [ψ, AlgHom.comp_apply, this]
      rw [hι.1]; exact hLF f
    have hψX : ∀ i (h : (X i : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), ψ ⟨_, h⟩ ∈ adjoinTuple L a := by
      intro i h
      have hsv : (groupInverseOnBoundedSeries hR hT ⟨X i, h⟩ : MvPowerSeries (Fin p.N) K) = groupInverseSubst p i := by
        rw [coe_groupInverseOnBoundedSeries, groupInverseSubstAlgHom_apply, subst_X (hasSubst_groupInverseSubst p)]
      simp only [ψ, AlgHom.comp_apply]
      by_cases he : p.ε i = true
      · have huE : (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) :=
          add_mem (one_mem _) (mul_mem (C_mem_boundedAlgebraicSeriesAlgebra hR hP _) h)
        set uE : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨_, huE⟩
        have hprod : groupInverseOnBoundedSeries hR hT ⟨X i, h⟩ * uE = -⟨X i, h⟩ := Subtype.ext (by
          show (groupInverseOnBoundedSeries hR hT ⟨X i, h⟩ : MvPowerSeries (Fin p.N) K) * (1 + C p.T * X i) = -X i
          rw [hsv, groupInverseSubst_mul_of_multiplicative i he])
        have hu : uE = 1 + ⟨C p.T, C_mem_boundedAlgebraicSeriesAlgebra hR hP _⟩ * ⟨X i, h⟩ := Subtype.ext rfl
        have hιu : ι uE = 1 + P p.T * a (e i) := by rw [hu, map_add, map_one, map_mul, hι.1, hι.2.1]
        have hne : ι uE ≠ 0 := by
          intro h0
          have h1 := le_gaussNorm_of_mem hP huE 0
          rw [← hι.2.2 uE, h0, norm_zero] at h1
          have : η.v (coeff 0 (1 + C p.T * X i : MvPowerSeries (Fin p.N) K)) = 1 := by
            simp [η.one]
          linarith
        have hval : ι (groupInverseOnBoundedSeries hR hT ⟨X i, h⟩) = -a (e i) / (1 + P p.T * a (e i)) := by
          rw [← hιu, eq_div_iff hne, ← map_mul, hprod, map_neg, hι.2.1]
        rw [hval]
        exact div_mem (neg_mem (haF _)) (add_mem (one_mem _) (mul_mem (hLF _) (haF _)))
      · have : groupInverseOnBoundedSeries hR hT ⟨X i, h⟩ = -⟨X i, h⟩ := Subtype.ext (by rw [hsv, groupInverseSubst_of_not_multiplicative i he]; rfl)
        rw [this, map_neg, hι.2.1]
        exact neg_mem (haF _)
    have key := map_expand_mem_henselization hR hP hc hm hF ψ hψ hψC hψX f
    have e' : groupInverseOnBoundedSeries hR hT ⟨p.τ f, expand_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = ⟨inverseSeries p f, hRI'.1 f⟩ :=
      Subtype.ext (by rw [coe_groupInverseOnBoundedSeries, groupInverseSubstAlgHom_apply]; exact (inverseSeries_eq_subst p f).symm)
    simp only [ψ, AlgHom.comp_apply, e'] at key
    exact key
  have hsiso : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
    have := hgiso (g.symm z); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hsfa : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq g).2 (hga i).symm
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact map_mem_henselization_of_isometry hL g hgiso hga hfw hy
  · intro hx
    exact ⟨g.symm x, map_mem_henselization_of_isometry hL g.symm hsiso hsfa hbw hx, AlgEquiv.apply_symm_apply g x⟩

end Desingularization.SemistableReduction.CubeTranslations
