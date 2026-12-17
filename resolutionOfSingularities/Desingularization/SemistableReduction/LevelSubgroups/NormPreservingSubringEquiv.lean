import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionTaylorSubring
open MvPowerSeries Topology
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring

noncomputable def restrictBounded {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type}
    (F0 : MvPowerSeries σ P →+* MvPowerSeries σ P) (h : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F0 f)) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ P where
  toFun f := ⟨F0 f, h f f.2⟩
  map_one' := Subtype.ext (map_one F0)
  map_mul' a b := Subtype.ext (map_mul F0 (a : MvPowerSeries σ P) b)
  map_zero' := Subtype.ext (map_zero F0)
  map_add' a b := Subtype.ext (map_add F0 (a : MvPowerSeries σ P) b)

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.SemistableReduction.AffinoidFrames.TangentSetting p η n n' j)

theorem exists_normPreserving_ringEquiv_substTaylorSubring [CompleteSpace P] (g : P ≃ₐ[k] P) (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : ∀ x, ‖g x‖ = ‖x‖) (hτ : ∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0)
    (hdet : ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (htay : ∀ h, subst τ (map (g : P →+* P) (T.taylor ⟨η h, T.L_le h⟩)) = T.taylor ⟨η h, T.L_le h⟩)
    (hst : ∀ i, subst τ (map (g : P →+* P) (T.st i)) = subst T.st (σ i)) :
    ∃ H : substTaylorSubring T ≃+* substTaylorSubring T, (∀ f, ‖H f‖ = ‖f‖) ∧
      ∀ f, ((H f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P) =
        subst τ (map (g : P →+* P) ((f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P)) := by
  have hτI : Desingularization.PolydiscAutomorphisms.SubstitutionInverse.IsIntegralZeroConst τ := ⟨fun i I => (hτ i).1 I, fun i => (hτ i).2⟩
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτI.2
  have hσI := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hσ hσ0
  have hg' : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖ := hg
  let F0 : MvPowerSeries (Fin n ⊕ Fin n') P →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (MvPowerSeries.substAlgHom hsτ).toRingHom.comp (MvPowerSeries.map (g : P →+* P))
  have hF0 : ∀ f, F0 f = subst τ (map (g : P →+* P) f) := fun f => MvPowerSeries.substAlgHom_apply hsτ _
  let Hb := restrictBounded F0 fun f hf => by rw [hF0]; exact Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_subst hτI (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_map _ hg' hf)
  have hHb : ∀ f, (Hb f : MvPowerSeries (Fin n ⊕ Fin n') P) =
      subst τ (map (g : P →+* P) (f : MvPowerSeries _ P)) := fun f => hF0 _
  have hiso : ∀ f, ‖Hb f‖ = ‖f‖ := fun f => by
    rw [Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_boundedSeries_eq_supNorm, Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_boundedSeries_eq_supNorm, hHb, Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_subst_eq hτI hdet (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_map _ hg' f.2), Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_map _ hg']
  have key := subst_map_subst_toDisc T hτI.2 (g : P →+* P) hσ0 hst
  have hgs : ∀ x, ‖(g.symm : P →+* P) x‖ = ‖x‖ := fun x => by
    have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  obtain ⟨H, hH⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_ringEquiv_imagesClosure_of_isometry (substBounded T) (baseFieldTaylorBounded T) Hb hiso
    (fun h => Subtype.ext (by rw [hHb, baseFieldTaylorBounded_apply, coe_ambientTaylorBounded]; exact htay h))
    (fun c => ⟨⟨subst σ (map (g : P →+* P) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_subst hσI.1 (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_map _ hg' c.2)⟩,
      Subtype.ext (by rw [hHb, coe_substBounded, coe_substBounded, key])⟩)
    (fun c' => by
      obtain ⟨c0, hc0, hc0'⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_hasBoundedCoeffs_subst_eq hσI.1 hσI.2 c'.2
      refine ⟨⟨map (g.symm : P →+* P) c0, Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_map _ hgs hc0⟩, Subtype.ext ?_⟩
      rw [hHb, coe_substBounded, coe_substBounded, key]
      have hmm : map (g : P →+* P) (map (g.symm : P →+* P) c0) = c0 := by
        ext I; rw [coeff_map, coeff_map]; exact AlgEquiv.apply_symm_apply g _
      show subst T.st (subst σ (map (g : P →+* P) (map (g.symm : P →+* P) c0))) = _
      rw [hmm, hc0'])
  exact ⟨H, fun f => by show ‖(H f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P)‖ = ‖(f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P)‖; rw [hH]; exact hiso f,
    fun f => by rw [hH, hHb]⟩

section
variable (hTay : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p)

theorem norm_sum_le_iff_of_orthogonal (hO : T.OrthonormalPreserved) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (s : ℕ) (m : Fin s → generatedClosedSubring T)
    (hm1 : ∀ i, ‖(m i : P)‖ ≤ 1)
    (horth : ∀ c : Fin s → P, (∀ i, c i ∈ T.K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * m i‖)
    (c : Fin s → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖∑ i, boundedToSubstTaylor T (c i) * closedSubringToSubstTaylor T hTay (m i)‖ ≤ ρ ↔ ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ρ := by
  let eR : substTaylorSubring T →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P).val.toRingHom.comp (substTaylorSubring T).subtype
  have hnorm : ∀ f : substTaylorSubring T, ‖f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (eR f) := fun f => rfl
  have hsum : eR (∑ i, boundedToSubstTaylor T (c i) * closedSubringToSubstTaylor T hTay (m i)) =
      ∑ i, subst T.st (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * T.taylor ⟨m i, mem_ambientField_of_mem_generatedClosedSubring T (m i).2⟩ := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; show ((substBounded T (c i) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P) * _ = _; rw [coe_substBounded]; rfl
  constructor
  · intro h i
    have := hO s (fun i => ⟨m i, mem_ambientField_of_mem_generatedClosedSubring T (m i).2⟩) (fun i => ⟨(m i).2, hm1 i⟩) horth (reflExtension hBig)
      (fun i => (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun i => (c i).2) i
    rw [hnorm, hsum] at h
    refine this.trans (le_of_eq_of_le ?_ h)
    congr 1
  · intro h
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun i _ => ?_
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖boundedToSubstTaylor T (c i)‖ = Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      show Desingularization.NonarchimedeanAnalysis.supNorm (((substBounded T (c i) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P)) = _
      rw [coe_substBounded]; exact T.st_iso _ (c i).2
    have h2 : ‖closedSubringToSubstTaylor T hTay (m i)‖ ≤ 1 := by
      show ‖ambientTaylorBounded T ⟨m i, mem_ambientField_of_mem_generatedClosedSubring T (m i).2⟩‖ ≤ 1
      exact (norm_ambientTaylorBounded_le T _).trans (hm1 i)
    rw [h1]
    calc Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ‖closedSubringToSubstTaylor T hTay (m i)‖ ≤ ρ * 1 :=
          mul_le_mul (h i) h2 (norm_nonneg _) hρ
      _ = ρ := mul_one ρ

end
end
end Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring
