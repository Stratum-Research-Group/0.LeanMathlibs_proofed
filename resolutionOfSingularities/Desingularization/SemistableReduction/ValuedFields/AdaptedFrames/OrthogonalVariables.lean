import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeriesSubalgebra
open MvPowerSeries Topology
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

noncomputable def restrictBounded {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type}
    (F0 : MvPowerSeries σ P →+* MvPowerSeries σ P) (h : ∀ f, IsBounded f → IsBounded (F0 f)) :
    bounded σ P →+* bounded σ P where
  toFun f := ⟨F0 f, h f f.2⟩
  map_one' := Subtype.ext (map_one F0)
  map_mul' a b := Subtype.ext (map_mul F0 (a : MvPowerSeries σ P) b)
  map_zero' := Subtype.ext (map_zero F0)
  map_add' a b := Subtype.ext (map_add F0 (a : MvPowerSeries σ P) b)

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j)

theorem smul_X [CompleteSpace P] (g : P ≃ₐ[k] P) (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P)
    (σ : Fin j → series j P) (hg : ∀ x, ‖g x‖ = ‖x‖) (hτ : ∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0)
    (hdet : ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1) (hσ : IsAutomorphism σ)
    (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (htay : ∀ h, subst τ (map (g : P →+* P) (T.taylorExpansion ⟨η h, T.L_le h⟩)) = T.taylorExpansion ⟨η h, T.L_le h⟩)
    (hst : ∀ i, subst τ (map (g : P →+* P) (T.st i)) = subst T.st (σ i)) :
    ∃ H : taylorValuationRing T ≃+* taylorValuationRing T, (∀ f, ‖H f‖ = ‖f‖) ∧
      ∀ f, ((H f : bounded (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P) =
        subst τ (map (g : P →+* P) ((f : bounded (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P)) := by
  have hτI : IntegralSubring τ := ⟨fun i I => (hτ i).1 I, fun i => (hτ i).2⟩
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτI.2
  have hσI := isAutomorphism_integralSubst hσ hσ0
  have hg' : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖ := hg
  let F0 : MvPowerSeries (Fin n ⊕ Fin n') P →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (substAlgHom hsτ).toRingHom.comp (MvPowerSeries.map (g : P →+* P))
  have hF0 : ∀ f, F0 f = subst τ (map (g : P →+* P) f) := fun f => substAlgHom_apply hsτ _
  let Hb := restrictBounded F0 fun f hf => by rw [hF0]; exact hasBoundedCoeffs_subst hτI (hasBoundedCoeffs_map _ hg' hf)
  have hHb : ∀ f, (Hb f : MvPowerSeries (Fin n ⊕ Fin n') P) =
      subst τ (map (g : P →+* P) (f : MvPowerSeries _ P)) := fun f => hF0 _
  have hiso : ∀ f, ‖Hb f‖ = ‖f‖ := fun f => by
    rw [boundedNorm_def, boundedNorm_def, hHb, supNorm_subst_eq hτI hdet (hasBoundedCoeffs_map _ hg' f.2), supNorm_map _ hg']
  have key := subst_map_substSeries T hτI.2 (g : P →+* P) hσ0 hst
  have hgs : ∀ x, ‖(g.symm : P →+* P) x‖ = ‖x‖ := fun x => by
    have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  obtain ⟨H, hH⟩ := action_equiv (structureMapRing T) (comparisonMapField T) Hb hiso
    (fun h => Subtype.ext (by rw [hHb, fieldHom_apply, coe_ringHom]; exact htay h))
    (fun c => ⟨⟨subst σ (map (g : P →+* P) (c : series j P)), hasBoundedCoeffs_subst hσI.1 (hasBoundedCoeffs_map _ hg' c.2)⟩,
      Subtype.ext (by rw [hHb, coe_sectionHom, coe_sectionHom, key])⟩)
    (fun c' => by
      obtain ⟨c0, hc0, hc0'⟩ := subst_surjective hσI.1 hσI.2 c'.2
      refine ⟨⟨map (g.symm : P →+* P) c0, hasBoundedCoeffs_map _ hgs hc0⟩, Subtype.ext ?_⟩
      rw [hHb, coe_sectionHom, coe_sectionHom, key]
      have hmm : map (g : P →+* P) (map (g.symm : P →+* P) c0) = c0 := by
        ext I; rw [coeff_map, coeff_map]; exact AlgEquiv.apply_symm_apply g _
      show subst T.st (subst σ (map (g : P →+* P) (map (g.symm : P →+* P) c0))) = _
      rw [hmm, hc0'])
  exact ⟨H, fun f => by show ‖(H f : bounded (Fin n ⊕ Fin n') P)‖ = ‖(f : bounded (Fin n ⊕ Fin n') P)‖; rw [hH]; exact hiso f,
    fun f => by rw [hH, hHb]⟩

section
variable (hTay : Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p)

theorem isOrthogonal_X (hO : T.orthogonalComplement) (hBig : LargeAction k P) (s : ℕ) (m : Fin s → seriesAlgebra T)
    (hm1 : ∀ i, ‖(m i : P)‖ ≤ 1)
    (horth : ∀ c : Fin s → P, (∀ i, c i ∈ T.K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * m i‖)
    (c : Fin s → bounded (Fin j) P) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖∑ i, valuationRingToRing T (c i) * algebraToRing T hTay (m i)‖ ≤ ρ ↔ ∀ i, supNorm (c i : series j P) ≤ ρ := by
  let eR : taylorValuationRing T →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (bounded (Fin n ⊕ Fin n') P).val.toRingHom.comp (taylorValuationRing T).subtype
  have hnorm : ∀ f : taylorValuationRing T, ‖f‖ = supNorm (eR f) := fun f => rfl
  have hsum : eR (∑ i, valuationRingToRing T (c i) * algebraToRing T hTay (m i)) =
      ∑ i, subst T.st (c i : series j P) * T.taylorExpansion ⟨m i, subalgebra_le T (m i).2⟩ := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; show ((structureMapRing T (c i) : bounded (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P) * _ = _; rw [coe_sectionHom]; rfl
  constructor
  · intro h i
    have := hO s (fun i => ⟨m i, subalgebra_le T (m i).2⟩) (fun i => ⟨(m i).2, hm1 i⟩) horth (extendedIdeal hBig)
      (fun i => (c i : series j P)) (fun i => (c i).2) i
    rw [hnorm, hsum] at h
    refine this.trans (le_of_eq_of_le ?_ h)
    congr 1
  · intro h
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun i _ => ?_
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖valuationRingToRing T (c i)‖ = supNorm (c i : series j P) := by
      show supNorm (((structureMapRing T (c i) : bounded (Fin n ⊕ Fin n') P) : MvPowerSeries (Fin n ⊕ Fin n') P)) = _
      rw [coe_sectionHom]; exact T.st_iso _ (c i).2
    have h2 : ‖algebraToRing T hTay (m i)‖ ≤ 1 := by
      show ‖comparisonMapRing T ⟨m i, subalgebra_le T (m i).2⟩‖ ≤ 1
      exact (norm_ringHom_le T _).trans (hm1 i)
    rw [h1]
    calc supNorm (c i : series j P) * ‖algebraToRing T hTay (m i)‖ ≤ ρ * 1 :=
          mul_le_mul (h i) h2 (norm_nonneg _) hρ
      _ = ρ := mul_one ρ

end
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra
