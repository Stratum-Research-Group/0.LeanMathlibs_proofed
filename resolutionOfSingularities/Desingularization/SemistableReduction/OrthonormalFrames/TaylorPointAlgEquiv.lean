import Desingularization.SemistableReduction.OrthonormalFrames.PowerSeriesEvaluation
import Desingularization.HahnEmbedding.LeadingTermGraph
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

noncomputable abbrev sumLinearOrder (n n' : ℕ) : LinearOrder (Fin n ⊕ Fin n') :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

theorem exists_algEquiv_eq_evalAt_taylor_and_eq_of_near [Fact p.Prime] [CharP P p] (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (T : TangentSetting p η n n' j)
    (E : BigIsometricExtension k P) :
    (∀ a : Fin n ⊕ Fin n' → E.Q, (∀ m, ‖a m‖ < 1) → ∃ g : E.Q ≃ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
      ∀ x : T.KK, g (E.i x) = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (T.taylor x))) ∧
    ∀ (φ : T.KK →+* E.Q) (c : ℝ), c < 1 → (∀ x, ‖φ x - E.i x‖ ≤ c * ‖x‖) →
      ∀ x, φ x = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => φ (T.ε m) - E.i (T.ε m)) (map (E.i : P →+* E.Q) (T.taylor x)) := by
  let _ := sumLinearOrder n n'
  have : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  have : IsAlgClosed E.Q := E.big.ac
  have : CharP T.KK p := charP_subfield T.KK
  let t : T.KK →+* MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
    (MvPowerSeries.map (E.i : P →+* E.Q)).comp T.taylor
  have ht : ∀ x I, ‖coeff I (t x)‖ ≤ ‖x‖ := by
    intro x I
    simp only [t, RingHom.comp_apply, coeff_map]
    rw [show ‖(E.i : P →+* E.Q) (coeff I (T.taylor x))‖ = ‖coeff I (T.taylor x)‖ from E.iso _]
    exact T.norm_coeff_taylor_le x I
  have htb : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t x) := fun x => ⟨‖x‖, ht x⟩
  have htc : ∀ x, constantCoeff (t x) = E.i x := by
    intro x
    simp only [t, RingHom.comp_apply, constantCoeff_map, T.constantCoeff_taylor]
    rfl
  have hnorm : ∀ x : T.KK, ‖E.i (x : P)‖ = ‖x‖ := fun x => E.iso _
  constructor
  · intro a ha
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    let ev := evalRingHom t htb a ha
    have hev : ∀ x, ‖ev x - E.i x‖ ≤ ρ * ‖x‖ := by
      intro x
      have := norm_evalAt_sub_constantCoeff_le hρ0 hρ1 hρ (ht x)
      rwa [htc] at this
    let f : T.KK →+* E.Q := (E.i : P →+* E.Q).comp T.KK.subtype
    let e := f.rangeRestrictFieldEquiv
    let σ' : f.fieldRange →+* E.Q := ev.comp e.symm.toRingHom
    have hσ : ∀ z : f.fieldRange, z ≠ 0 → ‖σ' z - z‖ < ‖(z : E.Q)‖ := by
      intro z hz
      have hz' : (z : E.Q) = f (e.symm z) := (f.rangeRestrictFieldEquiv_apply_symm_apply z).symm
      have hx0 : e.symm z ≠ 0 := by
        intro h0; apply hz; rw [← e.apply_symm_apply z, h0, map_zero]
      have hpos : 0 < ‖e.symm z‖ := norm_pos_iff.mpr hx0
      rw [hz']
      show ‖ev (e.symm z) - E.i (e.symm z)‖ < ‖E.i (e.symm z : P)‖
      rw [hnorm]
      calc _ ≤ ρ * ‖e.symm z‖ := hev _
        _ < 1 * ‖e.symm z‖ := mul_lt_mul_of_pos_right hρ1 hpos
        _ = ‖e.symm z‖ := one_mul _
    obtain ⟨r, hr1, hr2⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv E.Q E.big.sph f.fieldRange σ' hσ
    have hkey : ∀ x : T.KK, r (E.i x) = ev x := by
      intro x
      have h := hr2 (e x)
      rw [show ((e x : f.fieldRange) : E.Q) = E.i x from rfl] at h
      rw [h]
      show ev (e.symm (e x)) = ev x
      rw [RingEquiv.symm_apply_apply]
    have hcomm : ∀ c : k, r (algebraMap k E.Q c) = algebraMap k E.Q c := by
      intro c
      have hc : algebraMap k P c ∈ T.P₀ := T.P₀_k c
      have h1 : algebraMap k E.Q c = E.i (⟨algebraMap k P c, T.le₂ (T.le₁ hc)⟩ : T.KK) :=
        (E.i.commutes c).symm
      rw [h1, hkey]
      show Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (T.taylor ⟨algebraMap k P c, T.le₂ (T.le₁ hc)⟩)) = _
      rw [taylor_eq_C_of_mem_perfectField T _ hc, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
      rfl
    refine ⟨AlgEquiv.ofRingEquiv (f := r) hcomm, ?_, ?_⟩
    · intro z hz
      exact hr1 z hz
    · intro x
      exact hkey x
  · intro φ c hc hφ
    have hc0 : 0 ≤ c := by
      simpa using hφ 1
    have hε1 : ∀ m, ‖T.ε m‖ ≤ 1 := fun m =>
      (T.opbK.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m
    set z : Fin n ⊕ Fin n' → E.Q := fun m => φ (T.ε m) - E.i (T.ε m) with hzdef
    have hz : ∀ m, ‖z m‖ ≤ c := fun m =>
      (hφ _).trans (mul_le_of_le_one_right hc0 (hε1 m))
    have hz1 : ∀ m, ‖z m‖ < 1 := fun m => lt_of_le_of_lt (hz m) hc
    let ev := evalRingHom t htb z hz1
    have hev : ∀ x, ‖ev x - E.i x‖ ≤ c * ‖x‖ := by
      intro x
      have := norm_evalAt_sub_constantCoeff_le hc0 hc hz (ht x)
      rwa [htc] at this
    have hevε : ∀ m, ev (T.ε m) = φ (T.ε m) := by
      intro m
      show Desingularization.NonarchimedeanAnalysis.evalTsum z (t (T.ε m)) = _
      have h1 : t (T.ε m) = C (E.i (T.ε m)) + X m := by
        simp only [t, RingHom.comp_apply, T.taylor_ambientCoords, map_add, map_C, map_X]
        rfl
      rw [h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, hzdef]
      ring
    have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := by
      intro x
      have h := IsUltrametricDist.norm_add_le_max (φ x - E.i x) (E.i x)
      rw [sub_add_cancel, hnorm] at h
      refine h.trans (max_le ((hφ x).trans ?_) le_rfl)
      exact mul_le_of_le_one_left (norm_nonneg _) hc.le
    have hdist : ∀ x, ‖ev x - φ x‖ ≤ c * ‖x‖ := by
      intro x
      have h := IsUltrametricDist.norm_add_le_max (ev x - E.i x) (-(φ x - E.i x))
      rw [norm_neg, show ev x - E.i x + -(φ x - E.i x) = ev x - φ x by ring] at h
      exact h.trans (max_le (hev x) (hφ x))
    have heq := (hUU T.KK (Fin n ⊕ Fin n') T.ε T.opbK E.Q φ hφle).1 ev c hc hdist hevε
    intro x
    rw [← heq]
    rfl

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries
