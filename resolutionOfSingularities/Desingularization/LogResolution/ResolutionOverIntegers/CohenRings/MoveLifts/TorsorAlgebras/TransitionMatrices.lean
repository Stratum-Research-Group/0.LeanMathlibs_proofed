import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GluingMatrixCoefficients
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem existsTransitionMatrices (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsTransitionMatrices Vp Λ kb := by
  classical
  intro hJL hMI hJI red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V hX hG hπ hFp hN hp hBase hExistsWittBase hAC hStd m L hhb
  obtain ⟨-, hchar, -⟩ := id hExistsWittBase
  choose w hw using hhb
  have hJP : ∀ a a', HasLocalTransitionMatrix (L a) (L a') := fun a a' R h1 h2 h3 => by
    obtain ⟨d, Jn, mm, ww, hd, ⟨a₀, hda, hUa, -⟩, hJn, hJ⟩ :=
      hJL K₀ KV p kb red t F₀ N X' V O Vp hN hp hBase hExistsWittBase hAC hStd _ _ _ _ R (L a).tauData (L a').tauData h1 h2 h3
    exact ⟨d, Jn, mm, ww, hd, ⟨a₀, hda, hUa⟩, hJn, hJ⟩
  have hMP : ∀ a a', UniqueCloseMatrixModMonomial (L a) (L a') := fun a a' P j₁ τ₁ j₂ τ₂ β β' β'' hP h1 h2 h3 h4 =>
    hMI K₀ KV p kb red t F₀ N X' V O Vp hN hp hBase hExistsWittBase hAC hStd _ _ _ _ (L a).tauData (L a').tauData P j₁ τ₁ j₂ τ₂ β β' β''
      hP h1 h2 h3 h4
  have hpart := fun a' a => exists_homogeneous_partition_of_unity (L a) (L a') (hw a) (hw a') hG hπ (hJP a a')
  choose K s c₀ c hc hrel using hpart
  obtain ⟨M'', hM''⟩ : ∃ M'' : ℕ, ∀ a' a, (s a' a).sup (fun W => W.n') + (∑ i, TD.α i) + K a' a ≤ M'' :=
    ⟨Finset.univ.sup (fun q : Fin m × Fin m => (s q.1 q.2).sup (fun W => W.n') + (∑ i, TD.α i) + K q.1 q.2),
      fun a' a => Finset.le_sup (f := fun q : Fin m × Fin m =>
        (s q.1 q.2).sup (fun W => W.n') + (∑ i, TD.α i) + K q.1 q.2) (Finset.mem_univ (a', a))⟩
  obtain ⟨T, hTK⟩ : ∃ T : Fin m → Fin m → ℕ, ∀ a' a, T a' a + K a' a = M'' :=
    ⟨fun a' a => M'' - K a' a, fun a' a => Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) (hM'' a' a))⟩
  have hT1 : ∀ a' a, ∀ W ∈ s a' a, W.n' + ∑ i, TD.α i ≤ T a' a := fun a' a W hW => by
    have h1 : W.n' ≤ (s a' a).sup (fun W => W.n') := Finset.le_sup (f := fun W => W.n') hW
    have h2 := hM'' a' a
    have h3 := hTK a' a
    omega
  obtain ⟨r, hrd, hro⟩ : ∃ r : ∀ a' a, Matrix (Fin (L a').tauData.cB.n) (Fin (L a).tauData.cB.n) (L a').doubleChart.D.Rb,
      (∀ a, r a a = (tiltChartAlgebraInclusion (L a).doubleChart (L a).doubleChart.hb) ^ M'' • (1 : Matrix (Fin (L a).tauData.cB.n) (Fin (L a).tauData.cB.n) (L a).doubleChart.D.Rb)) ∧
      ∀ a' a, a' ≠ a → r a' a = gluingMatrix (L a) (L a') (K a' a) (s a' a) (c a' a) (T a' a) :=
    ⟨fun a' a => if h : a' = a then (by subst h; exact (tiltChartAlgebraInclusion (L a').doubleChart (L a').doubleChart.hb) ^ M'' • (1 : Matrix (Fin (L a').tauData.cB.n) (Fin (L a').tauData.cB.n) (L a').doubleChart.D.Rb))
      else gluingMatrix (L a) (L a') (K a' a) (s a' a) (c a' a) (T a' a),
      fun a => by
        dsimp only
        split_ifs with h
        · rfl
        · exact absurd rfl h,
      fun a' a h => by dsimp only; exact dif_neg h⟩
  refine ⟨r, M'', ?_, ?_, ?_⟩
  · intro a x hx
    rw [hrd a, show x = tiltChartAlgebraInclusion (L a).doubleChart (L a).doubleChart.hb from Subtype.ext hx]
  · intro a' a w' hw' i k
    have hw0 : w' = w a := eq_of_mem_piece_of_ne_zero _ (L a).doubleChart.hb_ne hw' (hw a)
    subst hw0
    by_cases h : a' = a
    · subst h
      rw [hrd a', Matrix.smul_apply, Matrix.one_apply]
      split_ifs
      · simp only [smul_eq_mul, mul_one, Subalgebra.coe_pow, coe_tiltChartAlgebraInclusion]; exact pow_mem_piece _ hw' M''
      · simp only [smul_zero, ZeroMemClass.coe_zero]; exact zero_mem _
    · rw [hro a' a h, ← hTK a' a]
      exact coe_gluingMatrix_mem_piece (L a) (L a') (hw a) (hw a') (K a' a) (s a' a) (c a' a) (hc a' a) (T a' a)
        (fun W hW => le_trans (Nat.le_add_right _ _) (hT1 a' a W hW)) i k
  · intro a' a φ' hπ0 hπ1 hDL x hx
    by_cases h : a' = a
    · subst h
      have hxu : IsUnit (φ' x) := by
        rw [show x = tiltChartAlgebraInclusion (L a').doubleChart (L a').doubleChart.hb from Subtype.ext hx]
        exact isUnit_iff_exists_inv'.2 ⟨φ' (denominatorInv (L a').doubleChart), by rw [← map_mul, tiltDenominatorInv_mul, map_one]⟩
      refine ⟨fun hv => absurd (v_eq_one_of_isUnit Vp hxu) hv, ?_⟩
      intro φ hAg P j τ j' τ' hP hL1 hL2 hU1 hU2 β
      have hJ := hJI K₀ KV p kb red t F₀ N X' V O Vp hN hp hBase hExistsWittBase hAC hStd _ _ (L a').tauData
      refine isClose_of_jacobian_congruence (L a') (L a') hJ hAC P j τ j' τ' hL1 hL2 (by simp) _ _ (fun i => ?_)
      rw [hrd a', show x = tiltChartAlgebraInclusion (L a').doubleChart (L a').doubleChart.hb from Subtype.ext hx]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_one, pow_zero, one_mul]
      have e1 : ∑ k, φ' (tiltChartAlgebraInclusion (L a').doubleChart (L a').doubleChart.hb ^ M'' * if i = k then 1 else 0) * β k =
          φ' (tiltChartAlgebraInclusion (L a').doubleChart (L a').doubleChart.hb) ^ M'' * β i := by
        rw [Finset.sum_eq_single i (fun k _ hk => by rw [if_neg (Ne.symm hk)]; simp) (by simp), if_pos rfl,
          mul_one, map_pow]
      have e2 : ∑ k, WittVector.constantCoeff (j (if i = k then 1 else 0)) *
          (φ' (tiltChartAlgebraInclusion (L a').doubleChart (L a').doubleChart.hb) ^ M'' * β k) = φ' (tiltChartAlgebraInclusion (L a').doubleChart (L a').doubleChart.hb) ^ M'' * β i := by
        rw [Finset.sum_eq_single i (fun k _ hk => by rw [if_neg (Ne.symm hk)]; simp) (by simp), if_pos rfl]
        simp
      rw [e1, e2, sub_self]; exact zero_mem _
    · refine ⟨fun hv i k => ?_, ?_⟩
      · rw [hro a' a h]
        exact map_gluingMatrix_mem_span_uniformizer (L a) (L a') (K a' a) (s a' a) (c a' a) (T a' a) (hT1 a' a) φ' hDL x hx hv i k
      · intro φ hAg P j τ j' τ' hP hL1 hL2 hU1 _ β
        rw [hro a' a h]
        have := gluingMatrix_close_of_power_eq (L a) (L a') (K a' a) (s a' a) (c₀ a' a) (c a' a) (hrel a' a) (T a' a)
          (fun W hW => le_trans (Nat.le_add_right _ _) (hT1 a' a W hW)) hAC (hMP a a') φ' hπ1 hDL x hx φ hAg
          P j τ j' τ' hP hL1 hL2 hU1 β
        rwa [hTK a' a] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

theorem existsTransitionMatrices {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : ChartGluingConditions.ExistsTransitionMatrices Vp Λ kb :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices.existsTransitionMatrices Vp Λ kb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
