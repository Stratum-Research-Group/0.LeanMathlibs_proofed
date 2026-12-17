import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TorusParameter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace TorusParameterExpansion

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (exists_isPowerSeriesEval)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem torusCoord_mem_chartAlgebra {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {j : ℕ} {F : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb K j}
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedChartData F) (i : D.ι) (a : Fin D.r) : D.X a ∈ D.A i := by
  have hmem : (D.CA i).allCoords (Sum.inl a) ∈ D.A i := TiltFrameReduction.RationalModuloUnits.allCoords_mem (D.etale i).1 _
  simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordinates.allCoords, (D.X_eq i).1] using hmem

theorem radiusCoord_mem_chartAlgebra {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {j : ℕ} {F : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb K j}
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedChartData F) (i : D.ι) (m : Fin (D.CA i).m) : (D.CA i).θ m ∈ D.A i := by
  have hmem : (D.CA i).allCoords (Sum.inr (Sum.inl m)) ∈ D.A i := TiltFrameReduction.RationalModuloUnits.allCoords_mem (D.etale i).1 _
  simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordinates.allCoords] using hmem

theorem exists_isOpenMove_scaling_torusCoord {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedChartData A.F) (i : D.ι)
    (hInv : A.F.G.IsGradedSubalgebra (D.A i)) (ζ : TubeTiltPoint Vp A)
    (e : D.A i →+* O) (hval : ∀ x : D.A i, HasValue Vp ζ.1 x (e x))
    (u : Fin D.r → O) {ρ : NNReal} (hρ : ρ < 1) (hu : ∀ a, Vp.v (u a - 1) ≤ ρ)
    (hT0 : e ⟨D.T, D.T_mem i⟩ ≠ 0) (hT1 : Vp.v (e ⟨D.T, D.T_mem i⟩) < 1) :
    ∃ (ζg : TubeTiltPoint Vp A) (g : D.A i →+* O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsOpenMove Vp (D.A i) D.tor ζ.1 ζg.1 ∧
      (∀ x : D.A i, HasValue Vp ζg.1 x (g x)) ∧
      (∀ x, Vp.v (g x - e x) ≤ ρ) ∧ Vp.v (g ⟨D.T, D.T_mem i⟩) = Vp.v (e ⟨D.T, D.T_mem i⟩) ∧
      (∀ a, g ⟨D.X a, torusCoord_mem_chartAlgebra D i a⟩ = e ⟨D.X a, torusCoord_mem_chartAlgebra D i a⟩ * u a) ∧
      (∀ (x : D.A i) l, (x : A.K) ∈ A.F.G.pc l → Vp.v (g x - e x) ≤ ρ) := by
  classical
  obtain ⟨w, s, hwm, hw⟩ := D.X_wt
  have hs : Function.Injective s := by
    intro a a' h
    have h1 := hw a a
    have h2 := hw a a'
    rw [if_pos rfl] at h1
    rw [← h, h1] at h2
    by_contra hne
    rw [if_neg hne] at h2
    exact one_ne_zero h2
  obtain ⟨-, -, h, -⟩ := D.isTor
  have hu1 : ∀ a, Vp.v (u a - 1) < 1 := fun a => lt_of_le_of_lt (hu a) hρ
  let par : Fin D.tor.N → O := fun k => torusParameter s u (Fin.cast h k)
  have hpar : ∀ k, Vp.v (par k) < 1 := fun k => v_torusParameter_lt_one s u hu1 _
  have hparρ : ∀ k, Vp.v (par k) ≤ ρ := fun k => v_torusParameter_le s u hu _
  obtain ⟨ψ, hψ⟩ := exists_isPowerSeriesEval Vp par hpar
  have hco := hasCoeffsIn_chartAlgebra_torusPres_expansion A D i hInv
  let g : D.A i →+* O := ψ.comp ((MvPowerSeries.map e).comp (expansionIn (D.A i) D.tor hco))
  obtain ⟨h', htv⟩ := eval_map_expansionIn_mul_prod_of_isTorusPres A.F.G D.tor D.isTor (D.A i) hco e ψ par hψ
  obtain ⟨lT, hlT⟩ := D.T_hom
  have hvT : Vp.v (g ⟨D.T, D.T_mem i⟩) = Vp.v (e ⟨D.T, D.T_mem i⟩) := by
    have h1 := congrArg Vp.v (htv lT ⟨D.T, D.T_mem i⟩ hlT)
    rw [map_mul, map_mul, v_prod_one_add_pow_eq_one par _ hpar, v_prod_one_add_pow_eq_one par _ hpar, mul_one, mul_one] at h1
    exact h1
  obtain ⟨ζ', w', hR', hη', hov, htube, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_tiltPoint_liesOver_boundaryTube_of_ringHom Vp A D i g
    (fun h0 => hT0 (Vp.eq_zero _ (by rw [← hvT, h0, map_zero]))) (hvT ▸ hT1)
  have hAR : D.A i ≤ ζ'.R := fun x hx => by
    rw [hR']; exact Algebra.subset_adjoin (Or.inl hx)
  have hvg : ∀ x : D.A i, HasValue Vp ζ' x (g x) := fun x => ⟨hAR x.2, hη' x _⟩
  refine ⟨⟨ζ', w', htube, hov⟩, g, ⟨fun x hx => (hval ⟨x, hx⟩).1, hAR, hco, par, ψ, hpar, hψ, fun f hf =>
    ⟨_, residueMap_coeff_eq_coeff_map_expansionIn (D.A i) D.tor hco ζ.1 e hval ⟨f, hf⟩, fun hf' => hη' ⟨f, hf⟩ hf'⟩⟩, hvg,
    fun x => (valuation_eval_sub_le_sup (D.A i) D.tor hco e ψ par hψ x).trans (Finset.sup_le fun k _ => hparρ k), hvT,
    fun a => ?_, fun x l hl => ?_⟩
  · have hw' : ∀ a', w a (s a') = if a' = a then 1 else 0 := fun a' => by
      rw [hw a a']; exact if_congr eq_comm rfl rfl
    obtain ⟨h1, h2⟩ := prod_one_add_torusParameter_pow_weight hs u (w a) a hw' h'
    have hX := htv (w a) ⟨D.X a, torusCoord_mem_chartAlgebra D i a⟩ (hwm a)
    rw [h1, h2, mul_one] at hX
    exact hX
  · have hx := htv l x hl
    exact v_sub_le_of_mul_eq_mul hx (v_prod_one_add_pow_sub_one_le _ _ (fun k => hparρ _)) (v_prod_one_add_pow_sub_one_le _ _ (fun k => hparρ _))
      (v_prod_one_add_pow_eq_one par _ hpar)

end TorusParameterExpansion

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
