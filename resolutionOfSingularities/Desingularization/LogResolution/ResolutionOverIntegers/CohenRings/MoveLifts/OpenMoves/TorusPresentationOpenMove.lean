import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TorusMoveParameter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}
variable {Λ kb : Type u} [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem exists_isOpenMove_torusPres_mul_coords (hM2 : ExistsOpenMoveOfRadiusValue Vp) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (i : I.D.ι) (ζ : TubeTiltPoint Vp I.A)
    (e : I.D.A i →+* O) (hval : ∀ x : I.D.A i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 x (e x))
    (u : Fin I.D.r → O) (hu : ∀ a, Vp.v (u a - 1) < 1)
    (hT0 : e ⟨I.D.T, I.D.T_mem i⟩ ≠ 0) (hT1 : Vp.v (e ⟨I.D.T, I.D.T_mem i⟩) < 1) :
    ∃ (ζg : TubeTiltPoint Vp I.A) (g : I.D.A i →+* O), IsOpenMove Vp (I.D.A i) I.D.tor ζ.1 ζg.1 ∧
      (∀ x : I.D.A i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζg.1 x (g x)) ∧
      UniformlyClose Vp g e ∧ Vp.v (g ⟨I.D.T, I.D.T_mem i⟩) = Vp.v (e ⟨I.D.T, I.D.T_mem i⟩) ∧
      (∀ a, g ⟨I.D.X a, I.Xmem i a⟩ = e ⟨I.D.X a, I.Xmem i a⟩ * u a) ∧
      (∀ l, g ⟨_, I.θAmem i (I.σA i l)⟩ = e ⟨_, I.θAmem i (I.σA i l)⟩ *
        (if h : l ∈ I.J i then u ((I.lab i).symm (Sum.inl ⟨l, h⟩)) else 1)) := by
  classical
  obtain ⟨-, -, h, -⟩ := I.D.isTor
  let par : Fin I.D.tor.N → O := fun k => torusMoveParam I u (Fin.cast h k)
  have hpar : ∀ k, Vp.v (par k) < 1 := fun k => v_torusMoveParam_lt_one I u hu _
  obtain ⟨ψ, hψ⟩ := exists_isPowerSeriesEval Vp par hpar
  have hco := I.coefT i
  let g : I.D.A i →+* O := ψ.comp ((MvPowerSeries.map e).comp (expansionIn (I.D.A i) I.D.tor hco))
  have hg : ∀ x, g x = ψ (MvPowerSeries.map e (expansionIn (I.D.A i) I.D.tor hco x)) := fun _ => rfl
  obtain ⟨h', htv⟩ := eval_map_expansionIn_mul_prod_eq_of_mem_component I.A.F.G I.D.tor I.D.isTor (I.D.A i) hco e ψ par hψ
  obtain ⟨lT, hlT⟩ := I.D.T_hom
  have hvT : Vp.v (g ⟨I.D.T, I.D.T_mem i⟩) = Vp.v (e ⟨I.D.T, I.D.T_mem i⟩) := by
    have h1 := congrArg Vp.v (htv lT ⟨I.D.T, I.D.T_mem i⟩ hlT)
    rw [map_mul, map_mul, v_prod_one_add_pow_eq_one par _ hpar, v_prod_one_add_pow_eq_one par _ hpar, mul_one, mul_one] at h1
    exact h1
  have hSeriesCoeffMove : ∀ F : MvPowerSeries (Fin I.D.tor.N) O,
      (∀ d (hd : coeff d (I.D.tor.τ I.D.T) ∈ ζ.1.R),
        ζ.1.η ⟨coeff d (I.D.tor.τ I.D.T), hd⟩ = algebraMap O (FractionRing O) (coeff d F)) →
      ψ F ≠ 0 ∧ Vp.v (ψ F) < 1 := by
    intro F hF
    rw [eq_map_expansionIn_of_residueMap_coeff_eq (I.D.A i) I.D.tor hco ζ.1 e hval ⟨I.D.T, I.D.T_mem i⟩ F hF]
    refine ⟨fun h0 => ?_, ?_⟩
    · have : Vp.v (g ⟨I.D.T, I.D.T_mem i⟩) = 0 := by rw [hg, h0, map_zero]
      rw [hvT] at this
      exact hT0 (Vp.eq_zero _ this)
    · rw [← hg, hvT]; exact hT1
  obtain ⟨ζg, hmove, hvalg⟩ := hM2 kb I.A I.D i I.D.tor ζ par ψ (fun x hx => ⟨e ⟨x, hx⟩, hval ⟨x, hx⟩⟩) hco hSeriesCoeffMove
    hpar hψ
  have hvg : ∀ x : I.D.A i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζg.1 x (g x) := fun x =>
    hvalg x x.2 _ (residueMap_coeff_expansion_eq (I.D.A i) I.D.tor hco ζ.1 e hval x)
  refine ⟨ζg, g, hmove, hvg, exists_lt_one_forall_v_eval_map_expansionIn_sub_le (I.D.A i) I.D.tor hco e ψ par hψ hpar, hvT,
    fun a => ?_, fun l => ?_⟩
  · obtain ⟨w, hwm, hw⟩ := I.Xw a
    have hw' : ∀ a', w (I.chartGerm a') = if some a = some a' then 1 else 0 := fun a' => by
      rw [hw a']; simp only [Option.some.injEq]
    obtain ⟨h1, h2⟩ := prod_one_add_torusMoveParam_pow_cast I u w (some a) hw' h'
    have := htv w ⟨I.D.X a, I.Xmem i a⟩ hwm
    rw [h1, h2, mul_one] at this
    exact this
  · obtain ⟨w, hwm, hw⟩ := I.θAw i l
    let o : Option (Fin I.D.r) := if h : l ∈ I.J i then some ((I.lab i).symm (Sum.inl ⟨l, h⟩)) else none
    have hw' : ∀ a', w (I.chartGerm a') = if o = some a' then 1 else 0 := fun a' => by
      rw [hw a']
      refine if_congr ?_ rfl rfl
      by_cases hl : l ∈ I.J i
      · simp only [o, dif_pos hl, Option.some.injEq, Equiv.symm_apply_eq]
        exact ⟨fun ⟨_, h2⟩ => h2.symm, fun h2 => ⟨hl, h2.symm⟩⟩
      · simp only [o, dif_neg hl]
        exact ⟨fun ⟨h1, _⟩ => absurd h1 hl, fun h2 => by cases h2⟩
    obtain ⟨h1, h2⟩ := prod_one_add_torusMoveParam_pow_cast I u w o hw' h'
    have := htv w ⟨_, I.θAmem i (I.σA i l)⟩ hwm
    rw [h1, h2, mul_one] at this
    rw [hg, this]
    by_cases hl : l ∈ I.J i
    · simp only [o, dif_pos hl, Option.elim_some]
    · simp only [o, dif_neg hl, Option.elim_none]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves
