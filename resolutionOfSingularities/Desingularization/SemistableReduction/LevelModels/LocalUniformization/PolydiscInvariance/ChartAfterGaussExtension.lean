import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FramedSemistableBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgebraMapValue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
universe u

theorem exists_scaling_lt_one_of_mul_cube_lt_one {D m : ℝ} (hD : 1 ≤ D) (hm : 0 < m) (hlt : m * D ^ 3 < 1) :
    ∃ g cap : ℝ, 1 < g ∧ 0 < cap ∧ cap < 1 ∧ m * g * D ^ 2 = cap ∧ m ≤ 1 := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hD3 : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD (by norm_num)
  have ha0 : 0 < m * D ^ 2 := mul_pos hm (by positivity)
  have ha1 : m * D ^ 2 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hD3 hm.le) hlt
  refine ⟨(1 + m * D ^ 2) / (2 * (m * D ^ 2)), (1 + m * D ^ 2) / 2, ?_, by positivity, by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · field_simp
  · nlinarith

theorem bounds_of_pos_of_lt_mul {X m g D cap : ℝ} (hD : 1 ≤ D) (hm : 0 < m) (hg : 1 < g) (hcap : m * g * D ^ 2 = cap)
    (hcap1 : cap < 1) (hX : X < m * g) (hX0 : 0 < X) :
    X < cap ∧ D * X ≤ 1 ∧ ∀ Y, cap ≤ Y → D ^ 2 * X ≤ Y := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hmg : 0 < m * g := mul_pos hm (by linarith)
  have h1 : D ^ 2 * X < cap := by
    rw [← hcap, mul_comm (m * g)]; exact mul_lt_mul_of_pos_left hX (by positivity)
  have h2 : D * X ≤ D ^ 2 * X := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ D) hX0.le) (by linarith : (0:ℝ) ≤ D - 1)]
  refine ⟨by nlinarith, by linarith, fun Y hY => by linarith⟩

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem of_existsChartAfterGaussExtension (n : ℕ) (hChartAfterGaussExtension : ExistsChartAfterGaussExtension vk n) (hToricRefinement : ToricRefinement vk) (hChartFromBlowup : ChartFromBlowup vk) (hKN : PreservesNormalizationLocalizations vk) (hBallGaussPointProperties : BallGaussPointProperties vk)
    (hRS : SemistableChartLogCoordinates vk) (hG : GaussExtensionProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hB : SpecLocalizationProperties vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk)
    (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) :
    DirectionConclusionOfBallInvariant vk n := by
  intro K _ _ j K₀ χ η R P p Γ _ σ α gen D m τ q hIn htr hr
  obtain ⟨r, hr0, hfix⟩ := hr
  have data := hIn.data
  have hp0 : p ≠ 0 := data.p_unit.2.1
  have hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ :=
    (hTL τ.coord τ.isMultiplicative q hIn.ball.1 hIn.ball.2.2.2.1 hIn.ball.2.1 (CubeTowers.essFiniteType_of_isPoint data.pt)).imp fun _ h => h.1
  obtain ⟨hτR, -, -, ⟨nτ, hpx⟩, T₀, jτ, Nτ, -, hjτ, hj0τ, hpNj, hT₀, hloc₀⟩ := hIn.belowτ
  have hjU : IsUnitIn η.R jτ := by
    refine ⟨data.loc.1 (hτR hjτ), hj0τ, ?_⟩
    have e : jτ⁻¹ = p ^ Nτ / jτ * (p ^ Nτ)⁻¹ := by
      field_simp [pow_ne_zero Nτ data.p_unit.2.1]
    rw [e]; exact η.R.mul_mem (data.loc.1 hpNj) (isUnitIn_pow data.p_unit Nτ).2.2
  have hloc : IsLocalizationOf τ.R η.R := isLocalizationOf_trans_of_pow_mul_mem hjτ hjU hT₀ hloc₀ data.loc
  have hx'R : ∏ j, τ.x' j ∈ τ.R := τ.R.prod_mem fun j _ => by
    have : τ.x' j ∈ nonunitsIn τ.R := by rw [τ.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact this.1
  have hpx' : p ^ nτ / ∏ i, τ.x i ∈ τ.R := by
    have e : p ^ nτ / ∏ i, τ.x i = p ^ nτ / ((∏ i, τ.x i) * ∏ j, τ.x' j) * ∏ j, τ.x' j := by
      have h1 : ∏ j, τ.x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (τ.x'unit j).2.1
      have h2 : ∏ i, τ.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => τ.x_ne i
      field_simp
    rw [e]; exact τ.R.mul_mem hpx hx'R
  have hxu : ∀ i, IsUnitIn η.R (τ.x i) := isUnitIn_boundaryCoord τ hloc.1 (isUnitIn_pow data.p_unit nτ) hpx'
  have hηtop : η.R = ⊤ := hBallGaussPointProperties.val τ q r hIn.ball hloc hxu hr0 hfix
  have hFB : IsInvariantUnderEtaleBall η := isInvariantUnderEtaleBall_of_isTranslationBall q τ.coord τ.isMultiplicative r hr0 hIn.ball hfix
  obtain ⟨A₀, hA₀, hspec⟩ := data.pt
  have hRA : IsLocalizationOf A₀ R := (hB.spec_iff.1 hspec).2
  have hpv : η.v p < 1 := (data.cen.2 p data.p_mem.1).2.2 data.p_mem.2
  have hSetup : TorusInvariantSetup K₀ χ η A₀ R P := ⟨hηtop, ⟨p, hp0, hpv⟩, τ.toFun_algebraMap, hA₀.1, hA₀.2.1, hspec, data.cen, data.vars,
    data.exists_torus, data.fam⟩
  obtain ⟨g, cap, hg, hcap0, hcap1, hcap, hm1⟩ := exists_scaling_lt_one_of_mul_cube_lt_one hIn.D_ge hIn.m_pos hIn.m_lt
  let I := Σ γ, (σ γ).CoordIndex
  obtain ⟨s, c, ℓ', hc, hcl, hK'⟩ := hChartAfterGaussExtension K₀ χ η A₀ R P hSetup htr hFB {p} (by simpa using hp0.symm)
    I (fun x => σ x.1) (fun x => x.2) (fun x => α x.1 x.2) cap g (fun x => hIn.axis x.1 x.2) hcap0 hcap1 hg
  have hT : ∀ i, ∃ q' : LocalPresentation vk K, IsInvariantUnderUnitPolydisc η q'.τ ∧ IsTorusPresentation K₀ χ i q' := fun i => by
    obtain ⟨q', hq', ht⟩ := data.exists_torus i
    obtain ⟨S, hS⟩ := data.fam q' hq'
    exact ⟨q', hS.isInvariantUnderUnitPolydisc, ht⟩
  refine ⟨s, 0, c, fun γ l => ℓ' ⟨γ, l⟩, fun γ l => c (ℓ' ⟨γ, l⟩) < cap, ∅, hc, fun b hb => absurd hb (Set.notMem_empty b),
    ?_, ?_⟩
  · intro γ
    obtain ⟨l, hl⟩ := hIn.wit γ
    have hgen : gen γ l := by
      by_contra hng
      obtain ⟨h0, hχ⟩ := hIn.tor γ l hng
      have hf1 := isInvariantUnderUnitPolydisc_of_isTorusPresentation hPowerSeriesExtensionProperties hWeightedBoundProperties K₀ χ data.vars η hT (α γ l) h0 hχ
      exact hl fun f hf => hWeightedBoundProperties.mono (hf1 f hf) (fun _ => ⟨hIn.m_pos.le, hm1⟩) le_rfl
    have hX := (hcl ⟨γ, l⟩).2 m hIn.m_pos hl
    obtain ⟨h1, h2, h3⟩ := bounds_of_pos_of_lt_mul hIn.D_ge hIn.m_pos hg hcap hcap1 hX (hc _).1
    exact ⟨l, hgen, h1, h2, fun l' hl' => h3 _ (not_lt.1 hl')⟩
  · intro K' _ _ i v η' R' E hV hGE hEfin hEv hE hR'pt hR'spec hR'cen _
    obtain ⟨C₁, hch, hDen, hSees, hSv, hKext, hKtor, hax⟩ := hK' K' i v η' hV hGE
    obtain ⟨T, j', C, hTfin, hTR, hjT, hj0, hpT, hspecC, hmono, hext, htor, haxes, hCs⟩ :=
      exists_framedSemistableRing_blowup_of_gaussExtension hB hPowerSeriesExtensionProperties hSA hK hWeightedBoundProperties hRS hG hToricRefinement hChartFromBlowup hKN hlev hA₀ hRA data.cen data.pt P data.p_mem hp0 data.keeps hηtop c hc
        i v η' hV hGE C₁ hch hDen (hSees p (Finset.mem_singleton_self p)) hSv hKext
        (fun b τ' h => hKtor b τ' h.1 h.2) (fun x : I => α x.1 x.2) ℓ' (fun x : I => c (ℓ' x) < cap)
        (fun x : I => (hIn.axis x.1 x.2).1) hax R' E hEfin hEv hE hR'pt hR'spec hR'cen
    exact ⟨T, j', C, hTfin, hTR, hjT, hj0, hpT, hspecC, hmono, hext, htor, fun γ l α' h => haxes ⟨γ, l⟩ α' h, hCs⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant
