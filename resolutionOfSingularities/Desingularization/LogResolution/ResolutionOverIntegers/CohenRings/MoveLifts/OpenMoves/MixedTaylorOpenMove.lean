import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.UniformlyClose
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationRingUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveSourceBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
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

theorem exists_isMixedTaylorPresentation_isOpenMove {kb : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (i : D.ι)
    (ζg ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb A.K) (g e' : D.A i →+* O)
    (hg : ∀ x : D.A i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζg x (g x)) (he' : ∀ x : D.A i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' x (e' x))
    (hco : ∀ q : LocalPresentation kb A.K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (D.CA i) D.T q → ∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (q.τ f))
    (hX : ∀ a (h : (D.CA i).X a ∈ D.A i), g ⟨_, h⟩ = e' ⟨_, h⟩)
    (hθ : ∀ m (h : (D.CA i).θ m ∈ D.A i), Vp.v (e' ⟨_, h⟩ - g ⟨_, h⟩) < Vp.v (g ⟨D.T, D.T_mem i⟩))
    (hres : UniformlyClose Vp e' g) :
    ∃ q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (D.CA i) D.T q ∧ IsOpenMove Vp (D.A i) q ζg ζ' := by
  classical
  haveI := charP_of_ringHom Vp (D.A i) g
  have hall : ∀ a, (D.CA i).allCoords a ∈ D.A i := coord_mem (D.etale i).1
  have hθm : ∀ m, (D.CA i).θ m ∈ D.A i := fun m => hall (Sum.inr (Sum.inl m))
  have hωm : ∀ b, (D.CA i).ω b ∈ D.A i := fun b => hall (Sum.inr (Sum.inr b))
  have hTX : D.T ∈ Subfield.closure (Set.range (D.CA i).X) := by
    rw [(D.X_eq i).1]; exact D.T_X
  obtain ⟨q, hq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.existsMixedPresentation kb A.K (D.CA i) D.T (D.sep i).1 hTX
  have hq' := hq
  obtain ⟨hqT, -, σq, hqX, hqθ, hqω⟩ := hq'
  have hco' := hco q hq
  let gT := g ⟨D.T, D.T_mem i⟩
  have hcA : ∀ m, ∃ c, e' ⟨_, hθm m⟩ - g ⟨_, hθm m⟩ = gT * c ∧ Vp.v c < 1 :=
    fun m => exists_eq_mul_v_lt_one_of_v_lt (hθ m (hθm m))
  choose cA hcA using hcA
  let cW : Fin (D.CA i).e → O := fun b => e' ⟨_, hωm b⟩ - g ⟨_, hωm b⟩
  let par : Fin q.N → O := fun k => Sum.elim cA cW (σq.symm k)
  have hpar : ∀ k, Vp.v (par k) < 1 := by
    intro k
    show Vp.v (Sum.elim cA cW (σq.symm k)) < 1
    rcases σq.symm k with m | b
    · exact (hcA m).2
    · exact hres.valuation_sub_lt_one _
  obtain ⟨ψ, hψ⟩ := exists_isPowerSeriesEval Vp par hpar
  let h : D.A i →+* O := ψ.comp ((MvPowerSeries.map g).comp (expansionIn (D.A i) q hco'))
  have hh : ∀ x, h x = ψ (MvPowerSeries.map g (expansionIn (D.A i) q hco' x)) := fun _ => rfl
  have heq : h = e' := by
    refine ringHom_eq_of_formallyUnramified_valuationRing Vp kb A.K (D.A i) (D.CA i) _ _ (D.etale i).1 ?_ ?_
    · rintro (a | m | b) hm
      · show h ⟨_, hm⟩ = e' ⟨_, hm⟩
        rw [hh, eval_expansion_eq_of_expansion_eq_C (D.A i) q hco' g ψ hψ.2.1 _ (hqX a)]
        exact hX a hm
      · show h ⟨_, hm⟩ = e' ⟨_, hm⟩
        rw [hh, eval_map_expansionIn_of_eq_C_add_C_mul_X (D.A i) q hco' g ψ par hψ ⟨_, hm⟩ ⟨D.T, D.T_mem i⟩ (σq (Sum.inl m)) (hqθ m)]
        have hk : par (σq (Sum.inl m)) = cA m := by simp [par]
        rw [hk]
        have := (hcA m).1
        show g ⟨_, hθm m⟩ + gT * cA m = e' ⟨_, hθm m⟩
        rw [← this]; ring
      · show h ⟨_, hm⟩ = e' ⟨_, hm⟩
        rw [hh, eval_map_expansionIn_of_eq_C_add_C_mul_X (D.A i) q hco' g ψ par hψ ⟨_, hm⟩ 1 (σq (Sum.inr b))
          (by
            show q.τ ((D.CA i).ω b) = C ((D.CA i).ω b) + C ((1 : D.A i) : A.K) * X (σq (Sum.inr b))
            rw [hqω b]; simp)]
        have hk : par (σq (Sum.inr b)) = cW b := by simp [par]
        rw [hk, map_one, one_mul]
        show g ⟨_, hωm b⟩ + (e' ⟨_, hωm b⟩ - g ⟨_, hωm b⟩) = e' ⟨_, hωm b⟩
        ring
    · exact UniformlyClose.exists_sub_mem_span (UniformlyClose.trans (φ' := g) (exists_lt_one_forall_v_eval_map_expansionIn_sub_le (D.A i) q hco' g ψ par hψ hpar) hres.symm)
  have hhe : ∀ x, h x = e' x := fun x => congrArg (fun φ : D.A i →+* O => φ x) heq
  refine ⟨q, hq, fun x hx => (hg ⟨x, hx⟩).1, fun x hx => (he' ⟨x, hx⟩).1, hco', par, ψ, hpar, hψ,
    fun f hf => ⟨MvPowerSeries.map g (expansionIn (D.A i) q hco' ⟨f, hf⟩), fun d hd => ?_, fun hf' => ?_⟩⟩
  · rw [coeff_map]
    obtain ⟨h1, h2⟩ := hg (coeff d (expansionIn (D.A i) q hco' ⟨f, hf⟩))
    rw [← h2]
    exact OpenMoveValueTransport.residueMap_congr ζg _ _ (coeff_expansionIn (D.A i) q hco' ⟨f, hf⟩ d).symm
  · obtain ⟨h1, h2⟩ := he' ⟨f, hf⟩
    rw [← hh, hhe]
    exact h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves
