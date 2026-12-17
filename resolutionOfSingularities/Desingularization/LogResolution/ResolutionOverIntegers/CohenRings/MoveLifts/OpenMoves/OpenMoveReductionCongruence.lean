import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.PerfectCompleteValuationMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TorsorAlgebraUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace OpenMoveCongruence

theorem coeffsCongrMod_of_coeff_sub_eq_mul {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (R : Subalgebra k K) (T : K)
    (F : MvPowerSeries σ K) (f : K) (h : ∀ d, ∃ g ∈ R, coeff d (F - C f) = T * g) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T F f := by
  intro d
  obtain ⟨g, hg, he⟩ := h d
  rw [he]
  show T * g ∈ (Submodule.span R {T} : Set K)
  rw [SetLike.mem_coe, mul_comm]
  have := Submodule.smul_mem (Submodule.span R {T}) (⟨g, hg⟩ : R) (Submodule.subset_span (Set.mem_singleton T))
  rw [Subalgebra.smul_def] at this
  exact this

theorem hasValue_one (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ 1 1 := ⟨ζ.R.one_mem, by
  show ζ.η 1 = _
  rw [map_one, map_one]⟩

theorem exists_hasValue_of_isOpenMove (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {A : Subalgebra kb K}
    {q : LocalPresentation kb K} {ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} (h : IsOpenMove Vp A q ζ ζ') : ∀ x ∈ A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' x c := by
  intro x hx
  obtain ⟨_, hAR', _, a, ψ, _, _, hc⟩ := h
  obtain ⟨cf, _, hψ⟩ := hc x hx
  exact ⟨ψ cf, hAR' hx, hψ (hAR' hx)⟩

end OpenMoveCongruence

namespace OpenMoveCongruence

theorem exists_lt_one_congMod_of_isOpenMove (Vp : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {tl : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
    {Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV tl} (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (i : I.D.ι)
    (q : LocalPresentation kb I.A.K) (Cc : MixedCoordinates I.A.K I.D.r) (σ : Fin (I.zc i).n ≃ Fin Cc.m)
    (θmem : ∀ m, Cc.θ m ∈ I.D.A i)
    (s : TorsorAlgebra p (I.zc i).C (I.J i) (I.r' i) →+* I.D.A i ⧸ Ideal.span {uniformizerOnChart I.D i})
    (sX : ∀ a, s (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p (I.zc i).C (I.J i) (I.lab i) a) = Ideal.Quotient.mk _ ⟨I.D.X a, I.Xmem i a⟩)
    (sθ : ∀ l, s (torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l) = Ideal.Quotient.mk _ ⟨Cc.θ (σ l), θmem _⟩)
    (hCX : Cc.X = I.D.X) (coef : ∀ f ∈ I.D.A i, HasCoeffsIn (I.D.A i : Set I.A.K) (q.τ f))
    (ζ ζ' : TubeTiltPoint Vp I.A) (ξ : Fin (I.zc i).n → O) (t : O)
    (ρ ρ' : TorsorAlgebra p (I.zc i).C (I.J i) (I.r' i) →+* O ⧸ Ideal.span {admissibleMonomial (I.zc i).C ξ})
    (hq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation Cc I.D.T q) (hmove : IsOpenMove Vp (I.D.A i) q ζ.1 ζ'.1)
    (hInt : ∀ a : I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 a c) (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 I.D.T t)
    (hρ : ∀ e (a : I.D.A i) (c : O), Ideal.Quotient.mk _ a = s e → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 a c → ρ e = Ideal.Quotient.mk _ c)
    (hρ' : ∀ e (a : I.D.A i) (c : O), Ideal.Quotient.mk _ a = s e → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 a c → ρ' e = Ideal.Quotient.mk _ c)
    (hne : admissibleMonomial (I.zc i).C ξ ≠ 0) :
    ∃ r : NNReal, r < 1 ∧ ∀ ϖ'' : O, ϖ'' ∣ admissibleMonomial (I.zc i).C ξ → (∀ d : O, Vp.v d ≤ r → ϖ'' ∣ t * d) →
      CongMod ϖ'' ρ ρ' := by
  obtain ⟨-, -, eq, hqX, hqθ, -⟩ := hq
  have hI : ∀ x ∈ I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 x c := fun x hx => hInt ⟨x, hx⟩
  have hI' := exists_hasValue_of_isOpenMove Vp hmove
  obtain ⟨r, hr, hrT⟩ := openMove_of_perfectCompleteValuation Vp kb I.A.K (I.D.A i) q ζ.1 ζ'.1 I.D.T (I.D.T_mem i) hmove hI
  obtain ⟨b1, hr1, hr1T⟩ := exists_lt_one_bound_value_sub_of_isOpenMove Vp (I.D.A i) q ζ.1 ζ'.1 1 hmove hI
  refine ⟨r, hr, fun ϖ'' hdvd hd => ?_⟩
  have hϖ : ϖ'' ≠ 0 := by
    rintro rfl
    exact hne (zero_dvd_iff.mp hdvd)
  have hle : Ideal.span {admissibleMonomial (I.zc i).C ξ} ≤ Ideal.span {ϖ''} :=
    Ideal.span_singleton_le_span_singleton.mpr hdvd
  have hcoord : ∀ (e) (x : I.A.K) (hx : x ∈ I.D.A i), s e = Ideal.Quotient.mk _ ⟨x, hx⟩ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod (I.D.A i) I.D.T (q.τ x) x →
      Ideal.Quotient.factor hle (ρ e) = Ideal.Quotient.factor hle (ρ' e) := by
    intro e x hx hs hm
    obtain ⟨c, hc⟩ := hI x hx
    obtain ⟨c', hc'⟩ := hI' x hx
    rw [hρ e ⟨x, hx⟩ c hs.symm hc, hρ' e ⟨x, hx⟩ c' hs.symm hc', Ideal.Quotient.factor_mk,
      Ideal.Quotient.factor_mk]
    obtain ⟨d, hd1, hd2⟩ := hrT x hx hm c c' t hc hc' ht
    have h1 : ϖ'' ∣ c' - c := hd1 ▸ hd d hd2
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← neg_sub]
    exact (dvd_neg).mpr h1
  have hxs : ∀ a, (Ideal.Quotient.factor hle).comp ρ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p (I.zc i).C (I.J i) (I.lab i) a) =
      (Ideal.Quotient.factor hle).comp ρ' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p (I.zc i).C (I.J i) (I.lab i) a) := by
    intro a
    refine hcoord _ _ (I.Xmem i a) (sX a) (coeffsCongrMod_of_coeff_sub_eq_mul _ _ _ _ fun d => ⟨0, zero_mem _, ?_⟩)
    have h := hqX a
    rw [hCX] at h
    rw [h, sub_self, map_zero, mul_zero]
  have hθs : ∀ l, (Ideal.Quotient.factor hle).comp ρ (torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l) =
      (Ideal.Quotient.factor hle).comp ρ' (torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l) := by
    intro l
    refine hcoord _ _ (θmem _) (sθ l) (coeffsCongrMod_of_coeff_sub_eq_mul _ _ _ _ fun d =>
      ⟨coeff d (X (eq (Sum.inl (σ l))) : MvPowerSeries (Fin q.N) I.A.K), ?_, ?_⟩)
    · rw [coeff_X]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [hqθ, add_sub_cancel_left, coeff_C_mul]
  have hres : ∀ e, (Ideal.Quotient.factor hle).comp ρ e - (Ideal.Quotient.factor hle).comp ρ' e ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {ϖ''}) b1} := by
    intro e
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (s e)
    obtain ⟨c, hc⟩ := hI x x.2
    obtain ⟨c', hc'⟩ := hI' x x.2
    have m1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod (I.D.A i) 1 (q.τ x) x := coeffsCongrMod_of_coeff_sub_eq_mul _ _ _ _ fun d =>
      ⟨coeff d (q.τ x - C (x : I.A.K)), by
        rw [map_sub]
        refine sub_mem (coef x x.2 d) ?_
        rw [coeff_C]
        split_ifs
        · exact x.2
        · exact zero_mem _, (one_mul _).symm⟩
    obtain ⟨d, hd1, hd2⟩ := hr1T x x.2 m1 c c' 1 hc hc' (hasValue_one Vp ζ.1)
    rw [RingHom.comp_apply, RingHom.comp_apply, hρ e x c hx hc, hρ' e x c' hx hc', Ideal.Quotient.factor_mk,
      Ideal.Quotient.factor_mk, ← map_sub, ← neg_sub, hd1, one_mul, map_neg]
    exact neg_mem (Ideal.mem_span_singleton.2 (map_dvd _ (Vp.dvd_of_le _ _ hd2)))
  have hEU := ringHom_eq_of_formallyUnramified_torsorAlgebra Vp kb (I.zc i).S (I.zc i).C (I.J i) (I.lab i) ϖ'' ((Ideal.Quotient.factor hle).comp ρ)
    ((Ideal.Quotient.factor hle).comp ρ') (I.unr i) hϖ hxs hθs ⟨b1, hr1, hres⟩
  intro e
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ρ e - ρ' e)
  refine ⟨y, hy, ?_⟩
  have h0 : Ideal.Quotient.factor hle (Ideal.Quotient.mk _ y) = 0 := by
    rw [hy, map_sub]
    exact sub_eq_zero.mpr (RingHom.congr_fun hEU e)
  rw [Ideal.Quotient.factor_mk] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

end OpenMoveCongruence

theorem reductionCongModOfOpenMoveSource (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : ReductionCongModOfOpenMoveSource Vp Λ kb := by
  intro red mt tl KV _ _ j F V Tv r₀ om I i q ζ ζ' ξ ξe t ρ ρ' hq hmove hInt _ ht hρ hρ' hne
  exact OpenMoveCongruence.exists_lt_one_congMod_of_isOpenMove Vp I i q (I.D.CA i) (I.σA i) (I.θAmem i) (I.sπ i) (I.sX i) (I.sθ i) (I.D.X_eq i).1
    (I.coefA i q hq) ζ ζ' ξ t ρ ρ' hq hmove hInt ht hρ hρ' hne

theorem reductionCongModOfOpenMoveTarget (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : ReductionCongModOfOpenMoveTarget Vp Λ kb := by
  intro red mt tl KV _ _ j F V Tv r₀ om I i q ζ ζ' ξ ξe t ρ ρ' hq hmove hInt _ ht hρ hρ' hne
  exact OpenMoveCongruence.exists_lt_one_congMod_of_isOpenMove Vp I i q (I.D.CB i) (I.σB i) (I.θBmem i) (I.tπ i) (I.tX i) (I.tθ i) (I.D.X_eq i).2
    (I.coefB i q hq) ζ ζ' ξ t ρ ρ' hq hmove hInt ht hρ hρ' hne

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
