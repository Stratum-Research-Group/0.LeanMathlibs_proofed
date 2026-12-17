import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SupOverMovesOfHomogeneous
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CenterOfRestrictedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LocalSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltPointChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.exists_isChartLift_of_mem_boundaryTube (hM : ModelProperties k) (hX : ChartPointExtendsAlongChartMap.{u}) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k)
    {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {φ : K'} (hAX : spec (away (toricChart c.A (E : Set K')) φ) ⊆ X'.F.X)
    (hpi : ∀ w ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) φ)), idealNorm X'.F.X X'.F.π w = w.v (chartBoundaryGenerator (K' := K') c))
    {P : UntiltPoint V k K' t} {wP : LocalSeminorm k K'} (hwP : P.LiesOver wP) (hw : wP ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) φ))) :
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ := by
  obtain ⟨R', hR'A, hcP⟩ := hw.1.2.2
  obtain ⟨-, w0, hres, hw0, -⟩ := (X'.tube wP).1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.mem_tube_of_subset_of_mem hAX hw).1
  have hAR' : away (toricChart c.A (E : Set K')) φ ≤ R' := (hB.spec_iff.1 hR'A).2.1
  have hcA : ∀ a ∈ c.A, algebraMap K K' a ∈ R' := fun a ha => hAR' (algebraMap_mem_away_toricChart _ φ ha)
  have hwA : c.A ≤ w0.R := fun a ha => by rw [hres.1]; exact hcP.1 (hcA a ha)
  have hwA1 : ∀ a ∈ c.A, w0.v a ≤ 1 := fun a ha => by rw [hres.2]; exact (hcP.2 _ (hcA a ha)).1
  obtain ⟨R₀, hR₀A, hcw⟩ := hPt.cen_ex hwA hwA1
  have hR₀ : R₀ ∈ F₀.X := c.sub hR₀A
  have hwR : w0.R = comapBase P.R := by rw [hres.1, hwP.1]
  have hwv : ∀ f : K, w0.v f = P.seminorm (algebraMap K K' f) := fun f => (hres.2 f).trans (hwP.2 _)
  have hm0 : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ R₀ := (hB.spec_iff.1 hR₀A).2.1 (Subtype.prop _)
  obtain ⟨⟨g, hg, he⟩, -⟩ := hPt.norm (W := F₀.X) (J := F₀.π) F₀.var hR₀ hcw (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 hm0) (c.pi R₀ hR₀A)
  rw [Set.mem_singleton_iff] at hg
  subst hg
  have hlt0 : idealNorm F₀.X F₀.π w0 < 1 := by
    rw [he, hres.2]; have := hw.2; rw [hpi wP hw.1] at this; exact this
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.exists_isChartLift_of_isCentredAt hM hX hAC hCy F₀ c P w0 hwR hwv hw0 hlt0 R₀ hR₀ hcw hR₀A

end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.stableNormLocallyHomogeneousMax_of_localizedToricChart [IsLocalRing k] (hX : ChartPointExtendsAlongChartMap.{u}) (hTC : ExistsLocalizedToricChartOfBlowupOverBase k) (hTS : HomogeneousEqSumLaurentMonomials k) (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hCJ : AdmissibleIdealMonomialGeneratorsAway k) (hZL : ClosedMoveOfLiftInBall k) (hMemAwayOfValuationLeOne : MemAwayOfValuationLeOne k) (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) :
    ClosedOpenMoves.StableNormLocallyHomogeneousMax k := by
  classical
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hW hAC hCy F₀ N l X' hb hbig J hJ R hR h1R
  have h1R' : (1 : K') ∉ X'.F.π R := by rwa [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq X'.F X'.F.idl hR] at h1R
  obtain ⟨-, c, E, φ, -, -, hE, hTch, -, -, -, -, -, hfT, hfh, hfU, hAch, hInv, hRA, hAX, -⟩ :=
    hTC K K' p κ red eB mt sB tB φB hW F₀ l X' hb.2 R hR h1R'
  have hf0 : φ ≠ 0 := hfU.2.1
  have hFR : IsToricSum X' c E φ := by
    obtain ⟨d0, hfd⟩ := hfh
    exact ⟨d0, hTS K K' p F₀.toEquivariantBoundaryVariety l X' F₀.pe hb.2 c E hE hTch φ d0 hfT hfd⟩
  obtain ⟨r, a, χ, K₀, M, hr, hχ, hK, hgA, hJg, hJM⟩ := hCJ K K' p κ red eB mt sB tB φB hW F₀ l X' hb.2 c E φ hE hTch hfT hfh hf0 hAch hInv hAX J hJ
  obtain ⟨hpiR, hpi⟩ := mem_radicalIn_and_idealNorm_eq_of_away hB hPt hM hAX
  choose s hs using fun i => Ideal.Quotient.mk_surjective (c.fch.ι (a i))
  choose d T hd hTq using fun i => SupNormOnBall.exists_supNormOnBall_max_pow_eq_sup_untiltNorm V hAC c.C (s i) N hb.1 (K₀ + M)
  set D : ℕ := ∏ i, d i with hDdef
  have hdvd : ∀ i, d i ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hd i
  have hL : ∀ i, (K₀ + M) * d i < (K₀ + M) * D + 1 := fun i =>
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hD0 (hdvd i)))
  choose aT hap using (c.fch.modπ ((K₀ + M) * D + 1)).1
  set Tf : Finset K' := (Finset.univ.biUnion fun i => (T i).image fun t =>
    (χ i ^ d i * chartElement (K' := K') c (aT t)) ^ (D / d i)) ∪ {chartBoundaryGenerator (K' := K') c ^ ((K₀ + M) * D)} with hTf
  have perP : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) φ)), ∀ P : UntiltPoint V k K' tB, P.LiesOver w →
      (∀ f ∈ Tf, w.v f ≤ ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ^ D) ∧ (∃ f ∈ Tf, ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ^ D ≤ w.v f) ∧
      (∃ Q, IsMove (some N) X' P Q false) ∧ 0 ≤ ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ∧ ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ≤ 1 := by
    intro w hw P hPw
    obtain ⟨j, τ, hl⟩ := exists_isChartLift_of_mem_boundaryTube hM hX hAC hCy hB hPt hAX hpi hPw hw
    obtain ⟨h1, h2, h3⟩ := supOverMoves_pow_eq_max_of_homogeneous hLaurentConstOnBall hW hAC hCy hb hbig hBR hZL hM hB hPt hE hFR hfT hf0 hAch hAX hpi hJ.1 hr hs hχ hgA
      hJg hK hJM hdvd hL hap hTq hPw hw hl
    obtain ⟨hge, Q0, hQ0⟩ := pow_le_supOverMoves_and_exists_isMove hLaurentConstOnBall hW hAC hCy hb hbig hZL hM hB hPt hE hFR hfT hf0 hAch hAX hpi hJ.1 hJM hPw hw hl
    have he0 := (pos_and_isUnitIn_logCoords_of_mem_tube hM hAX hpi hB hw.1).1
    refine ⟨fun f hf => ?_, ?_, ⟨Q0, hQ0⟩, (pow_nonneg he0.le M).trans hge, ?_⟩
    · rcases Finset.mem_union.1 hf with hf | hf
      · obtain ⟨i, -, hfi⟩ := Finset.mem_biUnion.1 hf
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hfi
        exact h1 i t ht
      · rw [Finset.mem_singleton.1 hf]; exact h2
    · obtain ⟨i, t, ht, hle⟩ := h3
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        Finset.mem_image.2 ⟨t, ht, rfl⟩⟩), hle⟩
    · unfold ClosedOpenMoves.supIdealNormOnMoves
      refine csSup_le ⟨_, Q0, hQ0, rfl⟩ ?_
      rintro t ⟨Q, -, rfl⟩; exact ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ.1 Q
  have hGst : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) φ)),
      supIdealNormOverClosedMoves V tB N X' J w ^ D = ⨆ f ∈ Tf, w.v f ∧ supIdealNormOverClosedMoves V tB N X' J w ≤ 1 := by
    intro w hw
    obtain ⟨P0, hP0⟩ := hbig w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.mem_tube_of_subset_of_mem hAX hw)
    obtain ⟨a1', a2', ⟨Q0, hQ0⟩, a4', a5'⟩ := perP w hw P0 hP0
    have hΨ : ∀ P : UntiltPoint V k K' tB, P.LiesOver w → (⨆ f ∈ Tf, w.v f) = ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ^ D := fun P hP => by
      obtain ⟨b1, b2, -, b4, -⟩ := perP w hw P hP
      exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.biSup_eq_of_le_of_exists_ge (fun f => w.v f) (pow_nonneg b4 D) b1 b2
    have hall : ∀ P : UntiltPoint V k K' tB, P.LiesOver w → ClosedOpenMoves.supIdealNormOnMoves V N X' J P false = ClosedOpenMoves.supIdealNormOnMoves V N X' J P0 false := by
      intro P hP
      have := (hΨ P hP).symm.trans (hΨ P0 hP0)
      exact (pow_left_inj₀ (perP w hw P hP).2.2.2.1 a4' hD0.ne').1 this
    have hbddG : BddAbove {t | ∃ P Q : UntiltPoint V k K' tB, P.LiesOver w ∧ IsMove (some N) X' P Q false ∧ t = untiltIdealNorm X'.F.X J Q} :=
      ⟨1, by rintro t ⟨-, Q, -, -, rfl⟩; exact ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ.1 Q⟩
    have hG : supIdealNormOverClosedMoves V tB N X' J w = ClosedOpenMoves.supIdealNormOnMoves V N X' J P0 false := by
      unfold supIdealNormOverClosedMoves
      apply le_antisymm
      · refine csSup_le ⟨_, P0, Q0, hP0, hQ0, rfl⟩ ?_
        rintro t ⟨P, Q, hP, hQ, rfl⟩
        rw [← hall P hP]
        exact le_csSup ⟨1, by rintro t ⟨Q', -, rfl⟩; exact ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ.1 Q'⟩ ⟨Q, hQ, rfl⟩
      · unfold ClosedOpenMoves.supIdealNormOnMoves
        exact csSup_le ⟨_, Q0, hQ0, rfl⟩ fun t ⟨Q, hQ, ht⟩ => le_csSup hbddG ⟨P0, Q, hP0, hQ, ht⟩
    rw [hG, hΨ P0 hP0]
    exact ⟨rfl, a5'⟩
  refine ⟨away (toricChart c.A (E : Set K')) φ, hAch, hInv, hRA, hAX, D, Tf, hD0, fun f hf => ⟨?_, ?_⟩, ?_, fun w hw => (hGst w hw).1⟩
  · have hle1 : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) φ)), w.v f ≤ 1 := by
      intro w hw
      obtain ⟨P0, hP0⟩ := hbig w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.mem_tube_of_subset_of_mem hAX hw)
      obtain ⟨b1, -, -, b4, b5⟩ := perP w hw P0 hP0
      exact (b1 f hf).trans (pow_le_one₀ b4 b5)
    rcases Finset.mem_union.1 hf with hf' | hf'
    · obtain ⟨i, -, hfi⟩ := Finset.mem_biUnion.1 hf'
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hfi
      refine hMemAwayOfValuationLeOne K K' p κ red eB mt sB tB φB hW F₀ l X' hb.2 c E φ hE hTch hfT hf0 hAX _ (K₀ * d i * (D / d i)) ?_ hle1
      have e : (χ i ^ d i * chartElement (K' := K') c (aT t)) ^ (D / d i) * chartBoundaryGenerator (K' := K') c ^ (K₀ * d i * (D / d i)) =
          ((χ i * chartBoundaryGenerator (K' := K') c ^ K₀) ^ d i * chartElement (K' := K') c (aT t)) ^ (D / d i) := by ring
      rw [e]
      exact pow_mem (mul_mem (pow_mem (hK i) _) (chartElement_mem_away_toricChart _ _ _)) _
    · rw [Finset.mem_singleton.1 hf']
      exact pow_mem (chartElement_mem_away_toricChart _ _ _) _
  · have hsg0 : ∀ t : c.A, chartElement (K' := K') c t ∈ X'.F.G.pc 0 := fun t => X'.deg0 _
    have hχh : ∀ i, ∃ e, χ i ∈ X'.F.G.pc e := by
      intro i
      obtain ⟨a', b, -, he⟩ := hχ i
      refine ⟨0 + b, he ▸ X'.F.G.mul _ _ _ _ ?_ (GradedPieceMonomials.prod_zpow_mem_piece X'.F.G X'.v X'.degv b)⟩
      refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.prod_mem_piece_zero X'.F.G Finset.univ _ fun i _ => ?_
      exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.zpow_mem_piece_zero X'.F.G (hsg0 (c.xA i)) (a' i)
    rcases Finset.mem_union.1 hf with hf' | hf'
    · obtain ⟨i, -, hfi⟩ := Finset.mem_biUnion.1 hf'
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hfi
      obtain ⟨e, he⟩ := hχh i
      exact ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.pow_mem_piece_nsmul X'.F.G (X'.F.G.mul _ _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.pow_mem_piece_nsmul X'.F.G he (d i)) (hsg0 (aT t))) _⟩
    · rw [Finset.mem_singleton.1 hf']
      exact ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.pow_mem_piece_nsmul X'.F.G (hsg0 _) _⟩
  · intro R' hR' f hf
    obtain ⟨hfR, n, hn⟩ := hpiR R' hR' f hf
    obtain ⟨a', ha⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨hfR, n * ((K₀ + M) * D), ?_⟩
    have hm : chartBoundaryGenerator (K' := K') c ^ ((K₀ + M) * D) ∈ Submodule.span R' (Tf : Set K') :=
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    refine Submodule.subset_span ?_
    show _ ∈ (Submodule.span R' (Tf : Set K') : Set K')
    rw [pow_mul, ← ha, smul_pow]
    exact Submodule.smul_mem _ _ hm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
