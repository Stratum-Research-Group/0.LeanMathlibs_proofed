import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDimensionOverFinite.ChartDimensionCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistenceOfChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.ChartDataOfRegularLocalRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.LogChartHomCast
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SaturatingUnits
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SpanAndPullback
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.TiltChartSurjection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.LocalizedEquationQuotient
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.ChartOverFiniteTypeIntAlgebra
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.TrivialEquationRank
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.ChartPresentationExistence
section
open IsLocalRing
universe u

section

section
variable (p : ℕ) [hp : Fact p.Prime] (kb : Type u) [Field kb] [CharP kb p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.int_algebra_epi_of_nat_surjective (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasUniqueRingHoms kb := by
  intro B _ f g
  ext a
  obtain ⟨n, rfl⟩ := hkb a
  rw [map_natCast, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.natCast_eq_zero_of_not_isUnit (n : ℕ) (h : ¬ IsUnit (n : kb)) : (n : kb) = 0 := by
  by_contra hne; exact h (Ne.isUnit hne)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.frame_char_eq {Kb : Type u} [Field Kb] [Algebra kb Kb] {j : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb j) : F.p = p := by
  have hdvd : p ∣ F.p := (CharP.cast_eq_zero_iff kb p F.p).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.natCast_eq_zero_of_not_isUnit kb F.p F.p_nonunit)
  exact ((Nat.prime_dvd_prime_iff_eq hp.out F.p_prime).1 hdvd).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.natCast_char_eq_zero {Kb : Type u} [Field Kb] [Algebra kb Kb] : ((p : ℕ) : Kb) = 0 := by
  rw [← map_natCast (algebraMap kb Kb), CharP.cast_eq_zero, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.intCast_surjective (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : Function.Surjective (Int.castRingHom kb) := by
  intro a
  obtain ⟨n, rfl⟩ := hkb a
  exact ⟨n, by simp⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.isNoetherianRing_of_nat_surjective : IsNoetherianRing kb := inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.finiteType_over_int (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : Algebra.FiniteType ℤ kb :=
  Algebra.FiniteType.of_surjective (Algebra.ofId ℤ kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.intCast_surjective kb hkb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.integral_chart_exists_of_nat_surjective (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsChartWithRegularLogCoordsByChar kb := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.finiteType_over_int kb hkb
  intro _ K _ _ _ j F W U R hW hU hRU hs h1
  have hp0 : (F.p : K) = 0 := by
    rw [← map_natCast (algebraMap kb K), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.natCast_eq_zero_of_not_isUnit kb F.p F.p_nonunit, map_zero]
  obtain ⟨c, hR, hg, hft, hrsp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.exists_chart_trivialEquation_of_finiteType_int kb K j F W U R hW hU hRU hs h1 hp0
  exact ⟨c, hR, fun h => absurd hp0 h, fun _ => ⟨hg, hft⟩, hrsp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.finite_of_nat_surjective (p : ℕ) [hp : Fact p.Prime] (kb : Type u) [Field kb] [CharP kb p]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : Finite kb := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  refine Finite.of_surjective (ZMod.castHom (dvd_refl p) kb) fun a => ?_
  obtain ⟨n, rfl⟩ := hkb a
  exact ⟨n, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.integral_chart_rank_of_finite [Finite kb] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDimensionOverFinite.ZariskiChartDimEqTrdeg kb := by
  intro K _ _ _ p' _ π U c hg
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.trdeg_eq_rank_of_trivialEquation kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.intCast_surjective kb hkb) K p' π U c hg

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.exists_tilt_chart_presentation {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Algebra Λ (WittVector p O)] [Field kb] [CharP kb p] [Finite kb] [Algebra kb O]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a)
    (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties kb)
    (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsRegularLocalRingOfSnc kb) (hFO : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.FrameOfOpenTrivialGrading kb) (hMP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DvdMonomialIsUnitMulMonomial.{u})
    (hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsChartWithRegularLogCoordsByChar kb) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLogLiftOfTrivialEquation kb)
    (hRk : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDimensionOverFinite.ZariskiChartDimEqTrdeg kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation V Λ kb := by
  intro _hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb _hι hιb hft _hch _hsub hchb hsubb _hred _hRC _hπ hπb hMatch τP Rb
    hcen hsnc h1
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing _
  obtain ⟨-, hTbRb, -, hTbne, -, ⟨mπ, cπ, hcπ, hcπR⟩, -⟩ := hMatch
  have hπm : ((D.πRb : D.Rb) : Kb) ^ mπ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn D.Rb (Tb : Set Kb) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.pow_mem_spanIn_of_eq_sum hcπ hcπR
  have hFbp : Fb.p = p := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.frame_char_eq p kb Fb
  obtain ⟨F0, hF0X, hF0π, hF0p, hF0G⟩ := hFO Kb jj Fb Fb.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (hM.self Fb).1
    ⟨hsubb, fun R hR => ⟨D.Rb, hchb, hR, subset_rfl⟩⟩ ⟨⊤, hB.top hchb.2.1⟩
  have hF0p' : F0.p = p := hF0p.trans hFbp
  have hπ0 : ∀ R' R0, R0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R0 →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {((D.πRb : D.Rb) : Kb)} := by
    intro R' R0 hR0 hd; rw [hF0X, hF0π]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.pullback_spec_eq_spanIn_of_dominates hπb hR0 hd
  have hmod : F0.IsBlowupModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isModel_normalizedBlowup hB F0 hF0X hF0G Tb hTbRb hTbne fun R hR => ?_
    rw [hπ0 R R hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.dominates_refl R)]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_singleton_subset_radicalIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec hR D.πRb.2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec hR) hπm)
  obtain ⟨R0, hR0, j, -, -, A, -, hRbA, hdom⟩ := hcen.1
  have hlocRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra Rb := (hB.spec_iff.1 hRbA).1
  have hπRb0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π Rb = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((D.πRb : D.Rb) : Kb)} := hπ0 Rb R0 hR0 hdom
  have hπRbX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π Rb = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((D.πRb : D.Rb) : Kb)} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.pullback_eq_spanIn_of_dominates_of_isNormalVariety hV Fb.var hsubb hπb hR0 hdom hlocRb
  have hsnc0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π) Rb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isStrictNormalCrossingsPrincipal_congr (hπRbX.trans hπRb0.symm) hsnc
  have h10 : (1 : Kb) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π Rb := by rw [hπRb0, ← hπRbX]; exact h1
  have hVW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) := hV.spec_var hchb
  have hGen : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn D.Rb (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb)) (Tb : Set Kb) := ⟨fun f hf => hTbRb f hf, fun R _ => rfl⟩
  have hDRb : D.Rb ≤ Rb := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec hR0).trans hdom.1
  obtain ⟨f₀, hf₀, hf₀0, hRbN⟩ := (hN.charts (R' := Rb) hVW subset_rfl hGen).1 ⟨hcen.1, hDRb⟩
  have hNch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) f₀) := (hN.blc_chart (s := f₀) hchb Tb.finite_toSet).1
  have hNW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) f₀) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb)) :=
    fun R hR => ((hN.charts (R' := R) hVW subset_rfl hGen).2 ⟨f₀, hf₀, hf₀0, hR⟩).1
  have hopen : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) f₀)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) :=
    ⟨hNW, fun R hR => ⟨_, hNch, hR, subset_rfl⟩⟩
  obtain ⟨c1, hRbc1, -, hc1p, hloc1, hx1, hm1, hli1⟩ :=
    hZ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.int_algebra_epi_of_nat_surjective kb hkb) Kb 0 F0 _ _ Rb hmod hopen hRbN hsnc0 h10
  have := hloc1
  obtain ⟨hg1, hft1⟩ := hc1p (by rw [hF0p']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.natCast_char_eq_zero p kb)
  have hregRb : IsRegularLocalRing Rb := hSR Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π) Rb ⟨c1.A, c1.chart, hRbc1⟩ hsnc0.1
  let cd := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltZariskiChart D hιb hchb F0.p hF0p' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π) (fun R hR => hπ0 R R hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.dominates_refl R))
  have hmono : ∀ i ∈ cd.C.xs, ∃ (a : Fin c1.n → ℕ) (w : Kb), w ∈ Rb ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb w ∧ (∀ l, l ∉ c1.C.xs → a l = 0) ∧
      ((cd.σ (cd.C.coord i) : cd.A) : Kb) = (∏ l, ((c1.σ (c1.C.coord l) : c1.A) : Kb) ^ a l) * w := by
    intro i hi
    have hdRb : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hιb (D.C.coord i) : D.Rb) : Kb) ∈ Rb := hDRb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hιb (D.C.coord i)).2
    have hne : D.C.α i ≠ 0 := by have := D.C.α_pos i hi; omega
    have hdvdD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hιb (D.C.coord i) ∣ D.πRb := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_boundaryMonomial D hιb, map_prod]
      simp only [map_pow]
      exact (dvd_pow_self _ hne).trans
        (Finset.dvd_prod_of_mem (fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hιb (D.C.coord j) ^ D.C.α j) (Finset.mem_univ i))
    obtain ⟨e, he⟩ := hdvdD
    have hPi1 : ((c1.σ (∏ l, c1.C.coord l ^ c1.C.α l) : c1.A) : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((D.πRb : D.Rb) : Kb)} := by
      rw [← hπRb0, c1.pi Rb hRbc1]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_of_mem rfl
    obtain ⟨r', hr', hr'e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.1 hPi1
    have hPiX : ((c1.σ (∏ l, c1.C.coord l ^ c1.C.α l) : c1.A) : Kb) =
        ∏ l, ((c1.σ (c1.C.coord l) : c1.A) : Kb) ^ c1.C.α l := by simp
    have he' : ((D.πRb : D.Rb) : Kb) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hιb (D.C.coord i) : D.Rb) : Kb) * (e : Kb) := by
      rw [he]; rfl
    obtain ⟨a, ha0, w, hwU, hdw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.eq_unit_mul_monomial_of_dvd hMP hregRb c1.C.xs
      (fun l => ((c1.σ (c1.C.coord l) : c1.A) : Kb)) hx1 hm1 hli1 c1.C.α (fun l hl => c1.C.α_zero l hl) _ hdRb
      (r' * e) (mul_mem hr' (hDRb e.2)) (by rw [← hPiX, hr'e, he']; ring)
    exact ⟨a, w, hwU.1, hwU, ha0, by rw [mul_comm]; exact hdw⟩
  have hloc' : ∀ x ∈ R0, x ∈ Rb → (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb x → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R0 x) := by
    intro x hx _ hu
    by_contra hn
    exact (hdom.2 ⟨hx, hn⟩).2 hu
  obtain ⟨c'', L0', hg'', hRbc'', -, hσΦ, hFTΦ, hn, hxs, -, hσt⟩ :=
    hL Kb 0 F0 _ _ cd c1 R0 Rb rfl hg1 hR0 hRbc1 hdom.1 hloc' hDRb h10 hmono
  have : Fact F0.p.Prime := ⟨F0.p_prime⟩
  have hn1 : D.n = c1.n := by
    have hrD := hRk Kb F0.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) cd rfl
    have hr1 := hRk Kb F0.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π) _ c1 hg1
    have := hrD.symm.trans hr1
    exact_mod_cast this
  obtain ⟨n'', S'', C'', A'', hchA, hsubA, σ'', hsurj'', hker'', hpi''⟩ := c''
  have hnD : n'' = D.n := hn.trans hn1.symm
  subst hnD
  have hg0 : C''.g = 0 := hg''
  have hker : RingHom.ker σ'' = Ideal.span {(p : S'')} := by
    rw [hker'', show C''.equation F0.p = (p : S'') by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, hg0, hF0p']]
  obtain ⟨Lp, hLp⟩ : ∃ Lp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) C'', Lp.Φ = L0'.Φ := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.logChartHomCast hF0p' L0', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.logChartHomCast_map hF0p' L0'⟩
  have hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((D.πRb : D.Rb) : Kb)} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((σ'' (∏ l, C''.coord l ^ C''.α l) : A'') : Kb)} := by
    rw [← hπRb0]; exact hpi'' Rb hRbc''
  have h1' : (1 : Kb) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((D.πRb : D.Rb) : Kb)} := by rw [← hπRb0]; exact h10
  have hm'' : ∀ l : C''.xs, (⟨((σ'' (C''.coord l) : A'') : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec hRbc'' (σ'' (C''.coord l)).2⟩ : Rb) ∈
      maximalIdeal Rb := by
    intro l
    have e : (⟨((σ'' (C''.coord l) : A'') : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec hRbc'' (σ'' (C''.coord l)).2⟩ : Rb) =
        ⟨_, hx1 _ ((hxs l).1 l.2)⟩ := Subtype.ext (hσt l)
    rw [e]; exact hm1 ⟨_, (hxs l).1 l.2⟩
  have hli'' : LinearIndependent (ResidueField Rb) (fun l : C''.xs => (maximalIdeal Rb).toCotangent ⟨_, hm'' l⟩) := by
    have := hli1.comp (fun l : C''.xs => (⟨finCongr hn l, (hxs l).1 l.2⟩ : c1.C.xs))
      (fun a b hab => Subtype.ext ((finCongr hn).injective (congrArg Subtype.val hab)))
    convert this using 1
    funext l
    show _ = (maximalIdeal Rb).toCotangent _
    congr 1
    exact Subtype.ext (Subtype.ext (hσt l))
  obtain ⟨S', i', C', L, Lb, A', σ', z, δ, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.exists_tiltChartData_of_isRegularLocalRing hB hMP _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.localizedEquationQuotientIsRegular D hιb hft hchb Tb hTbRb mπ hπm f₀ (Finset.mem_coe.1 hf₀) hf₀0 hNW Rb
    hregRb C'' A'' σ'' hsurj'' hker hchA hsubA hRbc'' hpi h1' Lp (by rw [hLp]; exact hFTΦ hft1)
    (fun s => by rw [hLp]; exact hσΦ s) hm'' hli''
  exact ⟨S', i', C', L, Lb, A', σ', z, δ, f₀, hP⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.ChartPresentationExistence
