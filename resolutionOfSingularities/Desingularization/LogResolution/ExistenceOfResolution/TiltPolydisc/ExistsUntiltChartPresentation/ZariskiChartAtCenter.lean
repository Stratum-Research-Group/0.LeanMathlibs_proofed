import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ModelOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.UntiltChartSurjection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogLiftAndSncTheorems
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ZariskiChartAtCenter
section
section
open IsLocalRing
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_zariskiChart_at_center (M : Submonoid ℤ) [IsLocalization M Λ] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ) (hFO : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.FrameOfOpenTrivialGrading Λ)
    (hFT3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsChartWithRegularLogCoordsByChar Λ) (hLL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLogLiftRefiningChart Λ) (hRank : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrdegAddOneEqChartRank Λ)
    {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K)
    (hι : Function.Bijective D.ι) (hft : D.algΛ.FiniteType) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R ⊆ F.X)
    (hπ : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)})
    (hTR : ∀ f ∈ T, f ∈ D.R) (hT0 : ∃ f ∈ T, f ≠ 0) (m0 : ℕ)
    (hm0 : ((D.πR : D.R) : K) ^ m0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn D.R (T : Set K))
    (R : Subalgebra Λ K) (hRW : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)))
    (hsnc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R) (h1 : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R) :
    ∃ (f₀ : K), f₀ ∈ T ∧ f₀ ≠ 0 ∧ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀) ∧
    ∃ (π' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀))) (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C c.C),
      c.n = D.n ∧ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A ∧ D.R ≤ c.A ∧
      (∀ s, ((c.σ (L.Φ s) : c.A) : K) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι s : D.R) : K)) ∧ L.Φ.FiniteType ∧
      (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, π' R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {((D.πR : D.R) : K)}) ∧ π' R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R ∧
      IsRegularLocalRing R ∧
      ∃ (_ : IsLocalRing R) (h : ∀ l ∈ c.C.xs, ((c.σ (c.C.coord l) : c.A) : K) ∈ R)
        (hm : ∀ l : c.C.xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R),
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun l : c.C.xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩) := by
  classical
  haveI : IsNoetherianRing Λ := IsLocalization.isNoetherianRing M Λ inferInstance
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := Λ) hB
  have hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := Λ) hB hG
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := Λ) hB hG hV
  have hEpi := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.intCast_epi_of_isLocalization Λ M
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := id hRW
  have hDR : D.R ≤ R := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hR0).trans hdom.1
  have hGen : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn D.R (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)) (T : Set K) := ⟨fun f hf => hTR f hf, fun _ _ => rfl⟩
  obtain ⟨f₀, hf₀T, hf₀0, hRB⟩ := (hN.charts (hV.spec_var hch) subset_rfl hGen).1 ⟨hRW, hDR⟩
  refine ⟨f₀, hf₀T, hf₀0, hRB, ?_⟩
  set B := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀ with hBdef
  have hBch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B := (hN.blc_chart hch T.finite_toSet).1
  have hBW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)) := fun R' hR' =>
    ((hN.charts (hV.spec_var hch) subset_rfl hGen).2 ⟨f₀, hf₀T, hf₀0, hR'⟩).1
  have hBopen : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) :=
    ⟨hBW, fun R' hR' => ⟨B, hBch, hR', subset_rfl⟩⟩
  have hπR : ((D.πR : D.R) : K) ∈ D.R := (D.πR).2
  obtain ⟨F', hX', hπ', hp', hmod⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_frame_isModel_normalizedBlowup hB hV hI hM hFO F hch hX hπ T hTR hT0 m0 hm0 hπR
  set π' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F'.X F'.π with hπ'def
  have hπ'W : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)), π' R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {((D.πR : D.R) : K)} :=
    fun R' hR' => by rw [hπ'def, hX', hπ']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.pullback_pullback_eq_spanIn hB hV hI hch hπ R' (Or.inr hR')
  have hπ'D : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, π' R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {((D.πR : D.R) : K)} :=
    fun R' hR' => by
      rw [hπ'def, hX', hπ']
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.pullback_pullback_eq_spanIn hB hV hI hch hπ (J := fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)) R' (Or.inl hR')
  have hπR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)} := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup hB hI F.var F.idl hX hπ hRW
  have hπ'R : π' R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R := by rw [hπ'W R hRW, hπR]
  have hsnc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal π' R := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt at hsnc ⊢; rw [hπ'R]; exact hsnc
  have h1' : (1 : K) ∉ π' R := by rw [hπ'R]; exact h1
  have hspan : ∀ {R' : Subalgebra Λ K} {r g : K}, r ∈ R' → r * g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {g} := fun {R'} {r} {g} hr => by
    have := Submodule.smul_mem (Submodule.span R' ({g} : Set K)) (⟨r, hr⟩ : R') (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def] at this
  have hpR : ((p : ℕ) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R := by
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (D.C.equation p) = 0 := by
      rw [← RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_ker]; exact Ideal.subset_span rfl
    have e : ((p : ℕ) : K) = ((D.πR : D.R) : K) * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι D.C.g : D.R) : K) := by
      have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι ((p : ℕ) : D.S) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (∏ i, D.C.coord i ^ D.C.α i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι D.C.g := by
        rw [← map_mul, ← sub_eq_zero, ← map_sub]; exact h0
      rw [map_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_boundaryMonomial] at e1
      have := congrArg (fun z : D.R => (z : K)) e1
      simpa using this
    rw [hπR, e, mul_comm]
    exact hspan (hDR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι D.C.g).2)
  have hFpR : ((F.p : ℕ) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R := Submodule.subset_span ⟨R0, hX hR0, hdom, F.pπ R0 (hX hR0)⟩
  have hFp : F.p = p := by
    by_contra hne
    exact h1 (by
      rw [hπR] at hpR hFpR ⊢
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.one_mem_spanIn_of_coprime ((Nat.coprime_primes F.p_prime hp.out).2 hne) hFpR hpR)
  set F'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.castPrime F' p (hp'.trans hFp) with hF''
  have hmod'' : F''.IsBlowupModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) := hmod
  obtain ⟨c1, hRc1, hft1, -, hloc1, hmem1, hm1, hli1⟩ :=
    hFT3 hEpi K 0 F'' _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B) R hmod'' hBopen hRB hsnc' h1'
  obtain ⟨f1, hf1⟩ := hft1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.natCast_ne_zero_of_isLocalization (Λ := Λ) (K := K) M p hp.out.ne_zero)
  have hvarW := (hM.var hmod'').1
  have hidlW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) π' := (hM.var hmod'').2.2.2.1.1
  obtain ⟨_, hregR, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncPrincipalIffRegularMonomial Λ K _ π' R hvarW hRW hidlW h1').1 hsnc'
  haveI := hregR
  set c0' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltZariskiChart D hι hch π' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) subset_rfl hπ'D with hc0'
  have hprem : ∀ i ∈ D.C.xs, ∃ (a : Fin c1.n → ℕ) (w : K), w ∈ R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ (∀ l, l ∉ c1.C.xs → a l = 0) ∧
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (D.C.coord i) : D.R) : K) = (∏ l, ((c1.σ (c1.C.coord l) : c1.A) : K) ^ a l) * w := by
    intro i hi
    have hαi : 1 ≤ D.C.α i := D.C.α_pos i hi
    have hdiv : ∃ r ∈ R, (∏ l, ((c1.σ (c1.C.coord l) : c1.A) : K) ^ c1.C.α l) =
        r * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (D.C.coord i) : D.R) : K) := by
      have h1m : ((c1.σ (∏ l, c1.C.coord l ^ c1.C.α l) : c1.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)} := by
        have hc1pi : π' R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((c1.σ (∏ l, c1.C.coord l ^ c1.C.α l) : c1.A) : K)} := c1.pi R hRc1
        rw [← hπ'W R hRW, hc1pi]; exact Submodule.subset_span rfl
      obtain ⟨r1, hr1⟩ := Submodule.mem_span_singleton.1 h1m
      have hprod : ∏ j, D.C.coord j ^ D.C.α j =
          D.C.coord i * (D.C.coord i ^ (D.C.α i - 1) * ∏ j ∈ Finset.univ.erase i, D.C.coord j ^ D.C.α j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        conv_lhs => rw [show D.C.α i = (D.C.α i - 1) + 1 by omega]
        ring
      set q := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (D.C.coord i ^ (D.C.α i - 1) * ∏ j ∈ Finset.univ.erase i, D.C.coord j ^ D.C.α j)
      have hπq : ((D.πR : D.R) : K) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (D.C.coord i) : D.R) : K) * (q : K) := by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_boundaryMonomial D hι, hprod, map_mul]; rfl
      refine ⟨(r1 : K) * (q : K), R.mul_mem r1.2 (hDR q.2), ?_⟩
      have e2 : (∏ l, ((c1.σ (c1.C.coord l) : c1.A) : K) ^ c1.C.α l) = ((c1.σ (∏ l, c1.C.coord l ^ c1.C.α l) : c1.A) : K) := by
        simp [map_prod, map_pow]
      rw [e2, ← hr1, Subalgebra.smul_def, hπq]; ring
    obtain ⟨a, w, hwR, hwU, ha0, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.eq_monomial_mul_unit_of_dvd hB R c1.C.xs (fun l => ((c1.σ (c1.C.coord l) : c1.A) : K)) hmem1 hm1 hli1
      c1.C.α c1.C.α_zero _ (hDR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (D.C.coord i)).2) hdiv
    exact ⟨a, w, hwR, hwU, ha0, hd⟩
  have hunits : ∀ x ∈ R0, x ∈ R → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R0 x := by
    intro x hx _ hxU
    by_contra hn
    exact (hdom.2 ⟨hx, hn⟩).2 hxU
  obtain ⟨c, L, hRc, hAc, hcompat, -, hFTc, hn1, hxs, hα, hval⟩ :=
    hLL hEpi K 0 F'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B) c0' c1 R0 R hR0 hRc1 hdom.1 hunits hDR h1' hprem
  have hR0π : (1 : K) ∉ π' R0 := by
    rw [hπ'D R0 hR0]
    intro h
    exact h1' (by rw [hπ'W R hRW]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_le hdom.1 _ h)
  have hrk1 := hRank M inferInstance K p π' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B) c ⟨R, hRc, h1'⟩
  have hrk0 := hRank M inferInstance K p π' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) c0' ⟨R0, hR0, hR0π⟩
  have hcn : c.n = D.n := by
    have : ((c.n : ℕ) : Cardinal) = ((D.n : ℕ) : Cardinal) := by rw [← hrk1, hrk0]; rfl
    exact_mod_cast this
  refine ⟨π', c, L, hcn, hRc, hAc, fun s => hcompat s, hFTc ⟨D.algΛ, trivial⟩ ⟨f1, hf1⟩,
    fun R' hR' => hπ'W R' (hBW (c.sub hR')), hπ'R, hregR, hloc1, ?_⟩
  have hmem : ∀ l ∈ c.C.xs, ((c.σ (c.C.coord l) : c.A) : K) ∈ R := fun l hl => by
    rw [hval l]; exact hmem1 _ ((hxs l).1 hl)
  have hmm : ∀ l : c.C.xs, (⟨_, hmem l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R := fun l => by
    have := hm1 ⟨finCongr hn1 l, (hxs l).1 l.2⟩
    convert this using 2
    exact hval l
  refine ⟨hmem, hmm, ?_⟩
  let f : c.C.xs → c1.C.xs := fun l => ⟨finCongr hn1 l, (hxs l).1 l.2⟩
  have hf : Function.Injective f := fun l1 l2 h => Subtype.ext ((finCongr hn1).injective (congrArg Subtype.val h))
  convert hli1.comp f hf using 1
  funext l
  simp only [Function.comp_apply, f]
  congr 2
  exact Subtype.ext (hval l)
end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ZariskiChartAtCenter
