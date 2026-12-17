import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.AdjoinInverse
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.NormalizedBlowupChartBounds
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.QuotientFiniteType
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularQuotientModP
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.UntiltChartSurjection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAwaySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ChartDataOfChart
section
section
open IsLocalRing
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_untiltChartData_of_chart (M : Submonoid ℤ) [IsLocalization M Λ] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (hι : Function.Bijective D.ι) (hft : D.algΛ.FiniteType) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (T : Finset K)
    (hTR : ∀ f ∈ T, f ∈ D.R) (m0 : ℕ) (hm0 : ((D.πR : D.R) : K) ^ m0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn D.R (T : Set K))
    (R : Subalgebra Λ K) (f₀ : K) (hf₀T : f₀ ∈ T) (hf₀0 : f₀ ≠ 0)
    (hRB : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀))
    (hBW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)))
    (hBch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀)) (hDR : D.R ≤ R)
    (n : ℕ) (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (A : Subalgebra Λ K) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hAB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀)) (σ : S →+* A) (hσs : Function.Surjective σ)
    (hσk : RingHom.ker σ = Ideal.span {C.equation p}) (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C) (hn : n = D.n)
    (hRA : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hcompat : ∀ s, ((σ (L.Φ s) : A) : K) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι s : D.R) : K))
    (hFTΦ : L.Φ.FiniteType) (hπA : ((σ (∏ l, C.coord l ^ C.α l) : A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)})
    (hπA' : ((D.πR : D.R) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((σ (∏ l, C.coord l ^ C.α l) : A) : K)})
    (h1 : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)}) (hpR : ((p : ℕ) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)})
    [hreg : IsRegularLocalRing R]
    (hmem : ∀ l ∈ C.xs, ((σ (C.coord l) : A) : K) ∈ R)
    (hm : ∀ l : C.xs, (⟨_, hmem l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R)
    (hli : LinearIndependent (IsLocalRing.ResidueField R)
      (fun l : C.xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩)) :
    ∃ (S' : Type u) (_ : CommRing S') (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
      (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S')
      (δ : Fin D.n → ℕ) (f₀ : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentationAtBoundary D T R C' L Lb A' σ' z δ f₀ := by
  classical
  subst hn
  haveI : IsNoetherianRing Λ := IsLocalization.isNoetherianRing M Λ inferInstance
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ
  set B := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀ with hBdef
  have hAR : A ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hRA
  obtain ⟨fr, hfrA, gr, hgrB, hfrU, hgrU, heq⟩ := hB.refine hA hBch hRA hRB
  have hBR : B ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hRB
  have hTR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {f₀} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_eq_spanIn_singleton_of_div_mem hf₀T hf₀0 (fun f hf => hBR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.div_mem_normalizedBlowupChart D.R f₀ hf))
  have hπm : ((D.πR : D.R) : K) ^ m0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {f₀} := by rw [← hTR']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_le hDR _ hm0
  obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 hπm
  obtain ⟨r1, hr1⟩ := Submodule.mem_span_singleton.1 hπA
  simp only [Subalgebra.smul_def, smul_eq_mul] at hr' hr1
  have hsx : ((σ (∏ l, C.coord l ^ C.α l) : A) : K) = ∏ l, ((σ (C.coord l) : A) : K) ^ C.α l := by
    simp [map_prod, map_pow]
  have hdivf : ∃ r ∈ R, (∏ l, ((σ (C.coord l) : A) : K) ^ (m0 * C.α l)) = r * f₀ := by
    refine ⟨(r1 : K) ^ m0 * r', R.mul_mem (R.pow_mem r1.2 _) r'.2, ?_⟩
    have e1 : (∏ l, ((σ (C.coord l) : A) : K) ^ (m0 * C.α l)) = (∏ l, ((σ (C.coord l) : A) : K) ^ C.α l) ^ m0 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun l _ => ?_; rw [← pow_mul, mul_comm]
    rw [e1, ← hsx, ← hr1, mul_pow, ← hr']; ring
  have hf₀R : f₀ ∈ R := hDR (hTR f₀ hf₀T)
  obtain ⟨δ, w0, hw0R, hw0U, hδ0, hfw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.eq_monomial_mul_unit_of_dvd hB R C.xs (fun l => ((σ (C.coord l) : A) : K)) hmem hm hli
    (fun l => m0 * C.α l) (fun l hl => by simp [C.α_zero l hl]) f₀ hf₀R hdivf
  obtain ⟨fw, hfwA, hfwU, hfwT⟩ := hB.spread hRA (T := {w0, w0⁻¹}) (Set.toFinite _)
    (by intro x hx; rcases hx with rfl | hx; exact hw0R; rw [Set.mem_singleton_iff.1 hx]; exact hw0U.2.2)
  have hFTS : (L.Φ.comp D.algΛ).FiniteType := RingHom.FiniteType.comp hFTΦ hft
  haveI hSN : IsNoetherianRing S := by
    letI := (L.Φ.comp D.algΛ).toAlgebra
    haveI : Algebra.FiniteType Λ S := hFTS
    exact Algebra.FiniteType.isNoetherianRing Λ S
  have hftS := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.intCast_quotient_finiteType M (L.Φ.comp D.algΛ) hFTS p
  have hnu : ∀ (x : K) (hx : x ∈ R), x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)} →
      (⟨x, hx⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
    intro x hx hxs
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    apply h1
    have : (1 : K) = ((w : R) : K) * x := by
      have := congrArg (fun y : R => (y : K)) hw; simpa using this.symm
    rw [this]
    have := Submodule.smul_mem (Submodule.span R ({((D.πR : D.R) : K)} : Set K)) w hxs
    rwa [Subalgebra.smul_def] at this
  set zc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal σ hAR with hzc
  haveI : zc.IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal_isPrime σ hAR
  have hpz : (p : S) ∈ zc := by
    rw [hzc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff]
    have e : ((σ (p : S) : A) : K) = ((p : ℕ) : K) := by simp
    exact hnu _ (hAR (σ (p : S)).2) (by rw [e]; exact hpR)
  have htz : ∀ l ∈ C.xs, C.coord l ∈ zc := fun l hl => by rw [hzc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff]; exact hm ⟨l, hl⟩
  obtain ⟨hpr, hprz, hprime⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_localizationAway_span_p_coord_isPrime_forall p C hftS zc hpz htz
  obtain ⟨sf, hsf⟩ := hσs ⟨fr, hfrA⟩
  obtain ⟨sw, hsw⟩ := hσs ⟨fw, hfwA⟩
  have hunitz : ∀ s : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((σ s : A) : K) → s ∉ zc := by
    intro s hs hsz
    rw [hzc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hsz
    exact hsz ((hB.isU_iff _).1 hs)
  have hg0 : sf * sw ∉ zc := by
    apply hunitz
    rw [map_mul, hsf, hsw]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_mul hfrU hfwU
  set H := hpr * (sf * sw) with hH
  have hHz : H ∉ zc := by
    intro hmem
    rcases (‹zc.IsPrime›).mem_or_mem hmem with h | h
    · exact hprz h
    · exact hg0 h
  have hHU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((σ H : A) : K) := by
    have hm' : (⟨((σ H : A) : K), hAR (σ H).2⟩ : R) ∉ IsLocalRing.maximalIdeal R := by
      intro h; apply hHz; rw [hzc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff]; exact h
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hm'
    exact (hB.isU_iff _).2 hm'
  have h0 : ((σ H : A) : K) ≠ 0 := hHU.2.1
  set A3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A ((σ H : A) : K) with hA3
  set σ3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift σ H h0 with hσ3
  set C3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart C (algebraMap S (Localization.Away H)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.formallyEtale_algebraMap_localizationAway H) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.essFiniteType_algebraMap_localizationAway H) with hC3
  set L3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChartHom (p := p) L (algebraMap S (Localization.Away H)) (C₂ := C3) rfl (fun i => rfl) rfl
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart_equation C _ _ _) with hL3
  have hA3R : A3 ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv_le hAR hHU.2.2
  set z3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal σ3 hA3R with hz3
  have hσ3a : ∀ s : S, ((σ3 (algebraMap S _ s) : A3) : K) = ((σ s : A) : K) := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_algebraMap σ H h0 s
  have hgr0 : gr ≠ 0 := hgrU.2.1
  have hfr0 : fr ≠ 0 := hfrU.2.1
  have hσHe : ((σ H : A) : K) = fr * (((σ hpr : A) : K) * fw) := by
    rw [hH, map_mul, map_mul, hsf, hsw]; push_cast; ring
  have hfrA3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A fr ≤ A3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.adjoinInv_mono_of_dvd (A := A) (mul_mem (σ hpr).2 hfwA) hσHe h0
  have hfwe : ((σ H : A) : K) = fw * (((σ hpr : A) : K) * fr) := by rw [hσHe]; ring
  have hfwA3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A fw ≤ A3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.adjoinInv_mono_of_dvd (A := A) (mul_mem (σ hpr).2 hfrA) hfwe h0
  have hBA3 : B ≤ A3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B gr).trans (heq ▸ hfrA3)
  have hw0A3 : w0 ∈ A3 := hfwA3 (hfwT (Set.mem_insert _ _))
  have hw0iA3 : w0⁻¹ ∈ A3 := hfwA3 (hfwT (Set.mem_insert_of_mem _ rfl))
  have hgrinv : gr⁻¹ ∈ A3 := by
    have : gr⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B gr := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away B gr
    rw [heq.symm] at this; exact hfrA3 this
  have hσHA : ((σ H : A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B gr := by rw [← heq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A fr (σ H).2
  obtain ⟨n3, hn3⟩ := (hB.mem_away hgrB hgr0).1 hσHA
  set G := gr * (gr ^ n3 * ((σ H : A) : K)) with hG
  have hGB : G ∈ B := mul_mem hgrB hn3
  have hG0 : G ≠ 0 := mul_ne_zero hgr0 (mul_ne_zero (pow_ne_zero _ hgr0) h0)
  have hGinv : G⁻¹ ∈ A3 := by
    have e : G⁻¹ = gr⁻¹ ^ (n3 + 1) * ((σ H : A) : K)⁻¹ := by
      rw [hG]; simp only [mul_inv, inv_pow, pow_succ]; ring
    rw [e]; exact mul_mem (pow_mem hgrinv _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.inv_mem_adjoinInv A _)
  have hA3G : A3 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B G := by
    intro y hy
    obtain ⟨n1, hn1⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff (σ H).2 h0).1 hy
    have : ((σ H : A) : K) ^ n1 * y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B gr := by rw [← heq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A fr hn1
    obtain ⟨n2, hn2⟩ := (hB.mem_away hgrB hgr0).1 this
    refine (hB.mem_away hGB hG0).2 ⟨n1 + n2, ?_⟩
    have e : G ^ (n1 + n2) * y = (gr ^ n1 * (gr ^ n3 * ((σ H : A) : K)) ^ n2 * gr ^ (n3 * n1)) *
        (gr ^ n2 * (((σ H : A) : K) ^ n1 * y)) := by rw [hG]; ring
    rw [e]
    exact mul_mem (mul_mem (mul_mem (pow_mem hgrB _) (pow_mem hn3 _)) (pow_mem hgrB _)) hn2
  have hprodσ : ((σ3 (∏ l, C3.coord l ^ δ l) : A3) : K) = ∏ l, ((σ (C.coord l) : A) : K) ^ δ l := by
    have : (∏ l, C3.coord l ^ δ l) = algebraMap S (Localization.Away H) (∏ l, C.coord l ^ δ l) := by
      simp [map_prod, map_pow, C3, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart_coord]
    rw [this, hσ3a]; simp [map_prod, map_pow]
  have hpz3 : (p : Localization.Away H) ∈ z3 := by
    rw [hz3, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff]
    have e : ((σ3 (p : Localization.Away H) : A3) : K) = ((σ (p : S) : A) : K) := by
      rw [← map_natCast (algebraMap S (Localization.Away H)), hσ3a]
    have := hpz; rw [hzc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff] at this
    convert this using 2
  have htz3 : ∀ i ∈ C3.xs, C3.coord i ∈ z3 := by
    intro i hi
    rw [hz3, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff]
    convert hm ⟨i, hi⟩ using 2
    exact hσ3a (C.coord i)
  haveI : z3.IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal_isPrime σ3 hA3R
  refine ⟨Localization.Away H, inferInstance, C3, L3, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.logChartHomTilt L3, A3, σ3, z3, δ, f₀, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rfl
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isNormalAffineChart_adjoinInv_and_spec_eq hA (σ H).2 h0).1
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spec_adjoinInv_of_isUnitIn (σ H).2 h0 hRA hHU
  · exact fun R' hR' => hBW (hAB (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spec_and_isUnitIn_of_mem_spec_adjoinInv (σ H).2 h0 hR').1)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_surjective σ H h0 hσs
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart_equation]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.ker_localizationAwayLift σ H h0 _ hσk
  · intro s x hx
    show ((σ3 (algebraMap S _ (L.Φ s)) : A3) : K) = _
    rw [hσ3a, hcompat, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_eq_of_mk D hι s x hx]
  · exact ⟨L3.Φ.comp D.algΛ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.finiteType_algebraMap_localizationAway H).comp hFTS, rfl⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal_isPrime σ3 hA3R
  · exact hpz3
  · rw [hz3, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart_equation]
    have e : ((σ3 (algebraMap S (Localization.Away H) (C.equation p)) : A3) : K) = 0 := by
      rw [hσ3a, (RingHom.mem_ker).1 (by rw [hσk]; exact Ideal.subset_span rfl)]; rfl
    have hz0 : (⟨((σ3 (algebraMap S (Localization.Away H) (C.equation p)) : A3) : K),
        hA3R (σ3 (algebraMap S (Localization.Away H) (C.equation p))).2⟩ : R) = 0 := Subtype.ext (by rw [e]; rfl)
    rw [hz0]; exact (IsLocalRing.maximalIdeal R).zero_mem
  · exact htz3
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_nonUnitsIn_iff_comapMaximalIdeal hB σ3 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_surjective σ H h0 hσs) hA3R
  · exact hf₀T
  · exact hδ0
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_eq_spanIn_singleton_of_div_mem hf₀T hf₀0 (fun f hf => hBA3 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.div_mem_normalizedBlowupChart D.R f₀ hf))
  · rw [hprodσ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_singleton_eq_of_eq_unit_mul hw0A3 hw0iA3 hw0U.2.1 (by rw [hfw, mul_comm])
  · intro s'
    obtain ⟨m, u, a, a₁, hu, ha, ha₁, hai, ha₁i, e1, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_form_of_mem_away hB hch hTR hf₀T hf₀0 hGB hBA3 hG0 hA3G
      ((σ3 s' : A3) : K) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A3 G (σ3 s').2)
    rw [show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A3 G = A3 from _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.adjoinInv_eq_self hGinv] at hu
    exact ⟨m, u, a, a₁, hu, ha, ha₁, hai, ha₁i, e1, e2⟩
  · intro i hi
    have := hprime (sf * sw) hg0 i hi
    rw [Ideal.map_span, Set.image_pair, map_natCast] at this
    exact this
  · refine ⟨hA3R, inferInstance, hreg, fun i => ?_, ?_⟩
    · have := hm ⟨C3.xs.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem _ _ _⟩
      convert this using 2
      exact hσ3a _
    · have hinj : Function.Injective (fun i : Fin C3.xs.card =>
          (⟨C3.xs.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem C3.xs rfl i⟩ : C.xs)) :=
        fun i j h => (C3.xs.orderEmbOfFin rfl).injective (congrArg Subtype.val h)
      convert hli.comp _ hinj using 1
      funext i
      simp only [Function.comp_apply]
      congr 2
      exact Subtype.ext (hσ3a _)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.regular_localization_quotient_p p C3 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.intCast_quotient_finiteType M (L3.Φ.comp D.algΛ) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.finiteType_algebraMap_localizationAway H).comp hFTS) p) z3 hpz3 htz3
  · rw [hz3, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff]
    have e : ((σ3 (∏ l, C3.coord l ^ C3.α l) : A3) : K) = ((σ (∏ l, C.coord l ^ C.α l) : A) : K) := by
      have : (∏ l, C3.coord l ^ C3.α l) = algebraMap S (Localization.Away H) (∏ l, C.coord l ^ C.α l) := by
        show (∏ l, C3.coord l ^ C.α l) = _
        simp [map_prod, map_pow, C3, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart_coord]
      rw [this, hσ3a]
    have := hnu _ (hAR (σ (∏ l, C.coord l ^ C.α l)).2) hπA
    convert this using 2
end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ChartDataOfChart
