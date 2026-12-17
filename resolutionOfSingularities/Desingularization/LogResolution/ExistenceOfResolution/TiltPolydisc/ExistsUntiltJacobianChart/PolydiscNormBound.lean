import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianDetNormLowerBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogLiftAndSncTheorems
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNormLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityOverIntLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.PolydiscNormBound
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (f : K) : D.S :=
  if h : f ∈ D.R then (Ideal.Quotient.mk_surjective (D.ι ⟨f, h⟩)).choose else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing_spec (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {f : K} (hf : f ∈ D.R) :
    Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f) = D.ι ⟨f, hf⟩ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing
  rw [dif_pos hf]
  exact (Ideal.Quotient.mk_surjective (D.ι ⟨f, hf⟩)).choose_spec
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.iSup_image_eq {α β : Type*} [DecidableEq β] (T : Finset α) (e : α → β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (⨆ f ∈ T.image e, g f) = ⨆ f ∈ T, g (e f) := by
  apply le_antisymm
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg T _ (fun a => hg _)) (fun f hf => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T (fun x => g (e x)) hx
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg _ g hg)
      (fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem _ g (Finset.mem_image_of_mem e hf))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.map_mem_span_singleton {S' : Type u} [CommRing S'] (j' : S' →+* WittVector p O) {c x : S'} (hx : x ∈ Ideal.span {c}) :
    j' x ∈ Ideal.span {j' c} := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.untilt_norm_le_on_polydisc (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    (Mz : Submonoid ℤ) [IsLocalization Mz Λ]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (R : Subalgebra Λ K) (hιs : Function.Surjective D.ι)
    (hT : ∀ f ∈ T, f ∈ D.R) (γ : Fin D.n → ℕ) (I : Finset (Fin D.n))
    (hpoly : ∀ (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j j' : D.S →+* WittVector p O), D.IsChartLiftOf V P j → D.IsChartLiftOf V Q j' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) D.C j j'
        (fun i => if i ∈ I then (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm Q T = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'))
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S') (δ : Fin D.n → ℕ) (f₀ : K)
    (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentation D T R C' L Lb A' σ' z δ f₀) (Del : S')
    (hDel : ∀ (j' : S' →+* WittVector p O) (τ' : Fin D.n → O) (J' : S' →+* MvPowerSeries (Fin D.n) (WittVector p O))
      (E : Fin D.n → MvPowerSeries (Fin D.n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (D.C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (D.C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (D.C.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del) :
    ∀ (j' : S' →+* WittVector p O) (τ' : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (∏ l, D.C.coord l ^ γ l))) ^ I.card ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' Del) := by
  classical
  obtain ⟨-, -, -, -, hsurj, hker, hι, -, -, -, -, -, -, hf₀, hδ, hspan1, hspan2, hform, -⟩ := hpack
  set TS : Finset D.S := T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D) with hTS
  have hΦ : ∀ g (hg : g ∈ D.R), ((σ' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D g)) : A') : K) = g :=
    fun g hg => hι _ ⟨g, hg⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing_spec D hg).symm
  have hkerm : ∀ x : S', ((σ' x : A') : K) = 0 → x ∈ Ideal.span {C'.equation p} := by
    intro x hx
    rw [← hker]
    exact RingHom.mem_ker.2 (Subtype.ext hx)
  have hgen : ∀ f ∈ TS, ∃ c : S', L.Φ f - L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f₀) * c ∈ Ideal.span {C'.equation p} := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    have hgs : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} := by
      rw [← hspan1]
      exact Submodule.subset_span hg
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 hgs
    obtain ⟨c, rfl⟩ := hsurj c'
    refine ⟨c, hkerm _ ?_⟩
    rw [map_sub, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, hΦ g (hT g hg), hΦ f₀ (hT f₀ hf₀), ← hc',
      Subalgebra.smul_def]
    ring
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.jacobianDetNormLowerBound V D.n D.S S' hAC D.C C' L Del TS γ I δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f₀) hδ ?_ (Finset.mem_image_of_mem _ hf₀) hgen ?_
    hDel ?_ ?_
  · intro s hs
    obtain ⟨x, hx⟩ := hιs (Ideal.Quotient.mk _ s)
    have h1 := hι s x hx
    have h0 : ((σ' (L.Φ s) : A') : K) = 0 := by
      rw [← hker] at hs
      rw [RingHom.mem_ker.1 hs]
      rfl
    have hx0 : x = 0 := Subtype.ext (by rw [← h1, h0]; rfl)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hx, hx0, map_zero]
  · intro s'
    obtain ⟨m, u, a, a₁, hu, ha, ha₁, hai, ha₁i, he₁, he₂⟩ := hform s'
    obtain ⟨uS, huS⟩ := hsurj ⟨u, hu.1⟩
    obtain ⟨vS, hvS⟩ := hsurj ⟨u⁻¹, hu.2.2⟩
    refine ⟨m, uS, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D a₁, ?_, ?_, ?_, fun j τ₀ hj hd => ⟨?_, ?_⟩⟩
    · refine isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk _ vS, ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      apply hkerm
      simp only [map_sub, map_mul, map_one, huS, hvS, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]
      rw [mul_inv_cancel₀ hu.2.1, sub_self]
    · apply hkerm
      simp only [map_sub, map_mul, map_pow, huS, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
        hΦ f₀ (hT f₀ hf₀), hΦ a₁ ha₁]
      rw [he₁, sub_self]
    · apply hkerm
      simp only [map_sub, map_mul, map_pow, huS, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
        hΦ f₀ (hT f₀ hf₀), hΦ a ha]
      rw [he₂, sub_self]
    · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientUntiltNormLift V hAC Λ K D.n D.S D.C D.R D.ι T (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D) m a (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D a) hT
        (fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing_spec D (hT f hf)) ha (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing_spec D ha) hai j τ₀ hj hd
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.iSup_image_eq T (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D) _ (fun _ => NNReal.coe_nonneg _)]
      exact this
    · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientUntiltNormLift V hAC Λ K D.n D.S D.C D.R D.ι T (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D) m a₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D a₁) hT
        (fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing_spec D (hT f hf)) ha₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing_spec D ha₁) ha₁i j τ₀ hj hd
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.iSup_image_eq T (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D) _ (fun _ => NNReal.coe_nonneg _)]
      exact this
  · intro j j'' τ₀ τ₀'' hj hj'' hd hd'' hin
    have hΛ : ∀ (k : D.S →+* WittVector p O), ∀ a : Λ, k (D.algΛ a) = algebraMap Λ (WittVector p O) a :=
      fun k a => by
        have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique.ringHom_eq_of_isLocalization_int Mz (k.comp D.algΛ) (algebraMap Λ (WittVector p O))
        exact RingHom.congr_fun this a
    obtain ⟨P, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsUntiltPointOfChartLift (V := V) Λ K kb Kb hAC D j τ₀ (hΛ j) hj hd
    obtain ⟨Q, hQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsUntiltPointOfChartLift (V := V) Λ K kb Kb hAC D j'' τ₀'' (hΛ j'') hj'' hd''
    have e := hpoly P Q j j'' hP hQ hin
    have hU : ∀ (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (k : D.S →+* WittVector p O), D.IsChartLiftOf V P' k →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P' T = ⨆ f ∈ TS, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (k (D.C.equation p)) (k f) : ℝ) := by
      intro P' k hk
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.iSup_image_eq T (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D) _ (fun _ => NNReal.coe_nonneg _)]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm
      refine iSup_congr fun f => iSup_congr fun hf => ?_
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D P' k hk ⟨f, hT f hf⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing_spec D (hT f hf))
    rw [← hU Q j'' hQ, ← hU P j hP, e]
  · intro j' τ' hj' hd'
    have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd'
    have hcong : ∀ x y : S', x - y ∈ Ideal.span {C'.equation p} →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' y) :=
      fun x y h => hN.2.2.2.2.2.2.1 _ _ (by rw [← map_sub]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.map_mem_span_singleton j' h)
    have h2 : ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} := by
      rw [hspan2]
      exact Submodule.subset_span rfl
    have h3 : f₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' (∏ l, C'.coord l ^ δ l) : A') : K)} := by
      rw [← hspan2]
      exact Submodule.subset_span rfl
    obtain ⟨b', hb'⟩ := Submodule.mem_span_singleton.1 h2
    obtain ⟨b, rfl⟩ := hsurj b'
    obtain ⟨a', ha'⟩ := Submodule.mem_span_singleton.1 h3
    obtain ⟨a, rfl⟩ := hsurj a'
    have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f₀))) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' b) := by
      rw [← hN.2.1, ← map_mul]
      apply hcong
      apply hkerm
      rw [map_sub, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, hΦ f₀ (hT f₀ hf₀), ← hb', Subalgebra.smul_def]
      ring
    have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f₀))) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' a) := by
      rw [← hN.2.1, ← map_mul]
      apply hcong
      apply hkerm
      rw [map_sub, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, hΦ f₀ (hT f₀ hf₀), ← ha', Subalgebra.smul_def]
      ring
    have hle1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l)) ≤
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f₀))) := by
      rw [e1]
      exact mul_le_of_le_one_right zero_le (hN.2.2.2.2.2.1 _)
    have hle2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f₀))) ≤
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l)) := by
      rw [e2]
      exact mul_le_of_le_one_right zero_le (hN.2.2.2.2.2.1 _)
    have hleT : ∀ f ∈ TS, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ f)) ≤
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f₀))) := by
      intro f hf
      obtain ⟨c, hc⟩ := hgen f hf
      rw [hcong _ _ hc, map_mul, hN.2.1]
      exact mul_le_of_le_one_right zero_le (hN.2.2.2.2.2.1 _)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.iSup_mem_eq_of_forall_le TS (fun f => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ f))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.liftToChartRing D f₀)
      (Finset.mem_image_of_mem _ hf₀) hleT, le_antisymm hle2 hle1]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.PolydiscNormBound
