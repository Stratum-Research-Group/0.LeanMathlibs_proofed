import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.TiltChartEquation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.SupremumEqMonomial
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianDetNormLowerBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNormLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.TiltMaximumBound
section
open NNReal Classical
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_tiltChart (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p)) y = V.v (WittVector.constantCoeff y) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.map_equation_tiltChart, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.constantCoeff_eq_zero_of_mem_span_p {S : Type u} [CommRing S] (j : S →+* WittVector p O) {s : S} (hs : s ∈ Ideal.span {(p : S)}) :
    WittVector.constantCoeff (j s) = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
  rw [map_mul, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero, mul_zero]

variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.tiltMax_bound (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hkbU : ∀ f g : kb →+* O, f = g)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (γ : Fin D.n → ℕ)
    (I : Finset (Fin D.n))
    (hconst : ∀ (τP τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ τ' : D.S →+* O), D.IsChartTiltOf V τP τ → D.IsChartTiltOf V τQ τ' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) D.C τ τ' (fun i => if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τQ Tb = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb)
    (hιb : Function.Bijective D.ιb) (Rb : Subalgebra kb Kb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentation D Tb Rb C' L Lb A' σ' z δ f₀) (Del : S')
    (hDel : ∀ (j' : S' →+* WittVector p O) (τ' : Fin D.n → O)
      (J' : S' →+* MvPowerSeries (Fin D.n) (WittVector p O))
      (E : Fin D.n → MvPowerSeries (Fin D.n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (Lb.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).coord i)) = algebraMap (WittVector p O) _ (j' (Lb.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).coord i))) +
        algebraMap (WittVector p O) _ (j' (Lb.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del) :
    ∀ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' →
      V.v (τ' (Lb.Φ (∏ l, D.C.coord l ^ γ l))) ^ I.card ≤ V.v (τ' Del) := by
  obtain ⟨hΦ, -, -, -, hsurj, hker, hι, -, -, -, -, -, -, hf₀, hδ, hspanT, hspanf, hbir, -⟩ := hP
  set lb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D
  set T : Finset D.S := Tb.image lb with hTdef
  have hσ0 : ∀ s : S', ((σ' s : A') : Kb) = 0 → s ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p} := by
    intro s hs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.span_equation_tiltChart, ← hker]
    exact RingHom.mem_ker.2 (Subtype.ext hs)
  have hσΦ : ∀ x (hx : x ∈ D.Rb), ((σ' (Lb.Φ (lb x)) : A') : Kb) = x := fun x hx => by
    rw [← hΦ]; exact hι (lb x) ⟨x, hx⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing_spec D hx).symm
  have hK : ∀ s : D.S, Lb.Φ s ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p} → s ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p} := by
    intro s hs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.span_equation_tiltChart, ← hker] at hs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.span_equation_tiltChart]
    obtain ⟨x, hx⟩ := hιb.2 (Ideal.Quotient.mk _ s)
    have e := hι s x hx
    rw [hΦ, RingHom.mem_ker.1 hs] at e
    have hx0 : x = 0 := Subtype.ext (by rw [← e]; rfl)
    rw [hx0, map_zero] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.1 hx.symm
  have hspan1 : ∀ g ∈ Tb, ∃ c : S', ((σ' c : A') : Kb) * f₀ = g := by
    intro g hg
    have : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} := by rw [← hspanT]; exact Submodule.subset_span hg
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    obtain ⟨c, hc⟩ := hsurj a
    exact ⟨c, by rw [hc, ← ha]; rfl⟩
  have hspan2 : ∃ c : S', ((σ' c : A') : Kb) * f₀ = ((σ' (∏ l, C'.coord l ^ δ l) : A') : Kb) := by
    have : ((σ' (∏ l, C'.coord l ^ δ l) : A') : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} := by
      rw [hspanf]; exact Submodule.subset_span rfl
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    obtain ⟨c, hc⟩ := hsurj a
    exact ⟨c, by rw [hc, ← ha]; rfl⟩
  have hspan3 : ∀ g ∈ Tb, ∃ c : S', ((σ' c : A') : Kb) * ((σ' (∏ l, C'.coord l ^ δ l) : A') : Kb) = g := by
    intro g hg
    have : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' (∏ l, C'.coord l ^ δ l) : A') : Kb)} := by
      rw [← hspanf, ← hspanT]; exact Submodule.subset_span hg
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    obtain ⟨c, hc⟩ := hsurj a
    exact ⟨c, by rw [hc, ← ha]; rfl⟩
  have h1 : lb f₀ ∈ T := Finset.mem_image_of_mem lb hf₀
  have h2 : ∀ f ∈ T, ∃ c : S', Lb.Φ f - Lb.Φ (lb f₀) * c ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p} := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨c, hc⟩ := hspan1 g hg
    refine ⟨c, hσ0 _ ?_⟩
    rw [map_sub, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, hσΦ g (hTb g hg), hσΦ f₀ (hTb f₀ hf₀), ← hc]
    ring
  have h6 : ∀ (j' : S' →+* WittVector p O) (τ' : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j' τ' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) →
      (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) (j' (Lb.Φ f)) : ℝ)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) (j' (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l ^ δ l)) := by
    intro j' τ' _ _
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_tiltChart]
    set τ := WittVector.constantCoeff.comp j' with hτ
    have hτp : ∀ s ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p}, τ s = 0 := fun s hs => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.span_equation_tiltChart] at hs; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.constantCoeff_eq_zero_of_mem_span_p j' hs
    have hτe : ∀ s t : S', s - t ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p} → τ s = τ t := fun s t h =>
      sub_eq_zero.1 (by rw [← map_sub]; exact hτp _ h)
    have hx : ∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l ^ δ l = ∏ l, C'.coord l ^ δ l := rfl
    rw [hx]
    change (⨆ f ∈ T, (V.v (τ (Lb.Φ f)) : ℝ)) = V.v (τ (∏ l, C'.coord l ^ δ l))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_image_eq Tb lb (fun f => (V.v (τ (Lb.Φ f)) : ℝ)) (fun _ => NNReal.coe_nonneg _)]
    apply le_antisymm
    · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (NNReal.coe_nonneg _) (fun g hg => ?_)
      obtain ⟨c, hc⟩ := hspan3 g hg
      have e : τ (Lb.Φ (lb g)) = τ (c * ∏ l, C'.coord l ^ δ l) := hτe _ _ (hσ0 _ (by
        rw [map_sub, Subalgebra.coe_sub, hσΦ g (hTb g hg), map_mul, Subalgebra.coe_mul, hc, sub_self]))
      rw [e, map_mul, map_mul]
      exact_mod_cast mul_le_of_le_one_left (zero_le) (V.le_one _)
    · obtain ⟨c, hc⟩ := hspan2
      have e : τ (∏ l, C'.coord l ^ δ l) = τ (c * Lb.Φ (lb f₀)) := hτe _ _ (hσ0 _ (by
        rw [map_sub, Subalgebra.coe_sub, map_mul, Subalgebra.coe_mul, hσΦ f₀ (hTb f₀ hf₀), hc, sub_self]))
      refine le_trans ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem Tb (fun f => (V.v (τ (Lb.Φ (lb f))) : ℝ)) hf₀)
      rw [e, map_mul, map_mul]
      exact_mod_cast mul_le_of_le_one_left (zero_le) (V.le_one _)
  have h5 : ∀ (j j'' : D.S →+* WittVector p O) (τ₀ τ₀'' : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) j τ₀ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) j'' τ₀'' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j'' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) j j''
        (fun i => if i ∈ I then (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).coord l ^ γ l)) : ℝ)
          else 1) →
      (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j'' f) : ℝ)) =
        ⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j f) : ℝ) := by
    intro j j'' τ₀ τ₀'' hj hj'' _ _ hin
    obtain ⟨τP, hτP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.exists_tiltPoint_of_isLift V hkbU D j τ₀ hj
    obtain ⟨τQ, hτQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.exists_tiltPoint_of_isLift V hkbU D j'' τ₀'' hj''
    have hin' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) D.C (WittVector.constantCoeff.comp j) (WittVector.constantCoeff.comp j'')
        (fun i => if i ∈ I then (V.v ((WittVector.constantCoeff.comp j) (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) := by
      obtain ⟨hsc, hb⟩ := hin
      refine ⟨fun s => ?_, fun i => ?_⟩
      · have := hsc s
        simpa [RingHom.comp_apply, map_sub] using this
      · have := hb i
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_tiltChart, map_sub] at this
        exact this
    have e := hconst τP τQ _ _ hτP hτQ hin'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.tiltMax_eq_iSup V D τQ _ hτQ Tb hTb, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.tiltMax_eq_iSup V D τP _ hτP Tb hTb] at e
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_tiltChart]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_image_eq Tb lb (fun f => (V.v (WittVector.constantCoeff (j'' f)) : ℝ)) (fun _ => NNReal.coe_nonneg _),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_image_eq Tb lb (fun f => (V.v (WittVector.constantCoeff (j f)) : ℝ)) (fun _ => NNReal.coe_nonneg _)]
    exact e
  let ιR : D.Rb →+* D.S ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p} :=
    (Ideal.quotEquivOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.span_equation_tiltChart D.C).symm).toRingHom.comp D.ιb
  have hιR : ∀ x (hx : x ∈ D.Rb), Ideal.Quotient.mk _ (lb x) = ιR ⟨x, hx⟩ := fun x hx => by
    change _ = Ideal.quotEquivOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.span_equation_tiltChart D.C).symm (D.ιb ⟨x, hx⟩)
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing_spec D hx, Ideal.quotEquivOfEq_mk]
  have hbd : ∀ (m : ℕ) (a : Kb) (ha : a ∈ D.Rb),
      a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ m : Submodule D.Rb Kb) : Set Kb) →
      ∀ (j : D.S →+* WittVector p O) (τ₀ : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) j τ₀ →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j (lb a)) : ℝ) ≤
          (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j f) : ℝ)) ^ m := by
    intro m a ha hai j τ₀ hj hd
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_image_eq Tb lb (fun f => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j f) : ℝ))
      (fun _ => NNReal.coe_nonneg _)]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientUntiltNormLift V hAC kb Kb D.n D.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) D.Rb ιR Tb lb m a (lb a) hTb
      (fun f hf => hιR f (hTb f hf)) ha (hιR a ha) hai j τ₀ hj hd
  have h3 : ∀ s' : S', ∃ (m : ℕ) (u : S') (a a₁ : D.S),
      IsUnit (Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p}) u) ∧
      Lb.Φ (lb f₀) ^ m * u - Lb.Φ a₁ ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p} ∧
      Lb.Φ (lb f₀) ^ m * u * s' - Lb.Φ a ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p} ∧
      ∀ (j : D.S →+* WittVector p O) (τ₀ : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) j τ₀ →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j a) : ℝ) ≤
          (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j f) : ℝ)) ^ m ∧
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j a₁) : ℝ) ≤
          (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).equation p)) (j f) : ℝ)) ^ m := by
    intro s'
    obtain ⟨m, u, a, a₁, hu, ha, ha₁, hai, ha₁i, he1, he2⟩ := hbir s'
    obtain ⟨ut, hut⟩ := hsurj ⟨u, hu.1⟩
    obtain ⟨vt, hvt⟩ := hsurj ⟨u⁻¹, hu.2.2⟩
    refine ⟨m, ut, lb a, lb a₁, ?_, hσ0 _ ?_, hσ0 _ ?_, fun j τ₀ hj hd =>
      ⟨hbd m a ha hai j τ₀ hj hd, hbd m a₁ ha₁ ha₁i j τ₀ hj hd⟩⟩
    · refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ vt) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      refine hσ0 _ ?_
      rw [map_sub, map_mul, hut, hvt, map_one]
      change u * u⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ hu.2.1, sub_self]
    · rw [map_sub, map_mul, map_pow, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
        hσΦ f₀ (hTb f₀ hf₀), hσΦ a₁ ha₁, hut]
      change f₀ ^ m * u - a₁ = 0
      rw [he1, sub_self]
    · rw [map_sub, map_mul, map_mul, map_pow, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul,
        Subalgebra.coe_pow, hσΦ f₀ (hTb f₀ hf₀), hσΦ a ha, hut]
      change f₀ ^ m * u * _ - a = 0
      rw [he2, sub_self]
  intro τ' ht
  obtain ⟨j', hj', hd', hcc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.exists_teichmullerLift_of_isTiltPoint V C' τ' ht
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.jacobianDetNormLowerBound V D.n D.S S' hAC (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lb Del T γ I δ (lb f₀) hδ hK h1 h2 h3
    hDel h5 h6 j' _ hj' hd'
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_tiltChart] at key
  rw [← hcc]
  exact_mod_cast key

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.TiltMaximumBound
