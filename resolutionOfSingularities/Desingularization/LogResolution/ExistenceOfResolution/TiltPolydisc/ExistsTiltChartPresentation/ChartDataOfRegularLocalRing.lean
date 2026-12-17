import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.ChartOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.NormalizedBlowupChartBounds
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.RegularQuotientCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SaturatingUnits
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SpanAndPullback
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.TiltChartSurjection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.AwayLiftKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.ChartDataAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.FiniteTypeAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.LiftToField
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocalRingCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.ChartDataOfRegularLocalRing
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.away_mono {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] {A B : Subalgebra kb Kb} (h : A ≤ B)
    (F : Kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A F ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B F :=
  Algebra.adjoin_le (Set.union_subset (fun _ hx => Algebra.subset_adjoin (Or.inl (h hx)))
    (fun _ hx => Algebra.subset_adjoin (Or.inr hx)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.exists_tiltChartData_of_isRegularLocalRing {p : ℕ} [Fact p.Prime] {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    [Field kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hMP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DvdMonomialIsUnitMulMonomial.{u}) (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.LocalizedEquationQuotientIsRegular.{u})
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hιb : Function.Bijective D.ιb) (hft : D.algΛ.FiniteType) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb)
    (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (mπ : ℕ)
    (hπm : ((D.πRb : D.Rb) : Kb) ^ mπ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn D.Rb (Tb : Set Kb))
    (f₀ : Kb) (hf₀ : f₀ ∈ Tb) (hf₀0 : f₀ ≠ 0)
    (hNW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) f₀) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb)))
    (Rb : Subalgebra kb Kb) [IsLocalRing Rb] (hregRb : IsRegularLocalRing Rb)
    {S'' : Type u} [CommRing S''] (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'') (A'' : Subalgebra kb Kb) (σ'' : S'' →+* A'')
    (hsurj : Function.Surjective σ'') (hker : RingHom.ker σ'' = Ideal.span {(p : S'')})
    (hchA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A'') (hsubA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A'' ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) f₀)) (hRbA : Rb ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A'')
    (hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((D.πRb : D.Rb) : Kb)} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((σ'' (∏ l, C''.coord l ^ C''.α l) : A'') : Kb)})
    (h1 : (1 : Kb) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((D.πRb : D.Rb) : Kb)})
    (L0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) C'') (hΦft : L0.Φ.FiniteType)
    (hΦσ : ∀ s, ((σ'' (L0.Φ s) : A'') : Kb) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hιb s : D.Rb) : Kb))
    (hm : ∀ l : C''.xs, (⟨((σ'' (C''.coord l) : A'') : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec hRbA (σ'' (C''.coord l)).2⟩ : Rb) ∈
      maximalIdeal Rb)
    (hli : LinearIndependent (ResidueField Rb) (fun l : C''.xs => (maximalIdeal Rb).toCotangent ⟨_, hm l⟩)) :
    ∃ (S' : Type u) (_ : CommRing S') (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
      (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
      (δ : Fin D.n → ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentationAtBoundary D Tb Rb C' L Lb A' σ' z δ f₀ := by
  classical
  have hAR : A'' ≤ Rb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec hRbA
  set N := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) f₀ with hNdef
  have hNA : N ≤ A'' := fun x hx => hB.mem_local.2 fun R hR => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec (hsubA hR) hx
  have hRbN : Rb ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec N := hsubA hRbA
  have hRN : D.Rb ≤ N := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_normalizedBlowupChart _ _ _
  set X : Fin D.n → Kb := fun l => ((σ'' (C''.coord l) : A'') : Kb) with hXdef
  have hxR : ∀ l ∈ C''.xs, X l ∈ Rb := fun l _ => hAR (σ'' (C''.coord l)).2
  have hPiX : ((σ'' (∏ l, C''.coord l ^ C''.α l) : A'') : Kb) = ∏ l, X l ^ C''.α l := by simp [X]
  have hσp : σ'' (p : S'') = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
  have hpz0 : (p : S'') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_comapMaximalIdeal_iff]
    have : (⟨((σ'' (p : S'') : A'') : Kb), hAR (σ'' (p : S'')).2⟩ : Rb) = 0 := Subtype.ext (by simp [hσp])
    rw [this]; exact zero_mem _
  have hxαz0 : (∏ l, C''.coord l ^ C''.α l) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_comapMaximalIdeal_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    apply h1
    rw [hpi]
    refine Submodule.mem_span_singleton.2 ⟨v, ?_⟩
    have := congrArg Subtype.val hv
    simpa [Subalgebra.smul_def] using this
  have htz0 : ∀ i ∈ C''.xs, C''.coord i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR := fun i hi => hm ⟨i, hi⟩
  have hFFz0 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift D L0).equation p ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR := by
    show (p : S'') - (∏ l, C''.coord l ^ C''.α l) * (L0.wπ * L0.Φ D.C.g) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR
    exact Ideal.sub_mem _ hpz0 (Ideal.mul_mem_right _ _ hxαz0)
  have hf₀N : ∀ f ∈ Tb, f / f₀ ∈ N := fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.div_mem_normalizedBlowupChart D.Rb f₀ (Finset.mem_coe.2 hf)
  have hspanN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn N (Tb : Set Kb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn N {f₀} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_eq_spanIn_singleton_of_div_mem (Finset.mem_coe.2 hf₀) hf₀0 (fun f hf => hf₀N f (Finset.mem_coe.1 hf))
  have hNRb : N ≤ Rb := hNA.trans hAR
  have hspanRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb (Tb : Set Kb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {f₀} := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.spanIn_eq_of_le hNRb hspanN
  have hπRb : ((D.πRb : D.Rb) : Kb) ^ mπ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {f₀} := by
    rw [← hspanRb]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_mono (hRN.trans hNRb) hπm
  obtain ⟨c, hc, hcf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.1 hπRb
  have hPimem : ((σ'' (∏ l, C''.coord l ^ C''.α l) : A'') : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((D.πRb : D.Rb) : Kb)} := by
    rw [hpi]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_of_mem rfl
  obtain ⟨r', hr', hr'e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_singleton_iff.1 hPimem
  have hf₀Rb : f₀ ∈ Rb := (hRN.trans hNRb) (hTb f₀ hf₀)
  have hdiv : ∏ l, X l ^ (mπ * C''.α l) = f₀ * (r' ^ mπ * c) := by
    have e1 : ∏ l, X l ^ (mπ * C''.α l) = (∏ l, X l ^ C''.α l) ^ mπ := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun l _ => by rw [← pow_mul, mul_comm]
    rw [e1, ← hPiX, hr'e, mul_pow, hcf]; ring
  obtain ⟨δ, hδ0, w, hwU, hf₀w⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.eq_unit_mul_monomial_of_dvd hMP hregRb C''.xs X hxR hm hli (fun l => mπ * C''.α l)
    (fun l hl => by simp [C''.α_zero l hl]) f₀ hf₀Rb (r' ^ mπ * c) (mul_mem (pow_mem hr' mπ) hc) hdiv
  choose s0 hs0A hs0U hs0sat using fun l : Fin D.n => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.exists_saturating_unit hB hchA hRbA (x := X l)
  obtain ⟨G, hG⟩ := hchA.1
  set Tsp : Set Kb := (G : Set Kb) ∪ {w, w⁻¹} ∪ Set.range (fun l => (s0 l)⁻¹) with hTsp
  have hTfin : Tsp.Finite := (G.finite_toSet.union (Set.toFinite _)).union (Set.finite_range _)
  have hTRb : Tsp ⊆ Rb := by
    rintro x ((hx | hx) | ⟨l, rfl⟩)
    · exact hAR (by rw [← hG]; exact Algebra.subset_adjoin hx)
    · rcases hx with rfl | rfl
      · exact hwU.1
      · exact hwU.2.2
    · exact (hs0U l).2.2
  obtain ⟨F, hFN, hFU, hTF⟩ := hB.spread hRbN hTfin hTRb
  have hAN : A'' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away N F := by
    rw [← hG]; exact Algebra.adjoin_le (fun x hx => hTF (Or.inl (Or.inl hx)))
  have hNFle : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away N F ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A'' F := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.away_mono hNA F
  have hFA : F ∈ A'' := hNA hFN
  obtain ⟨hf, hhf⟩ := hsurj ⟨F, hFA⟩
  have hFeq : F = ((σ'' hf : A'') : Kb) := by rw [hhf]
  subst hFeq
  have hh0 : ((σ'' hf : A'') : Kb) ≠ 0 := hFU.2.1
  have hh : hf ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_comapMaximalIdeal_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]; exact (hB.isU_iff _).1 hFU
  have hd : Disjoint ((Submonoid.powers hf : Submonoid S'') : Set S'') ↑(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, rfl⟩ hm'
    exact hh ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal_isPrime σ'' hAR).mem_of_pow_mem e hm')
  have hcompat : ∀ s' : S'', ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0 (algebraMap S'' (Localization.Away hf) s') :
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A'' ((σ'' hf : A'') : Kb)) : Kb) = ((σ'' s' : A'') : Kb) := fun s' => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap A'' σ'' hf hh0 s'
  obtain ⟨hA'c, hspec'⟩ := hB.away_chart hchA (σ'' hf).2 hh0
  have hA'R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.away_le_of_isUnitIn hB (σ'' hf).2 hh0 hAR hFU
  let C' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift D L0) hf
  let L := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartHomMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.liftToChartOfLift D L0) (algebraMap S'' (Localization.Away hf)) C' rfl (fun _ => rfl) rfl
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_equation (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift D L0) hf)
  let Lb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartHomMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltLiftToChartOfLift D L0) (algebraMap S'' (Localization.Away hf)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') rfl (fun _ => rfl) rfl
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.tilt_equation_eq_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift D L0) _ _)
  refine ⟨Localization.Away hf, inferInstance, C', L, Lb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A'' ((σ'' hf : A'') : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0,
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR).map (algebraMap S'' _), δ, ?_⟩
  have hzP : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR).map (algebraMap S'' (Localization.Away hf))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers hf) _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal_isPrime σ'' hAR) hd
  have hpz : ((p : ℕ) : Localization.Away hf) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR).map (algebraMap S'' _) := by
    rw [← map_natCast (algebraMap S'' (Localization.Away hf))]; exact Ideal.mem_map_of_mem _ hpz0
  have hFFz : C'.equation p ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR).map (algebraMap S'' _) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_equation]; exact Ideal.mem_map_of_mem _ hFFz0
  have hsurj' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_surjective hB A'' σ'' hsurj hf hh0
  have hker' : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0) = Ideal.span {((p : ℕ) : Localization.Away hf)} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_ker hB A'' σ'' hf hh0 _ hker, map_natCast]
  have hN' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mem_nonUnitsIn_iff_awayLift hB Rb A'' σ'' hsurj hf hh0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal σ'' hAR) hAR hFU (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_nonUnitsIn_iff_comapMaximalIdeal hB σ'' hsurj hAR)
  have hRbA' : Rb ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A'' ((σ'' hf : A'') : Kb)) := by rw [hspec']; exact ⟨hRbA, hFU⟩
  have hpart0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C''.xs.card =>
      (⟨X (C''.xs.orderEmbOfFin rfl i), hxR _ (C''.xs.orderEmbOfFin_mem rfl i)⟩ : Rb)) := by
    have hfun : (fun i : Fin C''.xs.card =>
        (⟨X (C''.xs.orderEmbOfFin rfl i), hxR _ (C''.xs.orderEmbOfFin_mem rfl i)⟩ : Rb)) =
        fun i => (⟨X ((C''.xs.orderIsoOfFin rfl i : C''.xs) : Fin D.n), hxR _ (C''.xs.orderIsoOfFin rfl i).2⟩ : Rb) := by
      funext i; apply Subtype.ext; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.orderIsoOfFin_coe_eq_orderEmbOfFin]
    rw [hfun]
    exact ⟨fun i => hm (C''.xs.orderIsoOfFin rfl i), hli.comp _ (C''.xs.orderIsoOfFin rfl).injective⟩
  have hpart : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => (⟨((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0 (C'.coord (C'.xs.orderEmbOfFin rfl i)) :
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A'' ((σ'' hf : A'') : Kb)) : Kb), hA'R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0 (C'.coord (C'.xs.orderEmbOfFin rfl i))).2⟩ : Rb)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isPartOfRegularSystemOfParameters_congr _ _ _ _ (fun i => hcompat _) hpart0
  have hne : C'.xs.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have he' : C''.xs = ∅ := he
    have h1' : (∏ l, C''.coord l ^ C''.α l) = 1 := Finset.prod_eq_one fun l _ => by
      rw [C''.α_zero l (by rw [he']; simp), pow_zero]
    rw [h1'] at hxαz0
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.comapMaximalIdeal_isPrime σ'' hAR).ne_top ((Ideal.eq_top_iff_one _).2 hxαz0)
  refine ⟨⟨rfl, hA'c, hRbA', ?_, hsurj', hker', ?_, ⟨(algebraMap S'' _).comp (L0.Φ.comp D.algΛ), ?_, rfl⟩, hzP, hpz,
    hFFz, fun i hi => Ideal.mem_map_of_mem _ (htz0 i hi), hN', hf₀, hδ0, ?_, ?_, ?_, ?_,
    ⟨hA'R, inferInstance, hregRb, hpart⟩,
    hReg kb Kb p D.n _ C' _ Rb _ _ hA'R hsurj' hker' hzP hRbA' hN' hregRb hpart hne hpz hFFz⟩, ?_⟩
  · rw [hspec']; exact fun R hR => hNW (hsubA hR.1)
  · intro s x hx
    show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0 (algebraMap S'' _ (L0.Φ s)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A'' _) : Kb) = x
    rw [hcompat, hΦσ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_eq_of_mk D hιb x s hx]
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.algebraMap_localizationAway_finiteType hf).comp (hΦft.comp hft)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_eq_spanIn_singleton_of_div_mem (Finset.mem_coe.2 hf₀) hf₀0 (fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.le_away _ _ (hNA (hf₀N f (Finset.mem_coe.1 hf))))
  · have e : (∏ l, C'.coord l ^ δ l) = algebraMap S'' (Localization.Away hf) (∏ l, C''.coord l ^ δ l) := by
      simp only [map_prod, map_pow]; rfl
    rw [e, hcompat]
    have hXδ : ((σ'' (∏ l, C''.coord l ^ δ l) : A'') : Kb) = ∏ l, X l ^ δ l := by simp [X]
    rw [hXδ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_singleton_eq_of_eq_unit_mul (hNFle (hTF (Or.inl (Or.inr (Set.mem_insert _ _)))))
      (hNFle (hTF (Or.inl (Or.inr (Set.mem_insert_of_mem _ rfl))))) hwU.2.1 hf₀w
  · intro s'
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.exists_form_of_mem_away hB hch hTb hf₀ hf₀0 hFN hNA hh0 hAN _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0 s').2
  · intro i hi
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.span_pair_isPrime_of_ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0) hsurj' _ _ hker'
    have hσt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A'' σ'' hf hh0 (C'.coord i) = ⟨X i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.le_away _ _ (σ'' (C''.coord i)).2⟩ := Subtype.ext (hcompat _)
    rw [hσt]
    have hP : (Ideal.span {(⟨X i, hxR i hi⟩ : Rb)}).IsPrime := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isPrime_span_image_of_isRegularLocalRing (fun l : C''.xs => (⟨X l, hxR l l.2⟩ : Rb)) (fun l => hm l) hli hregRb
        {⟨i, hi⟩}
      rwa [Set.image_singleton] at this
    obtain ⟨hpr, hne1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_singleton_prime_of_isPrime (hxR i hi) hP
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.span_singleton_isPrime_of_saturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.le_away _ _) hA'R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.exists_eq_div_of_mem_away hB (σ'' hf).2 hh0) (σ'' (C''.coord i)).2 (hs0U i).2.1
      (hNFle (hTF (Or.inr ⟨i, rfl⟩))) (hs0sat i) hpr hne1
  · have e : (∏ l, C'.coord l ^ C'.α l) = algebraMap S'' (Localization.Away hf) (∏ l, C''.coord l ^ C''.α l) := by
      simp only [map_prod, map_pow]; rfl
    rw [e]; exact Ideal.mem_map_of_mem _ hxαz0

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.ChartDataOfRegularLocalRing
