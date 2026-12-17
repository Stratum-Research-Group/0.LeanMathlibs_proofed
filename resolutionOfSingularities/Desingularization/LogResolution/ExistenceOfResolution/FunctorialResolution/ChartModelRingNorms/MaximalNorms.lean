import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.ChartEquivalenceInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.IdealSupNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IdealNormGluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.MaximalNorms
open AlgebraicGeometry NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.quotientMap_bijective_of_equiv {S S' : Type u} [CommRing S] [CommRing S'] (σ : S ≃+* S') (a : S) (a' : S') (ha : σ a = a')
    (φ : S ⧸ Ideal.span {a} →+* S' ⧸ Ideal.span {a'})
    (hφ : ∀ s, φ (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (σ s)) : Function.Bijective φ := by
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hφ, hφ, Ideal.Quotient.eq, ← map_sub, Ideal.mem_span_singleton'] at hxy
    obtain ⟨c, hc⟩ := hxy
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨σ.symm c, σ.injective ?_⟩
    rw [map_mul, σ.apply_symm_apply, ha, hc]
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ (σ.symm y), by rw [hφ, σ.apply_symm_apply]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.eq_specIdealSheaf_globalIdeal {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    I = _root_.Desingularization.Blowup.specIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  show I.ideal ⟨⊤, isAffineOpen_top _⟩ = (_root_.Desingularization.Blowup.specIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I)).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal
  rw [Ideal.map_map]
  have hid : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing R) = RingHom.id _ := by
    ext x
    exact congrArg (fun f => CommRingCat.Hom.hom f x) (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id
  rw [hid]
  exact (Ideal.map_id _).symm

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.untiltNorm_isMultiplicativeNonarchimedean (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {S : Type*} [CommRing S]
    (j : S →+* WittVector p O) :
    (∀ x y, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j (x * y)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j x) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j y)) ∧
    (∀ x y, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j (x + y)) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j x)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j y))) ∧
    (∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j x) ≤ 1) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j 0) = 0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j 1) = 1 ∧
    ∀ x, j x ∈ Ideal.span {ξ} → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j x) = 0 := by
  obtain ⟨-, hmul, hadd, -, hzero, hle, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD
  refine ⟨fun x y => by rw [map_mul, hmul], fun x y => by rw [map_add]; exact hadd _ _, fun x => hle _,
    (hzero _).2 (by rw [map_zero]; exact Ideal.zero_mem _), by rw [map_one]; exact hunit _ isUnit_one,
    fun x hx => (hzero _).2 hx⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K' kb Kb' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] [CommRing kb] [Field Kb'] [Algebra kb Kb']
  [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.maxUntiltNorm_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K' kb Kb')
    (σ : χ.S ≃+* D.S) (hFF : σ (χ.C.equation p) = D.C.equation p)
    (φ : χ.S ⧸ Ideal.span {χ.C.equation p} →+* D.S ⧸ Ideal.span {D.C.equation p})
    (hφ : ∀ s, φ (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (σ s)) [IsNoetherianRing χ.S]
    (K : V.IdealSheafData) (e : ℕ) (T : Finset K') (tf : T → D.R) (htf : ∀ f, ((tf f : D.R) : K') = f)
    (hspan : Ideal.span (Set.range fun f => D.ι (tf f)) =
      Ideal.map φ (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c)) ^ e))
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp Λ K') (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf Vp P j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ (j.comp σ.toRingHom) K ^ e := by
  classical
  have hP' := hP
  obtain ⟨-, -, -, hDist, -, -⟩ := hP'
  set ξ := j (D.C.equation p) with hξ
  set jσ : χ.S →+* WittVector p O := j.comp σ.toRingHom with hjσ
  set μ : χ.S → ℝ≥0 := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (jσ s) with hμ
  obtain ⟨hmul, hadd, hle, h0, h1, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.untiltNorm_isMultiplicativeNonarchimedean Vp hDist jσ
  have hjFF : jσ (χ.C.equation p) = ξ := by
    show j (σ (χ.C.equation p)) = _
    rw [hFF]
  set mk := Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) with hmk
  set 𝔞 : Ideal χ.S := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (K.comap χ.c)).comap mk with h𝔞
  have hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ jσ K = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ 𝔞 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm
    rw [hjFF]
    congr 1
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, by rw [h𝔞, SetLike.mem_coe, Ideal.mem_comap, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff]; exact hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff]; exact hs, rfl⟩
  have hbij := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.quotientMap_bijective_of_equiv σ _ _ hFF φ hφ
  have hex : ∀ f : T, ∃ s : χ.S, φ (mk s) = D.ι (tf f) := fun f => by
    obtain ⟨x, hx⟩ := hbij.2 (D.ι (tf f))
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨s, hx⟩
  choose s hs using hex
  have hv : ∀ f : T, P.seminorm (f : K') = (μ (s f) : ℝ) := by
    intro f
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift Vp D P j hP (tf f) (σ (s f)) (by rw [← hφ, hs f])
    rw [htf] at this
    exact this
  set G : Finset χ.S := T.attach.image s with hG
  have hmax : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T = ((G.sup μ : ℝ≥0) : ℝ) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr T _ (fun f => (((if hf : f ∈ T then μ (s ⟨f, hf⟩) else 0 : ℝ≥0)) : ℝ))
      (fun f hf => by rw [dif_pos hf]; exact hv ⟨f, hf⟩), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.iSup_mem_eq_finsetSup]
    congr 1
    rw [hG, Finset.sup_image, ← Finset.sup_attach T]
    congr 1
    funext x
    obtain ⟨f, hf⟩ := x
    simp [hf]
  have hmapG : Ideal.map mk (Ideal.span (G : Set χ.S)) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (K.comap χ.c)) ^ e := by
    rw [← Ideal.comap_map_of_bijective φ hbij (I := Ideal.map mk (Ideal.span (G : Set χ.S))),
      ← Ideal.comap_map_of_bijective φ hbij (I := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (K.comap χ.c)) ^ e)]
    congr 1
    have h2 : Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (K.comap χ.c) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq, Ideal.span_eq]
    rw [← h2, ← hspan, Ideal.map_span, Ideal.map_span, ← Set.image_comp]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hG, Finset.coe_image] at hx
      obtain ⟨f, -, rfl⟩ := hx
      exact ⟨f, (hs f).symm⟩
    · rintro ⟨f, rfl⟩
      exact ⟨s f, by rw [hG, Finset.coe_image]; exact ⟨f, Finset.mem_coe.2 (Finset.mem_attach _ _), rfl⟩, hs f⟩
  have hker : Ideal.comap mk ⊥ = Ideal.span {χ.C.equation p} := by
    rw [← RingHom.ker_eq_comap_bot, hmk, Ideal.mk_ker]
  have hcomap : Ideal.span (G : Set χ.S) ⊔ Ideal.span {χ.C.equation p} = 𝔞 ^ e ⊔ Ideal.span {χ.C.equation p} := by
    have e1 := Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective (Ideal.span (G : Set χ.S))
    have e2 := Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective (𝔞 ^ e)
    have e3 : Ideal.map mk (𝔞 ^ e) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (K.comap χ.c)) ^ e := by
      rw [Ideal.map_pow, h𝔞, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [hker] at e1 e2
    rw [← e1, ← e2, hmapG, e3]
  have hFG : ∀ I : Ideal χ.S, I.FG := fun I => IsNoetherian.noetherian I
  have hμFF : μ (χ.C.equation p) = 0 := hz _ (by rw [hjFF]; exact Ideal.mem_span_singleton_self _)
  rw [hmax, hJ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_pow μ hmul hadd hle h0 (hFG 𝔞) e h1,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_sup_span_of_zero μ hmul hadd hle h0 (hFG _) _ hμFF, ← hcomap,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_sup_span_of_zero μ hmul hadd hle h0 (hFG _) _ hμFF, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K' kb Kb' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] [CommRing kb] [Field Kb'] [Algebra kb Kb']
  [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.maxTiltNorm_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K' kb Kb')
    (σ : χ.S ≃+* D.S)
    (φb : χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)} →+* D.S ⧸ Ideal.span {((p : ℕ) : D.S)})
    (hφb : ∀ s, φb (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (σ s)) [IsNoetherianRing χ.S]
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Kb : tb.Vb.X.IdealSheafData) (e : ℕ) (T : Finset Kb') (tbf : T → D.Rb)
    (htbf : ∀ f, ((tbf f : D.Rb) : Kb') = f)
    (hspan : Ideal.span (Set.range fun f => D.ιb (tbf f)) =
      Ideal.map φb (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv)) ^ e))
    (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp kb Kb') (τ : D.S →+* O) (hτ : D.IsChartTiltOf Vp τP τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP T = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP (τ.comp σ.toRingHom))) Kb ^ e := by
  classical
  set B := χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)} with hB
  set mk := Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) with hmk
  set τb : B →+* O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP (τ.comp σ.toRingHom) with hτb
  set μ : B → ℝ≥0 := fun x => Vp.v (τb x) with hμ
  have hmul : ∀ x y, μ (x * y) = μ x * μ y := fun x y => by simp only [hμ, map_mul]
  have hadd : ∀ x y, μ (x + y) ≤ max (μ x) (μ y) := fun x y => by
    simp only [hμ, map_add]; exact Vp.v.map_add _ _
  have hle : ∀ x, μ x ≤ 1 := fun x => Vp.le_one _
  have h0 : μ 0 = 0 := by simp only [hμ, map_zero]
  have h1 : μ 1 = 1 := by simp only [hμ, map_one]
  haveI : IsNoetherianRing B := Ideal.Quotient.isNoetherianRing _
  have hFG : ∀ I : Ideal B, I.FG := fun I => IsNoetherian.noetherian I
  set Ib : Ideal B := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (Kb.comap tb.e.inv) with hIb
  obtain ⟨Gb, hGb⟩ := hFG Ib
  have hbN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point τb) Kb = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ Ib := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.idealNormAt_tilt_eq_sup tb Kb Ib (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.eq_specIdealSheaf_globalIdeal _) Gb hGb Vp τb, ← hGb,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0]
  have hbij := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.quotientMap_bijective_of_equiv σ ((p : ℕ) : χ.S) ((p : ℕ) : D.S) (map_natCast σ p) φb hφb
  have hex : ∀ f : T, ∃ s : χ.S, φb (mk s) = D.ιb (tbf f) := fun f => by
    obtain ⟨x, hx⟩ := hbij.2 (D.ιb (tbf f))
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨s, hx⟩
  choose s hs using hex
  have hv : ∀ f : T, τP.seminorm (f : Kb') = (μ (mk (s f)) : ℝ) := by
    intro f
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf Vp D τP τ hτ (tbf f) (σ (s f)) (by rw [← hφb, hs f])
    rw [htbf] at this
    exact this
  set G : Finset B := T.attach.image (fun f => mk (s f)) with hG
  have hmax : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP T = ((G.sup μ : ℝ≥0) : ℝ) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr T _ (fun f => (((if hf : f ∈ T then μ (mk (s ⟨f, hf⟩)) else 0 : ℝ≥0)) : ℝ))
      (fun f hf => by rw [dif_pos hf]; exact hv ⟨f, hf⟩), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.iSup_mem_eq_finsetSup]
    congr 1
    rw [hG, Finset.sup_image, ← Finset.sup_attach T]
    congr 1
    funext x
    obtain ⟨f, hf⟩ := x
    simp [hf]
  have hspanG : Ideal.span (G : Set B) = Ib ^ e := by
    rw [← Ideal.comap_map_of_bijective φb hbij (I := Ideal.span (G : Set B)),
      ← Ideal.comap_map_of_bijective φb hbij (I := Ib ^ e)]
    congr 1
    have h2 : Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv)) = Ib := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq, Ideal.span_eq]
    rw [← h2, ← hspan, Ideal.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hG, Finset.coe_image] at hx
      obtain ⟨f, -, rfl⟩ := hx
      exact ⟨f, (hs f).symm⟩
    · rintro ⟨f, rfl⟩
      exact ⟨mk (s f), by rw [hG, Finset.coe_image]; exact ⟨f, Finset.mem_coe.2 (Finset.mem_attach _ _), rfl⟩, hs f⟩
  rw [hmax, hbN, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_pow μ hmul hadd hle h0 (hFG Ib) e h1, ← hspanG, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.MaximalNorms
