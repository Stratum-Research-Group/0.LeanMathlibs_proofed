import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousOfWeight
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ChartPackageData
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace GeneratorEvaluation

section
variable {kb Kb KY : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY] {N1 : ℕ}
  (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) {Rb : Subalgebra kb Kb}

theorem evalGenerators_C (x : Rb) : evalPoly ib β (MvPolynomial.C x : MvPolynomial (Fin N1) Rb) = ib (x : Kb) := by
  simp [evalPoly]

theorem evalGenerators_mul (P Q : MvPolynomial (Fin N1) Rb) : evalPoly ib β (P * Q) = evalPoly ib β P * evalPoly ib β Q := by
  simp [evalPoly]

theorem evalGenerators_pow (P : MvPolynomial (Fin N1) Rb) (n : ℕ) : evalPoly ib β (P ^ n) = evalPoly ib β P ^ n := by
  simp [evalPoly]

theorem evalGenerators_linear (g : Fin N1 → Rb) :
    evalPoly ib β (∑ b', MvPolynomial.C (g b') * MvPolynomial.X b' : MvPolynomial (Fin N1) Rb) =
      ∑ b', ib (g b' : Kb) * β b' := by
  simp [evalPoly]

theorem map_mem_productChart (h : KY) (x : Rb) : ib (x : Kb) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, x.2, rfl⟩))
end

theorem isWeighted_X {Rb : Type u} [CommRing Rb] {W : Type} [AddCommGroup W] {N1 : ℕ} {pc : W → Set Rb} {wβ : Fin N1 → W}
    (hpc : IsGradingBySubsets pc) (b : Fin N1) : IsHomogeneousOfWeight pc wβ (wβ b) (MvPolynomial.X b : MvPolynomial (Fin N1) Rb) := by
  classical
  refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_iff_coeff_mem hpc).2 fun d => ?_
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    simpa [Finsupp.single_apply] using hpc.1
  · exact hpc.2.1 _

end GeneratorEvaluation

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem existsChartPackageData_of_existsGradingOfChartAlgebra (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hGr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.ExistsGradingOfChartAlgebra Vp Λ kb) (h1 : ExistsGradedSectionOnAway.{u}) (h2 : ExistsGradedSectionOnAwayMul.{u}) (hTr : AwayEquivProductChart.{u}) (hFormallyUnramifiedOfAwayProductChart : FormallyUnramifiedOfAwayProductChart.{u})
    (hCF : ProductChartIsFGWithFractionField.{u}) (hFL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartIsFGWithFractionField Vp Λ kb) (hInv : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.ExistsWeightZeroUnramifiedLocalization Vp Λ kb) (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinatesMemProductChart Vp Λ kb)
    (hLC : LocalCoordinatesGenerate Vp Λ kb) (hSA : ChartCoordsArePBasis Vp Λ kb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.ExistsChartPackageData Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L KY _ _ ib N1 β wβ G bx τ hN hek hp hG hΛ hind htop hH0 hgh hτ hT0
    hADD hX hk hdet hrow hbx
  obtain ⟨pcE, h', hpc, hpcE, hq, hh, htau, h'cc, h'w, hinv, hθ⟩ :=
    hGr red t FV TD ek F₀ N X' V L τ hN hek hp hG hΛ hH0 hgh hτ hT0 hADD
  let bP : Fin L.tauData.cB.n → MvPolynomial (Fin N1) L.doubleChart.D.Rb :=
    fun c => ∑ b', MvPolynomial.C (G (bx c) b') * MvPolynomial.X b'
  have hbP : ∀ c, (bP c).IsHomogeneous 1 ∧ IsHomogeneousOfWeight (tiltChartPiece L) wβ 0 (bP c) := fun c => by
    refine ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun b' _ => MvPolynomial.isHomogeneous_C_mul_X _ _, ?_⟩
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_sum hpc _ _ fun b' _ => ?_
    have hw := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_mul (wβ := wβ) hpc
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_C (wβ := wβ) hpc (show G (bx c) b' ∈ tiltChartPiece L (-wβ b') from hbx c b')) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.isWeighted_X hpc b')
    rwa [neg_add_cancel] at hw
  have RH : GradedSectionHypotheses L.doubleChart.D.πRb (tiltChartPiece L) pcE wβ L.doubleChart.q bP τ h' := ⟨hpc, hpcE, hq, hbP, hh, htau, h'cc, h'w, hinv⟩
  choose wθ hwθ using hθ
  obtain ⟨ε, H₁, s₁, sb₁, sb₁', θB₁, hε, hH₁, hH₁cc, hH₁w, hs₁, hsb₁, hθB₁⟩ :=
    h1 L.doubleChart.D.Rb L.doubleChart.D.πRb L.CoordAlgebra N1 L.tauData.cB.n L.doubleChart.zc.n _ (tiltChartPiece L) pcE wβ L.doubleChart.q bP τ h' wθ
      (fun i => torsorRadiusCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched i) RH hwθ
  have H₁ne : H₁ ≠ 0 := fun h0 => by simp [h0] at hH₁cc
  obtain ⟨πA₁, Ψ₁, Φ₁, hπA₁, hΨ₁bij, hΨ₁, hΦ₁⟩ := hTr kb TD.Kb KY N1 ib β L.doubleChart.D.Rb H₁ L.doubleChart.D.πRb hind H₁ne
  obtain ⟨hsbs, hsbb, hsbε, hsb't, hsb'b, hsb'τ⟩ := hsb₁
  have hmem₁ := hCM red t FV TD ek F₀ N X' V L KY ib N1 β G H₁ (fun i => Ψ₁ (θB₁ i)) hΛ
  obtain ⟨F, k, f, hF0, hFw, hfF, hf1, hfunr⟩ := hInv red t FV TD ek F₀ N X' V L KY ib N1 β wβ G bx τ H₁ πA₁ (Φ₁.comp s₁)
    (Φ₁.comp sb₁) (Φ₁.comp sb₁') (fun i => Ψ₁ (θB₁ i)) (fun a => ⟨_, hmem₁ a⟩) hCF hFL hLC hSA hN hek hp hG hΛ hind htop hτ hX hk
    hdet hrow hbx hH₁cc hH₁w hπA₁
    (fun e x y hy hx => by
      show Φ₁ (s₁ e) = _
      rw [hs₁ e x hx.symm, hΦ₁]
      congr 1
      exact Subtype.ext (by rw [hΨ₁, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_C, hy]))
    (RingHom.ext fun x => congrArg Φ₁ (RingHom.congr_fun hsbs x))
    (fun c y hy => by
      show Φ₁ (sb₁ _) = _
      rw [hsbb c, hΦ₁]
      congr 1
      exact Subtype.ext (by rw [hΨ₁, hy]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_linear ib β _))
    (RingHom.ext fun x => congrArg Φ₁ (RingHom.congr_fun hsb't x))
    (fun c => by show Φ₁ (sb₁' _) = -Φ₁ (sb₁ _); rw [hsb'b c, Φ₁.map_neg])
    (RingHom.ext fun x => congrArg Φ₁ (RingHom.congr_fun hsb'τ x))
    (fun i => by show _ = Φ₁ (sb₁ _); rw [← (hθB₁ i).1]; exact (hΦ₁ _).symm)
    (fun i => by
      obtain ⟨k, P, hP, hk⟩ := (hθB₁ i).2
      refine ⟨wθ i, k, P, hP, ?_⟩
      have := congrArg (fun z => (Ψ₁ z : KY)) hk
      simp only [map_mul, map_pow, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hΨ₁] at this
      exact this)
    (fun a => rfl)
  let e₁ := RingEquiv.ofBijective Ψ₁ hΨ₁bij
  have hinj : Function.Injective (fun z => (Ψ₁ z : KY)) := Subtype.val_injective.comp hΨ₁bij.1
  have hg : (Ψ₁ (e₁.symm f) : KY) = (f : KY) := congrArg Subtype.val (e₁.apply_symm_apply f)
  obtain ⟨hHw, hHcc, s, sb, sb', θB, hs, hsb, hθB⟩ := h2 L.doubleChart.D.Rb L.doubleChart.D.πRb L.CoordAlgebra N1 L.tauData.cB.n L.doubleChart.zc.n _ (tiltChartPiece L) pcE wβ
    L.doubleChart.q bP τ h' (fun i => torsorRadiusCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched i) ε H₁ F k (e₁.symm f) s₁ sb₁ sb₁' θB₁ RH hε hH₁ hH₁cc
    hH₁w hs₁ ⟨hsbs, hsbb, hsbε, hsb't, hsb'b, hsb'τ⟩ (fun m => (hθB₁ m).1) hFw
    (by
      apply hinj
      simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, hΨ₁, hg]
      exact hfF)
    (by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hf1
      have ht' := congrArg Subtype.val ht
      have hgt : (Ψ₁ (e₁.symm t) : KY) = (t : KY) := congrArg Subtype.val (e₁.apply_symm_apply t)
      refine Ideal.mem_span_singleton'.2 ⟨e₁.symm t, hinj ?_⟩
      simp only [map_mul, map_sub, map_one, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one, hΨ₁, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_C,
        hg, hgt]
      have ht'' : (t : KY) * ib (L.doubleChart.D.πRb : TD.Kb) = (f : KY) - 1 := by rw [← hπA₁]; exact ht'
      exact ht'')
  have Hne : H₁ * F ≠ 0 := mul_ne_zero H₁ne hF0
  obtain ⟨πA, Ψ, Φ, hπA, hΨbij, hΨ, hΦ⟩ := hTr kb TD.Kb KY N1 ib β L.doubleChart.D.Rb (H₁ * F) L.doubleChart.D.πRb hind Hne
  have hmem := hCM red t FV TD ek F₀ N X' V L KY ib N1 β G (H₁ * F) (fun i => Ψ (θB i)) hΛ
  have hRbFG := hFL red t FV TD ek L.doubleChart hΛ hek
  have hfin := hCF kb TD.Kb KY N1 ib β L.doubleChart.D.Rb (L.evalAt ib β (H₁ * F)) hRbFG.1 hRbFG.2 htop
  have hne : evalPoly ib β (H₁ * F) ≠ 0 := by
    have hu : IsUnit (Ψ (algebraMap _ (Localization.Away (H₁ * F)) (H₁ * F))) :=
      (IsLocalization.Away.algebraMap_isUnit (H₁ * F)).map Ψ
    have hu' := (hu.map (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (evalPoly ib β (H₁ * F))).val).ne_zero
    rwa [Subalgebra.coe_val, hΨ] at hu'
  have hθeq : (fun i => (Ψ₁ (θB₁ i) : KY)) = fun i => (Ψ (θB i) : KY) := by
    funext i
    obtain ⟨k, P, -, hk⟩ := (hθB₁ i).2
    have e1 := congrArg (fun z => (Ψ₁ z : KY)) hk
    have e2 := congrArg (fun z => (Ψ z : KY)) ((hθB i).2 k P hk)
    simp only [map_mul, map_pow, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hΨ₁, hΨ] at e1 e2
    obtain ⟨y, hy⟩ : ∃ y, (Ψ (θB i) : KY) = y := ⟨_, rfl⟩
    rw [hy] at e2 ⊢
    have hab : evalPoly ib β H₁ * evalPoly ib β F ≠ 0 := by rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_mul]; exact hne
    refine mul_right_cancel₀ (pow_ne_zero k hab) ?_
    linear_combination evalPoly ib β F ^ k * e1 - e2
  have hunr := hFormallyUnramifiedOfAwayProductChart kb TD.Kb KY N1 ib β L.doubleChart.D.Rb H₁ F k f (fun a => ⟨_, hmem₁ a⟩) (fun a => ⟨_, hmem a⟩) hind Hne hfF
    (fun a => congrArg (fun t => (mixedCoordinates L ib β G t).allCoords a) hθeq) hfunr
  exact ⟨{
    H := H₁ * F
    Hne := Hne
    H0 := hHcc
    Hwt := hHw
    A := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β (H₁ * F))
    A_eq := rfl
    hRb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.map_mem_productChart ib β _
    πA := πA
    hπA := hπA
    bY := fun c => Ψ (algebraMap _ _ (bP c))
    hbY := fun c => by rw [hΨ]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_linear ib β _
    s := Φ.comp s
    hs := fun e x hx => by
      show Φ (s e) = _
      rw [hs e x hx.symm, hΦ]
      congr 1
      exact Subtype.ext (by rw [hΨ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_C])
    sb := Φ.comp sb
    sb' := Φ.comp sb'
    sb_s := RingHom.ext fun x => congrArg Φ (RingHom.congr_fun hsb.1 x)
    sb_b := fun c => by show Φ (sb _) = _; rw [hsb.2.1 c]; exact hΦ _
    sb'_t := RingHom.ext fun x => congrArg Φ (RingHom.congr_fun hsb.2.2.2.1 x)
    sb'_b := fun c => by show Φ (sb' _) = _; rw [hsb.2.2.2.2.1 c, Φ.map_neg, hsb.2.1 c]; exact congrArg Neg.neg (hΦ _)
    θB := fun i => Ψ (θB i)
    hθB := fun i => by show _ = Φ (sb _); rw [← (hθB i).1]; exact (hΦ _).symm
    θBwt := fun i => by
      obtain ⟨k, P, hP, hk⟩ := (hθB₁ i).2
      refine ⟨wθ i, k, P * F ^ k, ?_, ?_⟩
      · have hw := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_mul hpc hP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_zero_weight_pow (pc := tiltChartPiece L) hpc hFw k)
        rw [add_zero] at hw
        exact hw
      · have e2 := congrArg (fun z => (Ψ z : KY)) ((hθB i).2 k P hk)
        simp only [map_mul, map_pow, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hΨ] at e2
        have hHF : L.evalAt ib β (H₁ * F) = evalPoly ib β H₁ * evalPoly ib β F := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_mul ib β H₁ F
        have hPF : L.evalAt ib β (P * F ^ k) = evalPoly ib β P * evalPoly ib β F ^ k := by
          show evalPoly ib β (P * F ^ k) = _
          rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.GeneratorEvaluation.evalGenerators_pow]
        obtain ⟨y, hy⟩ : ∃ y, (Ψ (θB i) : KY) = y := ⟨_, rfl⟩
        rw [hy] at e2 ⊢
        rw [hHF, hPF]
        exact e2
    zB := fun a => ⟨_, hmem a⟩
    hzB := fun a => rfl
    unr := hunr
    fg := hfin.1
    frac := hfin.2 }⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
