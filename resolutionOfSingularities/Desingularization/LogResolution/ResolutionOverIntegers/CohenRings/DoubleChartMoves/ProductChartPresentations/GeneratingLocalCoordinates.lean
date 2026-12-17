import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.EtaleQuotients.FractionsWithUnitDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ChartPackageData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartLocalCoordinates
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem localCoordinatesGenerateAt (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV)
    (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (KY : Type u) [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ)
    (β : Fin N1 → KY) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) : LocalCoordinatesGenerateAt L ib β G := by
  intro H A hRb πA s _ _ hdet hA hπA hs f
  classical
  let I : Ideal A := Ideal.span {πA}
  let T : Subalgebra kb (A ⧸ I) := Algebra.adjoin kb (Set.range s ∪
    {y | ∃ b, ∃ x : A, (x : KY) = L.productCoord ib β G b ∧ y = Ideal.Quotient.mk _ x})
  let fRb : L.doubleChart.D.Rb →ₐ[kb] A := (ib.comp L.doubleChart.D.Rb.val).codRestrict A hRb
  have hle : Ideal.span {L.doubleChart.D.πRb} ≤ I.comap fRb := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show fRb L.doubleChart.D.πRb ∈ I
    have : fRb L.doubleChart.D.πRb = πA := Subtype.ext hπA.symm
    rw [this]; exact Ideal.mem_span_singleton_self _
  let ψ := Ideal.quotientMapₐ I fRb hle
  have hψ : ∀ x : L.doubleChart.D.Rb, ψ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk I ⟨ib (x : TD.Kb), hRb x⟩ :=
    fun x => rfl
  have hsub : Algebra.adjoin kb (Set.range L.doubleChart.q ∪ Set.range (fun k => Ideal.Quotient.mk
      (Ideal.span {L.doubleChart.D.πRb}) (L.doubleChart.xbD (L.doubleChart.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k))))))) ≤ T.comap ψ := by
    refine Algebra.adjoin_le ?_
    rintro y (⟨e, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (L.doubleChart.q e)
      show ψ (L.doubleChart.q e) ∈ T
      rw [← hx, hψ, ← hs e x hx]
      exact Algebra.subset_adjoin (Or.inl ⟨e, rfl⟩)
    · show ψ _ ∈ T
      rw [hψ]
      exact Algebra.subset_adjoin (Or.inr ⟨Fin.castAdd N1 k, _, by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.productCoord, Fin.append_left]; rfl, rfl⟩)
  let Fr := Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients.UnitDenominatorFractions.fractionsWithUnitDenominator T
  have hRbFr : ∀ x : L.doubleChart.D.Rb, Ideal.Quotient.mk I ⟨ib (x : TD.Kb), hRb x⟩ ∈ Fr := by
    intro x
    obtain ⟨u, w, hwu, hxw, hu, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.tiltChartLocalCoordinates Vp Λ kb red t FV TD ek L.doubleChart x
    refine ⟨ψ (Ideal.Quotient.mk _ u), ψ (Ideal.Quotient.mk _ w), hwu.map ψ, ?_, hsub hu, hsub hw⟩
    rw [← hψ x, ← map_mul, ← map_mul, hxw]
  let F2 : Subalgebra kb KY := (Fr.comap (Ideal.Quotient.mkₐ kb I)).map A.val
  have toK : ∀ a : A, Ideal.Quotient.mk I a ∈ Fr → (a : KY) ∈ F2 := fun a ha => Subalgebra.mem_map.2 ⟨a, ha, rfl⟩
  have ofK : ∀ a : A, (a : KY) ∈ F2 → Ideal.Quotient.mk I a ∈ Fr := by
    intro a ha
    obtain ⟨a', ha', he⟩ := Subalgebra.mem_map.1 ha
    have : a' = a := Subtype.ext he
    subst this; exact ha'
  have hib : ∀ x : L.doubleChart.D.Rb, ib (x : TD.Kb) ∈ F2 := fun x => toK _ (hRbFr x)
  have hβA : ∀ b, β b ∈ A := fun b => by
    rw [hA]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))
  have hωA : ∀ b, L.productCoord ib β G (Fin.natAdd L.doubleChart.P.e b) ∈ A := fun b => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.productCoord, Fin.append_right]
    exact Subalgebra.sum_mem _ fun b' _ => Subalgebra.mul_mem _ (hRb _) (hβA b')
  have hω : ∀ b, L.productCoord ib β G (Fin.natAdd L.doubleChart.P.e b) ∈ F2 := fun b =>
    toK ⟨_, hωA b⟩ (Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients.UnitDenominatorFractions.mem_fractionsWithUnitDenominator_of_mem (Algebra.subset_adjoin (Or.inr ⟨_, ⟨_, hωA b⟩, rfl, rfl⟩)))
  let φ : L.doubleChart.D.Rb →+* KY := ib.toRingHom.comp L.doubleChart.D.Rb.val.toRingHom
  have hβexp : ∀ b, β b = ∑ b', φ (G⁻¹ b b') * L.productCoord ib β G (Fin.natAdd L.doubleChart.P.e b') := by
    intro b
    have hGG := Matrix.nonsing_inv_mul G hdet
    have hcol : ∀ b'', ∑ b', φ (G⁻¹ b b') * φ (G b' b'') = φ ((1 : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) b b'') := by
      intro b''
      rw [← hGG, Matrix.mul_apply, map_sum]
      simp only [map_mul]
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.productCoord, Fin.append_right, Finset.mul_sum]
    have e1 : ∀ b' b'', φ (G⁻¹ b b') * (ib ((G b' b'' : L.doubleChart.D.Rb) : TD.Kb) * β b'') =
        φ (G⁻¹ b b') * φ (G b' b'') * β b'' := fun _ _ => by rw [mul_assoc]; rfl
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, Matrix.one_apply]
    rw [Finset.sum_eq_single b (fun x _ hx => by rw [if_neg (Ne.symm hx), map_zero, zero_mul]) (by simp),
      if_pos rfl, map_one, one_mul]
  have hβ : ∀ b, β b ∈ F2 := fun b => by
    rw [hβexp b]
    exact F2.sum_mem fun b' _ => F2.mul_mem (show φ (G⁻¹ b b') ∈ F2 from hib (G⁻¹ b b')) (hω b')
  have hpoly : ∀ P : MvPolynomial (Fin N1) L.doubleChart.D.Rb, L.evalAt ib β P ∈ F2 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.evalAt] using hib a
    | add p q hp hq => simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.evalAt] using F2.add_mem hp hq
    | mul_X p n hp => simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.evalAt] using F2.mul_mem hp (hβ n)
  have hinvA : (L.evalAt ib β H)⁻¹ ∈ A := by
    rw [hA]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hinv : (L.evalAt ib β H)⁻¹ ∈ F2 := by
    by_cases h0 : L.evalAt ib β H = 0
    · rw [h0, inv_zero]; exact F2.zero_mem
    obtain ⟨a, ha, he⟩ := Subalgebra.mem_map.1 (hpoly H)
    have hone : (⟨_, hinvA⟩ : A) * a = 1 := Subtype.ext (by
      show (L.evalAt ib β H)⁻¹ * (a : KY) = 1
      rw [show (a : KY) = L.evalAt ib β H from he, inv_mul_cancel₀ h0])
    refine toK ⟨_, hinvA⟩ (Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients.UnitDenominatorFractions.mem_fractionsWithUnitDenominator_of_mul_eq_one (f := Ideal.Quotient.mk I a) ha ?_)
    rw [← map_mul, hone, map_one]
  have hAle : A ≤ F2 := hA.le.trans (Algebra.adjoin_le (by
    rintro y ((⟨x, hx, rfl⟩ | ⟨b, rfl⟩) | rfl)
    · exact hib ⟨x, hx⟩
    · exact hβ b
    · exact hinv))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective f
  exact ofK a (hAle a.2)

theorem localCoordinatesGenerate (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : LocalCoordinatesGenerate Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L KY _ _ ib N1 β G
  exact localCoordinatesGenerateAt Vp Λ kb red t FV TD ek F₀ N X' V L KY ib N1 β G

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
