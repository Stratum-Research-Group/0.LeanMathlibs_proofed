import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetMembership
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.TorusCoordinatesInCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.PolynomialityOfCharts
universe u

section

def _root_.Desingularization.FunctorialResolution.LaurentCharts.LaurentChartImageEqChartPart : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)),
    Submodule.span A (Set.range C.chartGenerator) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) →
    ∀ (i : Fin C.chartCount) (h c s α : A) (δ : Fin r → A), h ≠ 0 → c ≠ 0 → s ≠ 0 → α ≠ 0 → (∀ D, δ D ≠ 0) →
      c ∈ 𝔠 → s ∈ IS → α ∈ 𝔞 ^ d →
      C.chartGenerator i = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) *
        ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)) →
    ∀ O : Subalgebra k (FractionRing A), _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ ⊆ O →
      (∀ x ∈ O, IsIntegral (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ)) x) →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α) :
          Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (C.chartAlgebra i) (fun D => (algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedLaurentChart_eq_chartPart : _root_.Desingularization.FunctorialResolution.LaurentCharts.LaurentChartImageEqChartPart.{u} := by
  intro k A _ _ _ _ r 𝔠 𝔞 IS 𝔡 d C hspan i h c s α δ hh hc hs hα hδ hcm hsm hαm hcc O hup hlow
  have e1 : (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α) :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)) ∅ 1 0 := by
    ext x
    simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart, _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup, SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    constructor
    · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall _ _ fun z hz => ?_
      have hz' : z ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) /
          algebraMap A (FractionRing A) α) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse 1 0) '' ∅) :=
        Algebra.subset_adjoin (Set.mem_union_left _ hz)
      exact isIntegral_algebraMap (x := (⟨z, hz'⟩ : Algebra.adjoin k _))
    · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall _ _ fun z hz => ?_
      have hz' := Algebra.adjoin_le (Set.union_subset (le_refl _) (by rw [Set.image_empty]; exact Set.empty_subset _)) hz
      exact isIntegral_algebraMap (x := (⟨z, hz'⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O _))
  rw [e1, _root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedGradedBlowup_eq k A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul _ _ _ _ one_ne_zero]
  have hAO : ∀ a : A, algebraMap A (FractionRing A) a ∈ O := fun a => by
    have := hup (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_multiplier (Ideal.mul_mem_left _ a hcm))
    rwa [map_mul, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hc)]
      at this
  set S1 := Algebra.adjoin ℤ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) /
    algebraMap A (FractionRing A) α) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse 1 0) '' ∅)) with hS1
  set S2 := Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
    Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D ((algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹))) ∪
    Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1))
      ((algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹)⁻¹))) with hS2
  have gen1 : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z ∈ S1 := fun z hz => Algebra.subset_adjoin ⟨z, Or.inl hz, rfl⟩
  have int1 : ∀ x ∈ S1, IsIntegral S1 x := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : S1))
  have int2 : ∀ x ∈ S2, IsIntegral S2 x := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : S2))
  have hτinv : ∀ D, AddMonoidAlgebra.single (-(2 • Pi.single D 1))
      ((algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹)⁻¹ =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α) := fun D => by
    rw [inv_inv]; rfl
  ext y
  show IsIntegral S1 y ↔ IsIntegral S2 y
  constructor
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall _ _ fun x hx => ?_
    let U := (integralClosure S2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).toSubring
    have hXU : ∀ e ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS), e * (C.chartGenerator i)⁻¹ ∈ U := fun e he =>
      int2 _ (Algebra.subset_adjoin (Or.inl (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.mul_inv_firstGenerator_mem_firstChart C i (hspan ▸ he)))))
    have hAU : ∀ a : A, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ U := fun a =>
      int2 _ (Algebra.subset_adjoin (Or.inl (Or.inl ((C.chartAlgebra i).algebraMap_mem a))))
    have htU : ∀ D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D))⁻¹ * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ^ 2 ∈ U := fun D => by
      have := int2 _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))
      dsimp only at this
      rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_weightTwoMonomial, map_inv₀, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div, mul_inv, inv_inv, mul_comm (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D))⁻¹] at this
    have L := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratios_mem_of_firstGenerator_div_mem U 𝔠 𝔞 IS 𝔡 d C i h c s α δ hh hc hs hα hδ hcm hsm hαm hcc hXU hAU htU
    have hB : ∀ b ∈ Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r b ∈ U := fun b hb => by
      induction hb using Algebra.adjoin_induction with
      | mem z hz => exact L.1 z hz
      | algebraMap a => rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap]; exact hAU a
      | add a b _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact U.mul_mem ha hb
    have lowO : ∀ o ∈ O, IsIntegral S2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r o) := fun o ho => by
      let φ : Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ) →+* integralClosure S2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
        ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r).comp (algebraMap _ (FractionRing A))).codRestrict (integralClosure S2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
          fun b => hB b b.2
      have h1 : IsIntegral (integralClosure S2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r o) :=
        IsIntegral.map_of_comp_eq φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r) (RingHom.ext fun _ => rfl) (hlow o ho)
      let L := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r
      let T : Subalgebra S2 L := integralClosure S2 L
      letI aRT : Algebra S2 T := T.algebra
      letI aTL : Algebra T (L) := T.toAlgebra
      let aRL : Algebra S2 (L) := inferInstance
      letI : @IsScalarTower S2 T (L) aRT.toSMul aTL.toSMul aRL.toSMul :=
        @IsScalarTower.of_algebraMap_eq S2 T (L) inferInstance T.toCommSemiring inferInstance
          aRT aTL aRL (fun _ => rfl)
      letI : Algebra.IsIntegral S2 T := integralClosure.algebraIsIntegral
      exact isIntegral_trans (R := S2) (A := T) _ h1
    have gen : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α),
        IsIntegral S2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z) := fun z hz => by
      unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart at hz
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with ((⟨o, ho, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩
        · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_single_zero]; exact lowO o ho
        · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_coordinate]; exact L.2 D
        · exact int2 _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))
        · dsimp only; rw [← hτinv D]; exact int2 _ (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))
      | algebraMap c =>
        change IsIntegral S2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single 0 (algebraMap k (FractionRing A) c)))
        rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_single_zero]; exact lowO _ (O.algebraMap_mem c)
      | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
      | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul hb
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      rcases hz with hz | ⟨_, hne, _⟩
      · exact gen z hz
      · exact absurd hne (Set.notMem_empty _)
    | algebraMap n =>
      rw [eq_intCast, ← map_intCast (algebraMap S2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))]; exact isIntegral_algebraMap
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall _ _ fun x hx => ?_
    let T := (integralClosure S1 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).toSubring
    have hO1 : ∀ o ∈ O, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r o ∈ T := fun o ho => by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_single_zero]
      exact int1 _ (gen1 _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨o, ho, rfl⟩)))))
    have hA1 : ∀ a : A, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ T := fun a => by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap]; exact hO1 _ (hAO a)
    have hu1 : ∀ D, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ∈ T := fun D => by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_coordinate]; exact int1 _ (gen1 _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩)))))
    have ht1 : ∀ D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α)⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 2 ∈ T := fun D => by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_inverseSquareMonomial]; exact int1 _ (gen1 _ (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩)))
    have hcc1 : ∀ j, C.chartGenerator j * (C.chartGenerator i)⁻¹ ∈ T := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.firstGenerator_div_mem_of_ratios T 𝔠 𝔞 IS 𝔡 d C hspan i h c s α δ hc hs hα hδ hcm hcc
      (fun z hz => hO1 z (hup hz)) hu1 ht1
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (hx | ⟨D, rfl⟩) | ⟨D, rfl⟩
      · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall _ _ (fun z hz => ?_) hx
        induction hz using Algebra.adjoin_induction with
        | mem z hz =>
          rcases hz with ⟨a, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩
          · exact hA1 a
          · show C.chartGenerator j * Ring.inverse (C.chartGenerator i) ∈ T
            rw [Ring.inverse_eq_inv]; exact hcc1 j
        | algebraMap a => exact hA1 a
        | add a b _ _ ha hb => exact ha.add hb
        | mul a b _ _ ha hb => exact ha.mul hb
      · exact int1 _ (gen1 _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩))))
      · dsimp only; rw [hτinv D]; exact int1 _ (gen1 _ (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩)))
    | algebraMap a => exact hA1 a
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb

def _root_.Desingularization.FunctorialResolution.LaurentCharts.InverseSquareMonomialsInFirstChart : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] (r : ℕ)
    (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)),
    Submodule.span A (Set.range C.chartGenerator) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) →
    ∀ (i : Fin C.chartCount) (h c s α : A) (δ : Fin r → A), h ≠ 0 → c ≠ 0 → s ≠ 0 → α ≠ 0 →
      c ∈ 𝔠 → s ∈ IS → α ∈ 𝔞 ^ d → (∀ D, δ D ∈ 𝔡 D) →
      C.chartGenerator i = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) *
        ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)) →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.HasInverseSquareMonomials C i (fun D => (algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomials_mem_firstChart : _root_.Desingularization.FunctorialResolution.LaurentCharts.InverseSquareMonomialsInFirstChart.{u} := by
  intro A _ _ r 𝔠 𝔞 IS 𝔡 d C hspan i h c s α δ hh hc hs hα hcm hsm hαm hδm hcc D
  rw [inv_inv]
  change _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D _) ∈ C.chartAlgebra i
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_inverseSquareMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div]
  have hz : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * δ D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 3 ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D := by
    unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
    simp only [Submodule.add_eq_sup]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal (Ideal.mul_mem_mul hαm (hδm D))) (Submodule.mem_span_singleton_self _)))
  have hCVS : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS :=
    Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_vertexMonomial_mem_weightedMonomialSubmodule 𝔠 𝔞 𝔡 d hcm hαm) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal hsm)
  have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.mul_inv_firstGenerator_mem_firstChart C i (hspan ▸ Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_prod_update_mem_weightedMonomialSubmodule 𝔠 𝔞 𝔡 d hcm hαm D _ hz) hCVS)
  rw [hcc, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_update_ratio_eq h c s α hh hc hs hα D _] at h1
  have h2 := (C.chartAlgebra i).mul_mem h1 ((C.chartAlgebra i).algebraMap_mem h)
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero (A := A) D
  have ha' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hα
  have hH := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hh
  rwa [map_mul, map_mul, show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 3 *
    (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h)⁻¹ *
      algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α)⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 2 by
    field_simp] at h2

end

end Desingularization.FunctorialResolution.LaurentCharts.PolynomialityOfCharts
