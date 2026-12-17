import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.SecondChartDirection
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.AssemblyOfSpans
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.LocalizedSpans
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartsAfterSecondStep
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

private theorem constant_mem_span_mul_of_pow_add {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X}
    (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)] (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank))
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) {e E : ℕ} (hle : e ≤ E)
    (he : ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e, single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈
      Submodule.span Y Gn) :
    ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ (E + E), (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ Submodule.span Y (Set.image2 (· * ·) Gn Gn) := by
  intro a ha
  rw [pow_add] at ha
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · have hx' := he x (Ideal.pow_le_pow_right hle hx)
    have hy' := he y (Ideal.pow_le_pow_right hle hy)
    have e : (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) (x * y)) :
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) = single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) x) *
          single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) y) := by
      rw [single_mul_single, add_zero, map_mul]
    rw [e, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.span_image2_mul_span]
    exact Submodule.subset_span ⟨_, hx', _, hy', rfl⟩
  · rw [map_add, single_add]
    exact Submodule.add_mem _ hx hy

private theorem exists_chart_cover_of_partition_of_unity_of_glued {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X}
    (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [hd : IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (X2 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (n : ℕ) (f b : Fin n → FractionRing Γ(W.variety.X, ⊤))
    (O : Fin n → Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin n → Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (Gn : Fin n → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank))
    (hfb : ∀ q, f q ∈ X2 ∧ b q ∈ X2) (hsum : ∑ q, b q * f q = 1)
    (hO : ∀ q, O q = Algebra.adjoin k ((X2 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {(f q)⁻¹}))
    (hA : ∀ q, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G (O q) (l q)) (hG : ∀ q, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsGluedSecondGeneratorSet R W G C (O q) (l q) (Gn q)) :
    ∃ L : List (FractionRing Γ(W.variety.X, ⊤)), L ≠ [] ∧ (∀ g ∈ L, g ∈ X2 ∧ g ≠ 0) ∧
      (∃ e' : ℕ, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈
        Submodule.span X2 {g | g ∈ L}) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C X2 L ∧
      ∀ idx < L.length, ∃ (O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
        (Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) (cn : FractionRing Γ(W.variety.X, ⊤)) (nn : Fin G.rank → ℤ),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X2 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L} (L.getD idx 1)) O' l' Gn' cn nn := by
  classical
  have hk : ∀ c : k, algebraMap k (FractionRing Γ(W.variety.X, ⊤)) c ∈ X2 := fun c => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_field_mem W X2 c
  have hlO : ∀ q D, l q D ∈ O q := fun q D => ((hA q).2.2.2.2.2.2).elim fun _ ht => (ht.2.2.2 D).1
  have hcomp : ∀ q q' (z : FractionRing Γ(W.variety.X, ⊤)), z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) →
      ∃ γ : FractionRing Γ(W.variety.X, ⊤), γ ≠ 0 ∧ γ⁻¹ ∈ O q ∧
        ∃ M : ℕ, γ ^ M * z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))) := by
    intro q q' z hz
    obtain ⟨γ, hγ0, hΓ, hγinv, -, hY, -⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_common_denominator_of_admissible R W G (hA q') (hA q)
    exact ⟨γ, hγ0, hγinv, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.degree_zero_saturated hΓ hY (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizingSet_saturated C hΓ hY hy) hz⟩
  choose e he using fun q => (hG q).2.2.2.2.2.1
  set E : ℕ := Finset.univ.sup e with hEdef
  have hsqIS : ∀ q, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ (E + E), (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Set.image2 (· * ·) (Gn q) (Gn q)) :=
    fun q => constant_mem_span_mul_of_pow_add R W G _ (Gn q) (Finset.le_sup (f := e) (Finset.mem_univ q)) (he q)
  obtain ⟨L, hne, hmem, hH, hPin, hidx⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_chart_cover_of_glued_generators C X2 hk f b O l Gn hfb hsum hO (fun q => (hA q).2.1) hlO
    (fun q => (hA q).2.2.2.2.1.1) (fun q => (hA q).2.2.1) (fun q => (hG q).1) (fun q => (hG q).2.1)
    (fun q => (hG q).2.2.1) (fun q => (hG q).2.2.2.1) (fun q => (hG q).2.2.2.2.1) (fun q => (hG q).2.2.2.2.2.2) hcomp
  refine ⟨L, hne, hmem, ⟨E + E, fun a ha => hH _ fun q => (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_degreeZeroSquare_iff C _ (Gn q) (hG q).2.2.2.2.1 _).2 (hsqIS q a ha)⟩,
    ⟨n, f, b, O, l, hfb, hsum, hO, hA, hPin⟩, fun idx hi => ?_⟩
  obtain ⟨q, Gn', cn, nn, hfin, hmon, hsub, hcn, hmn, hspeq, hsq, hlink, hzero⟩ := hidx idx hi
  exact ⟨O q, l q, Gn', cn, nn, hA q, hfin, hmon, hsub, hcn, hmn, hspeq,
    ⟨E + E, fun a ha => hsq _ (hsqIS q a ha)⟩, hlink, hzero⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.exists_chart_cover_of_partition_of_unity : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondStepChartsExist.{u} := by
  intro k _ _ p _ _ s j R W w G
  exact fun C La Ls Lb Le N e _ i₁ _ l₁ _ n f b O l Gn hfb hsum hO hA hG =>
    exists_chart_cover_of_partition_of_unity_of_glued (hd := G.isDomain) R W G C _ n f b O l Gn hfb hsum hO hA hG

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartsAfterSecondStep
