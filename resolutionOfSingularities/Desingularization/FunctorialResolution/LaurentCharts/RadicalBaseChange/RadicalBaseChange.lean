import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.SmoothTensor
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.RadicalBaseChange
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.radical_of_span_eq {k A K : Type u} [Field k] [CommRing A] [Field K] [Algebra A K] [Algebra k K] {r : ℕ}
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : ∀ x : A, AddMonoidAlgebra.single 0 (algebraMap A K x) ∈ R)
    (I : Ideal A) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hπ : π ∈ R)
    (h : Ideal.span {(⟨π, hπ⟩ : R)} =
      (Ideal.span {x : R | ∃ c ∈ I, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = AddMonoidAlgebra.single 0 (algebraMap A K c)}).radical) :
    ∀ x ∈ R, ∀ m : ℕ, x ^ m ∈ Submodule.span R
      ((fun c => AddMonoidAlgebra.single 0 (algebraMap A K c)) '' (I : Set A)) → x ∈ Submodule.span R {π} := by
  intro x hx m hm
  have h1 : ∀ z ∈ Submodule.span R ((fun c => AddMonoidAlgebra.single 0 (algebraMap A K c)) '' (I : Set A)),
      ∃ w ∈ Ideal.span {x : R | ∃ c ∈ I, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = AddMonoidAlgebra.single 0 (algebraMap A K c)},
        (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hz.elim fun c hc => ⟨⟨_, hR c⟩, Ideal.subset_span ⟨c, hc.1, rfl⟩, hc.2⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add z w _ _ hz hw =>
      exact hz.elim fun a ha => hw.elim fun b hb => ⟨a + b, add_mem ha.1 hb.1, by
        rw [Subalgebra.coe_add, ha.2, hb.2]⟩
    | smul c z _ hz =>
      exact hz.elim fun a ha => ⟨c * a, Ideal.mul_mem_left _ c ha.1, by
        rw [Subalgebra.coe_mul, ha.2]; rfl⟩
  refine (h1 _ hm).elim fun w hw => ?_
  have hxr : (⟨x, hx⟩ : R) ∈ Ideal.span {(⟨π, hπ⟩ : R)} := by
    rw [h]
    refine ⟨m, ?_⟩
    have : (⟨x, hx⟩ : R) ^ m = w := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hw.2.symm)
    rw [this]; exact hw.1
  refine (Ideal.mem_span_singleton'.mp hxr).elim fun c hc => ?_
  exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.radical_baseChange {k : Type u} [Field k] {s : ℕ} (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)]
    [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (hφ : ∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (b.morphism.appTop.hom x))
    (a : Γ(Y.variety.X, ⊤)) (ha : a ≠ 0) {r : ℕ} (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
    (hR : ∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ R)
    (I : Ideal Γ(W.variety.X, ⊤)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r) (hπ : π ∈ R)
    (hrad : ∀ x ∈ R, ∀ m : ℕ, x ^ m ∈ Submodule.span R ((fun c => AddMonoidAlgebra.single 0
      (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) c)) '' (I : Set Γ(W.variety.X, ⊤))) → x ∈ Submodule.span R {π}) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R, ∀ m : ℕ,
      x ^ m ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
          {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R)
        ((fun c => AddMonoidAlgebra.single 0 (φ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) c))) ''
          (I : Set Γ(W.variety.X, ⊤))) →
      x ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
          {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R)
        {AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ π} := by
  have := b.smooth
  have hf : (b.morphism.appTop.hom).Flat := HasRingHomProperty.appTop (P := @AlgebraicGeometry.Flat) b.morphism inferInstance
  have hfs : (b.morphism.appTop.hom).Smooth := HasRingHomProperty.appTop (P := @AlgebraicGeometry.Smooth) b.morphism inferInstance
  have hk : ∀ c : k, ∃ y : Γ(Y.variety.X, ⊤), algebraMap k (FractionRing Γ(Y.variety.X, ⊤)) c =
      algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) y := fun c => ⟨_, rfl⟩
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.radical_generators_of_flat (A := Γ(W.variety.X, ⊤)) (A' := Γ(Y.variety.X, ⊤)) hk b.morphism.appTop.hom hf hfs φ hφ a ha r R hR I π hπ hrad

end

end Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.RadicalBaseChange
