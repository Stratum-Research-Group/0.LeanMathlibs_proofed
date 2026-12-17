import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.RadicalBaseChange
import Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.Divisibility
import Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.PrincipalOverlaps
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.SpanPushforward
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

variable {k R L : Type u} [Field k] [CommRing L] [Algebra k L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.mem_span_of_mem_idealSpan (R₀ : Subalgebra k L) (S : Set L) {x : R₀}
    (hx : x ∈ Ideal.span {y : R₀ | (y : L) ∈ S}) : (x : L) ∈ Submodule.span R₀ S := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    have e : ((c • y : R₀) : L) = c • (y : L) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.map_mem_span {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ} (φ : K →+* K')
    (Bs : Set K') (R₀ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hz : z ∈ Submodule.span R₀ G) :
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ z ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ Bs R₀) (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' G) := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c y _ hy =>
    have e : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (c • y) =
        (⟨_, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ Bs R₀ c.2⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ Bs R₀) • AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ y := by
      show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ ((c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y) = _
      rw [map_mul]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.canonical_span {A B K' : Type u} [CommRing A] [CommRing B] [Field K'] [Algebra B K'] [Algebra k K'] {r : ℕ}
    (bA bB : A →+* B) (I : Ideal A) (hI : I.map bA = I.map bB) (R₂ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r))
    (hB : ∀ β : B, (AddMonoidAlgebra.single 0 (algebraMap B K' β) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ R₂) {c : A} (hc : c ∈ I) :
    (AddMonoidAlgebra.single 0 (algebraMap B K' (bA c)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈
      Submodule.span R₂ ((fun c => (AddMonoidAlgebra.single 0 (algebraMap B K' (bB c)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) '' (I : Set A)) := by
  have hcm : bA c ∈ Ideal.span (bB '' (I : Set A)) := by
    have := Ideal.mem_map_of_mem bA hc
    rw [hI] at this
    exact this
  suffices key : ∀ z ∈ Ideal.span (bB '' (I : Set A)), (AddMonoidAlgebra.single 0 (algebraMap B K' z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈
      Submodule.span R₂ ((fun c => (AddMonoidAlgebra.single 0 (algebraMap B K' (bB c)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) '' (I : Set A)) from
    key _ hcm
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c', hc', rfl⟩ := hy
    exact Submodule.subset_span ⟨c', hc', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, AddMonoidAlgebra.single_add]
    exact Submodule.add_mem _ hx hy
  | smul β x _ hx =>
    have e : (AddMonoidAlgebra.single 0 (algebraMap B K' (β • x)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        (⟨AddMonoidAlgebra.single 0 (algebraMap B K' β), hB β⟩ : R₂) •
          (AddMonoidAlgebra.single 0 (algebraMap B K' x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) := by
      show _ = (AddMonoidAlgebra.single 0 (algebraMap B K' β) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * AddMonoidAlgebra.single 0 (algebraMap B K' x)
      rw [AddMonoidAlgebra.single_mul_single, add_zero, smul_eq_mul, map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hx

end

variable {k : Type u} [Field k] {s : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.uniformizer_single (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)] [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)]
    (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (h₁ : ∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (h₂ : ∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x))
    (a : Γ(Y.variety.X, ⊤)) (ha : a ≠ 0) {r : ℕ} (R₀ R₀' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
    (hR₀ : ∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ R₀)
    (I : Ideal Γ(W.variety.X, ⊤)) (hI : I.map b₁.morphism.appTop.hom = I.map b₂.morphism.appTop.hom)
    (π π' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r) (hπ : π ∈ R₀)
    (hπrad : Ideal.span {(⟨π, hπ⟩ : R₀)} = (Ideal.span {x : R₀ | ∃ c ∈ I,
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r) = AddMonoidAlgebra.single 0 (algebraMap _ _ c)}).radical)
    (hπ' : π' ∈ R₀')
    (hπ'rad : Ideal.span {(⟨π', hπ'⟩ : R₀')} = (Ideal.span {x : R₀' | ∃ c ∈ I,
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r) = AddMonoidAlgebra.single 0 (algebraMap _ _ c)}).radical)
    (hgo : _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.IsPrincipalOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R₀)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R₀')) :
    ∃ v ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R₀ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R₀'),
      AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ π' = v * AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ π := by
  set K := FractionRing Γ(W.variety.X, ⊤)
  set KB := FractionRing Γ(Y.variety.X, ⊤)
  set Ba : Set KB := Set.range (algebraMap Γ(Y.variety.X, ⊤) KB) ∪ {(algebraMap Γ(Y.variety.X, ⊤) KB a)⁻¹}
  set R₁ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ Ba R₀
  set R₂ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Ba R₀'
  set G₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) := (fun c => AddMonoidAlgebra.single 0 (φ₁ (algebraMap _ K c))) '' (I : Set Γ(W.variety.X, ⊤))
  have hrad₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.radical_baseChange W Y b₁ φ₁ h₁ a ha R₀ hR₀ I π hπ (_root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.radical_of_span_eq R₀ hR₀ I π hπ hπrad)
  have hmem : (⟨π', hπ'⟩ : R₀') ∈ (Ideal.span {x : R₀' | ∃ c ∈ I,
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = AddMonoidAlgebra.single 0 (algebraMap _ _ c)}).radical := by
    rw [← hπ'rad]; exact Ideal.subset_span rfl
  obtain ⟨m, hm⟩ := hmem
  have hm' : π' ^ m ∈ Submodule.span R₀' ((fun c => AddMonoidAlgebra.single 0 (algebraMap _ K c)) ''
      (I : Set Γ(W.variety.X, ⊤))) := by
    have hsub : {x : R₀' | ∃ c ∈ I, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = AddMonoidAlgebra.single 0 (algebraMap _ _ c)} ⊆
        {y : R₀' | (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (fun c => AddMonoidAlgebra.single 0 (algebraMap _ K c)) '' (I : Set Γ(W.variety.X, ⊤))} :=
      fun y ⟨c, hc, hy⟩ => ⟨c, hc, hy.symm⟩
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.mem_span_of_mem_idealSpan R₀' ((fun c => AddMonoidAlgebra.single 0 (algebraMap _ K c)) '' (I : Set Γ(W.variety.X, ⊤)))
      (x := (⟨π', hπ'⟩ : R₀') ^ m) (Ideal.span_mono hsub hm)
    simpa using this
  have hpush : ∀ z ∈ Submodule.span R₀' ((fun c => AddMonoidAlgebra.single 0 (algebraMap _ K c)) ''
      (I : Set Γ(W.variety.X, ⊤))), AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ z ∈ Submodule.span R₂ G₁ := by
    intro z hz
    have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.map_mem_span φ₂ Ba R₀' _ hz
    refine Submodule.span_le.mpr ?_ h1
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have e : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ (AddMonoidAlgebra.single 0 (algebraMap _ K c)) =
        AddMonoidAlgebra.single 0 (algebraMap Γ(Y.variety.X, ⊤) KB (b₂.morphism.appTop.hom c)) := by
      rw [AddMonoidAlgebra.mapRingHom_single, h₂]
    rw [e]
    have hG : (fun c => AddMonoidAlgebra.single 0 (algebraMap Γ(Y.variety.X, ⊤) KB (b₁.morphism.appTop.hom c))) '' (I : Set Γ(W.variety.X, ⊤))
        = G₁ := by
      show _ = (fun c => AddMonoidAlgebra.single 0 (φ₁ (algebraMap _ K c))) '' (I : Set Γ(W.variety.X, ⊤))
      congr 1
      funext c
      rw [h₁]
    rw [← hG]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.canonical_span b₂.morphism.appTop.hom b₁.morphism.appTop.hom I hI.symm R₂
      (fun β => Algebra.subset_adjoin (Or.inr ⟨_, Or.inl ⟨β, rfl⟩, rfl⟩)) hc
  have hpow : (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ π') ^ m ∈ Submodule.span R₂ G₁ := by
    rw [← map_pow]; exact hpush _ hm'
  obtain ⟨t, ht, s', hts, hov⟩ := hgo
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.uniformizer_dvd R₁ R₂ ht hts hov G₁ hrad₁ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₂ Ba R₀' hπ') ⟨m, hpow⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.SpanPushforward
