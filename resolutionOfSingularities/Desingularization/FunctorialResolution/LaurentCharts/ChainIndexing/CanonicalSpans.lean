import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.CanonicalSpans
universe u

section

section

variable {A B L : Type u} [CommRing A] [CommRing B] [CommRing L] [Algebra B L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mul_mem_of_map_eq (bA bB : A →+* B) {J : Ideal A} (hJ : J.map bA = J.map bB) {T : Set A}
    (hT : Ideal.span T = J) (M : Submodule B L) (w : L) (h : ∀ z ∈ T, algebraMap B L (bB z) * w ∈ M) :
    ∀ c ∈ J, algebraMap B L (bA c) * w ∈ M := by
  intro c hc
  have hm : bA c ∈ Ideal.span (bB '' T) := by
    rw [← Ideal.map_span, hT, ← hJ]; exact Ideal.mem_map_of_mem _ hc
  suffices H : ∀ y ∈ Ideal.span (bB '' T), algebraMap B L y * w ∈ M from H _ hm
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨z, hz, rfl⟩ := hx; exact h z hz
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact M.add_mem hx hy
  | smul d x _ hx =>
    rw [smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]
    exact M.smul_mem d hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.submodulesAgreeAtPrime_of_eq {M : Type u} [AddCommGroup M] [Module B M] (P : Ideal B) [P.IsPrime] {S₁ S₂ : Submodule B M}
    (h : S₁ = S₂) : _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P S₁ S₂ :=
  ⟨1, fun h1 => (‹P.IsPrime›.ne_top) ((Ideal.eq_top_iff_one P).2 h1), fun x hx => by rw [one_smul, ← h]; exact hx,
    fun x hx => by rw [one_smul, h]; exact hx⟩

end

variable {A : Type u} [CommRing A] [IsDomain A] {B : Type u} [CommRing B]
  (b₁ b₂ : A →+* B) (φ₁ φ₂ : FractionRing A →+* FractionRing B)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_map_firstGenerators_eq (La Ls : List A)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x)) (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (hJ : (Ideal.span {x | x ∈ La} * Ideal.span {x | x ∈ Ls}).map b₁ =
      (Ideal.span {x | x ∈ La} * Ideal.span {x | x ∈ Ls}).map b₂) (BY : Subalgebra B (FractionRing B)) :
    Submodule.span BY (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls}) = Submodule.span BY (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls}) := by
  have key : ∀ (c₁ c₂ : A →+* B) (ψ₁ ψ₂ : FractionRing A →+* FractionRing B),
      (∀ x, ψ₁ (algebraMap A _ x) = algebraMap B _ (c₁ x)) → (∀ x, ψ₂ (algebraMap A _ x) = algebraMap B _ (c₂ x)) →
      (Ideal.span {x | x ∈ La} * Ideal.span {x | x ∈ Ls}).map c₁ =
        (Ideal.span {x | x ∈ La} * Ideal.span {x | x ∈ Ls}).map c₂ →
      Submodule.span BY (ψ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls}) ≤ Submodule.span BY (ψ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls}) := by
    intro c₁ c₂ ψ₁ ψ₂ h₁ h₂ hc
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha, s, hs, rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators.1 hg
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mul_mem_of_map_eq c₁ c₂ hc (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_firstGenerators La Ls)
      ((Submodule.span BY (ψ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls})).restrictScalars B) 1 (fun z hz => by
        rw [mul_one, ← h₂]; exact Submodule.subset_span ⟨_, hz, rfl⟩) (a * s)
      (Ideal.mul_mem_mul (Ideal.subset_span (s := {x : A | x ∈ La}) ha) (Ideal.subset_span (s := {x : A | x ∈ Ls}) hs))
    rw [mul_one, ← h₁] at this
    exact this
  exact le_antisymm (key b₁ b₂ φ₁ φ₂ hφ₁ hφ₂ hJ) (key b₂ b₁ φ₂ φ₁ hφ₂ hφ₁ hJ.symm)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_map_secondGenerators_le {La Ls Lb Le : List A} {N : ℕ} (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0)
    {l l' : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) (hl' : l' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x)) (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (hJ : (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}).map b₁ =
      (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}).map b₂)
    (hb : (Ideal.span {x | x ∈ Lb}).map b₁ = (Ideal.span {x | x ∈ Lb}).map b₂)
    (he : (Ideal.span {x | x ∈ Le}).map b₁ = (Ideal.span {x | x ∈ Le}).map b₂)
    (BY : Subalgebra B (FractionRing B)) (hB : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l, φ₁ x ∈ BY) :
    Submodule.span BY (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l}) ≤
      Submodule.span BY (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l'}) := by
  set M := (Submodule.span BY (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l'})).restrictScalars B with hM
  have hw : φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l') * φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹ ∈ BY := by
    have hm' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hl'
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mul_mem_of_map_eq b₂ b₁ hJ.symm (Ideal.span_eq _) (Subalgebra.toSubmodule BY) (φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹) (fun z hz => by
        rw [← hφ₁, ← map_mul]; exact hB _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_secondStepDenominator ha0 hs0 hl z hz)) _
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (s := {x : A | x ∈ La}) hm'.1) N)
        (Ideal.subset_span (s := {x : A | x ∈ Ls}) hm'.2))
    rw [← hφ₂] at this
    exact this
  have hx' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator_ne_zero (N := N) ha0 hs0 hl'
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, rfl⟩
  rcases _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.1 hg with ⟨b, hb', rfl⟩ | ⟨z, hz, rfl⟩
  · have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mul_mem_of_map_eq b₁ b₂ hb rfl M (φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹) (fun z hz => by
        have e : algebraMap B (FractionRing B) (b₂ z) * φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹ =
            (⟨_, hw⟩ : BY) • φ₂ (algebraMap A _ z * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l')⁻¹) := by
          show _ = φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l') * φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹ * φ₂ (algebraMap A _ z * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l')⁻¹)
          rw [← hφ₂]
          have e2 : φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l') * φ₂ (algebraMap A _ z * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l')⁻¹) = φ₂ (algebraMap A _ z) := by
            rw [← map_mul]; congr 1; field_simp
          calc φ₂ (algebraMap A _ z) * φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹
              = φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l') * φ₂ (algebraMap A _ z * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l')⁻¹) * φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹ := by rw [e2]
            _ = _ := by ring
        rw [e]
        exact (Submodule.restrictScalars_mem B _ _).2 (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_image_of_mem φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inl ⟨z, hz, rfl⟩))))))
      b (Ideal.subset_span (s := {x : A | x ∈ Lb}) hb')
    rw [map_mul, hφ₁]
    exact this
  · have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mul_mem_of_map_eq b₁ b₂ he rfl M 1 (fun z hz => by
        rw [mul_one, ← hφ₂]
        exact (Submodule.restrictScalars_mem B _ _).2 (Submodule.subset_span
          (Set.mem_image_of_mem φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inr ⟨z, hz, rfl⟩)))))
      z (Ideal.subset_span (s := {x : A | x ∈ Le}) hz)
    rw [mul_one, ← hφ₁] at this
    exact this

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.CanonicalSpans
