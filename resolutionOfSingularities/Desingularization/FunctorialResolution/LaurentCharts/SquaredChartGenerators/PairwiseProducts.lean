import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.DegreeZeroLocalization
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.PairwiseProducts
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

variable {B : Type u} [CommRing B] {k₁ k₂ : Type u} [CommRing k₁] [CommRing k₂] [Algebra k₁ B] [Algebra k₂ B]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_span_of_subset_ring {T₁ : Subalgebra k₁ B} {T₂ : Subalgebra k₂ B} (h : (T₁ : Set B) ⊆ T₂) {X : Set B} {x : B}
    (hx : x ∈ Submodule.span T₁ X) : x ∈ Submodule.span T₂ X := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have e : a • y = (⟨(a : B), h a.2⟩ : T₂) • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_eq_of_subset_ring {T₁ : Subalgebra k₁ B} {T₂ : Subalgebra k₂ B} (h : (T₁ : Set B) ⊆ T₂) {X Y : Set B}
    (hXY : Submodule.span T₁ X = Submodule.span T₁ Y) : Submodule.span T₂ X = Submodule.span T₂ Y := by
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_span_of_subset_ring h ?_
    rw [← hXY]
    exact Submodule.subset_span hx
  · refine Submodule.span_le.2 fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_span_of_subset_ring h ?_
    rw [hXY]
    exact Submodule.subset_span hx

end

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.base_mem_and_exists_center_ratio (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    [IsDomain Γ(W.variety.X, ⊤)] {O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))} {l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)}
    (hA : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) :
    (∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ O) ∧
    ∃ s' : Γ(W.variety.X, ⊤), s' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ∧ s' ≠ 0 ∧
      ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a *
        (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) s')⁻¹ ∈ O := by
  obtain ⟨c, s', α, δ, Of, φ, -, hs, -, -, -, hsm, -, -, hup, -, -, -, hO, -⟩ := hA.1
  have hsK : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) s' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hs
  have hq : ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a *
      (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) s')⁻¹ ∈ O := fun a ha => by
    have hr : algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a * (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) s')⁻¹ ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree 1 c s' α δ :=
      Or.inl (Or.inl (Or.inr ⟨a, ha, by rw [div_eq_mul_inv]⟩))
    rw [hO]
    exact Algebra.subset_adjoin (Or.inl (hup hr))
  refine ⟨fun x => ?_, s', hsm, hs, hq⟩
  have h := hq (x * s') (Ideal.mul_mem_left _ _ hsm)
  rwa [map_mul, mul_assoc, mul_inv_cancel₀ hsK, mul_one] at h

section

variable {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Set.image2 (· * ·) (Set.range fun a => single (w a) (c a)) (Set.range fun a => single (w a) (c a))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isHomEl_single (n : Fin r → ℤ) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  ⟨n, fun x hx => by simpa using Finsupp.support_single_subset hx⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isHomEl_of_mem_pairwiseProducts {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) : ∀ g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts w c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g := by
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  simp only [single_mul_single]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isHomEl_single _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts_finite {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) : (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts w c).Finite :=
  Set.Finite.image2 _ (Set.finite_range _) (Set.finite_range _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.single_sq_mem_pairwiseProducts {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) (a : Fin m) :
    (single (2 • w a) (c a ^ 2) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts w c :=
  ⟨_, ⟨a, rfl⟩, _, ⟨a, rfl⟩, by simp only [single_mul_single, two_smul, sq]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts_subset {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) {S : Subalgebra k' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (h : ∀ a, (single (w a) (c a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S) : _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts w c ⊆ S := by
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact S.mul_mem (h a) (h b)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_eq_single_mul_of_mem_span {R T : Subalgebra k' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} (hc : c ≠ 0)
    (hRT : R ≤ T) (hGT : ∀ g ∈ G, g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ T) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hz : z ∈ Submodule.span R G) :
    ∃ h ∈ T, z = single n c * h := by
  have hu : single n c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc, AddMonoidAlgebra.one_def]
  induction hz using Submodule.span_induction with
  | mem g hg => exact ⟨g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, hGT g hg, by rw [mul_left_comm, hu, mul_one]⟩
  | zero => exact ⟨0, T.zero_mem, (mul_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, T.add_mem ha hb, (mul_add _ _ _).symm⟩
  | smul a x _ hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    refine ⟨(a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * b, T.mul_mem (hRT a.2) hb, ?_⟩
    change (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single n c * b) = _
    ring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mul_homInv_mem_nblGr {R : Subalgebra k' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ G) : x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n :=
  isIntegral_algebraMap (R := Algebra.adjoin k' ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G))
    (x := (⟨_, Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩ : Algebra.adjoin k' ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
      (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)))

end

section

variable {A : Type u} [CommRing A] {K : Type u} [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_ideal_span_iff_coe_mem (T : Subalgebra A K) (X : Set T) (z : T) :
    z ∈ Ideal.span X ↔ (z : K) ∈ Submodule.span T ((fun x : T => (x : K)) '' X) := by
  have e : Submodule.span T ((fun x : T => (x : K)) '' X) =
      (Submodule.span T X).map (Algebra.linearMap T K) := by
    rw [← Submodule.span_image]; rfl
  rw [e, Submodule.mem_map]
  constructor
  · exact fun hz => ⟨z, hz, rfl⟩
  · rintro ⟨y, hy, hyz⟩
    have : y = z := Subtype.ext hyz
    rw [← this]
    exact hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.map_eq_span_singleton_of (T : Subalgebra A K) (I : Ideal A) (y : T)
    (h : Submodule.span T (algebraMap A K '' (I : Set A)) = Submodule.span T {(y : K)}) :
    I.map (algebraMap A T) = Ideal.span {y} := by
  ext z
  rw [Ideal.map, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_ideal_span_iff_coe_mem, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_ideal_span_iff_coe_mem, Set.image_singleton, ← h, Set.image_image]
  rfl

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k₀ : Type u} [Field k₀] [Algebra k₀ (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.offZ_one (W : Subalgebra k₀ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W 1 0 = W := by
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset le_rfl ?_)) (fun x hx => Algebra.subset_adjoin (Or.inl hx))
  rintro _ rfl
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero, inv_one, ← AddMonoidAlgebra.one_def]
  exact W.one_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.degreeZero_offZ_eq (W : Subalgebra k₀ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (C : Subalgebra A (FractionRing A))
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C : Set (FractionRing A)))
    {f : FractionRing A} (hfC : f ∈ C) (hf : f ≠ 0) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W f 0) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv C f : Set (FractionRing A)) := by
  have hfW : (single 0 f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ W := by
    have h : (single 0 f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
      rw [hC]; exact ⟨f, hfC, rfl⟩
    exact h.1
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, N, rfl⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.exists_eq_mul_of_mem_monomialInverted hf hfW hx.1 hx.2
    have hz' : z ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := hz
    rw [hC] at hz'
    obtain ⟨z', hz', rfl⟩ := hz'
    refine ⟨z' * f⁻¹ ^ N, (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hfC hf).2 ⟨z', hz', N, rfl⟩, ?_⟩
    rw [single_mul_single, zero_add, zpow_neg, zpow_natCast, inv_pow]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z', hz', N, rfl⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hfC hf).1 hy
    have hz'W : (single 0 z' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ W := by
      have h : (single 0 z' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
        rw [hC]; exact ⟨z', hz', rfl⟩
      exact h.1
    have e : (single 0 (z' * f⁻¹ ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 z' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f 0 ^ N := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero, single_pow, nsmul_zero, single_mul_single, zero_add]
    refine ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
    show (single 0 (z' * f⁻¹ ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W f 0
    rw [e]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.le_localization W f hz'W)
      (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.homInv_mem_localization W f) _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_normalizedBlowupSubalgebra_of_isIntegral (X G : Set (FractionRing A)) (g : FractionRing A) (x : FractionRing A)
    (hx : IsIntegral (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g) x) : x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra at hx ⊢
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_trans (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (A := integralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) (FractionRing A)) x
    (by
      obtain ⟨p, hp, hpx⟩ := hx
      exact ⟨p, hp, hpx⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_normalizedBlowupSubalgebra_of_mem {X G : Set (FractionRing A)} {g x : FractionRing A} (hx : x ∈ X) :
    x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (x := (⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ : Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mul_inv_mem_normalizedBlowupSubalgebra {X G : Set (FractionRing A)} {g x : FractionRing A} (hx : x ∈ G) :
    x * g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, ← Ring.inverse_eq_inv']
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (x := (⟨_, Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩ :
      Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.normalizedBlowupSubalgebra_eq_adjoinInv_of_unit (C4 : Subalgebra A (FractionRing A)) (hC4 : ∀ x : FractionRing A, IsIntegral C4 x → x ∈ C4)
    (H : List (FractionRing A)) (hH : ∀ x ∈ H, x ∈ C4)
    (h1 : (1 : FractionRing A) ∈ Submodule.span C4 {x | x ∈ H}) {η : FractionRing A} (hη : η ∈ H) (hη0 : η ≠ 0) :
    _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C4 : Set (FractionRing A)) {x | x ∈ H} η = _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv C4 η := by
  apply le_antisymm
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hC4 (hH η hη) hη0) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv C4 η) ?_
    intro x hx
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv C4 η (hH x hx))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv C4 η)
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_normalizedBlowupSubalgebra_of_mem hx) ?_
    have key : ∀ z ∈ Submodule.span C4 {x | x ∈ H}, z * η⁻¹ ∈
        _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C4 : Set (FractionRing A)) {x | x ∈ H} η := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mul_inv_mem_normalizedBlowupSubalgebra hy
      | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
      | smul a x _ hx =>
        change ((a : FractionRing A) * x) * η⁻¹ ∈ _
        rw [mul_assoc]
        exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_normalizedBlowupSubalgebra_of_mem a.2) hx
    simpa using key 1 h1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_common_refinement_of_unit_cover (C4 : Subalgebra A (FractionRing A)) {m : ℕ} (φ ψ : Fin m → FractionRing A)
    (hφ : ∀ a, φ a ∈ C4) (hφ0 : ∀ a, φ a ≠ 0) (hφψ : ∀ a, φ a * ψ a = 1)
    (h1 : (1 : FractionRing A) ∈ Submodule.span C4 (Set.range φ))
    (C4' : Fin m → Subalgebra A (FractionRing A)) (hψ : ∀ a, ψ a ∈ C4' a)
    (hloc : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv C4 (φ a) = _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C4' a) (ψ a))
    (Ha : Fin m → List (FractionRing A))
    (hHa : ∀ a, ∀ x ∈ Ha a, x ∈ C4' a ∧ x ≠ 0)
    (hsp : ∀ a, (1 : FractionRing A) ∈ Submodule.span (C4' a) {x | x ∈ Ha a}) :
    ∃ H : List (FractionRing A), H ≠ [] ∧ (∀ η ∈ H, η ∈ C4 ∧ η ≠ 0) ∧
      (1 : FractionRing A) ∈ Submodule.span C4 {η | η ∈ H} ∧
      ∀ η ∈ H, ∃ a, ∃ x ∈ Ha a, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv C4 η =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C4' a) (x * ψ a) := by
  classical
  have hψ0 : ∀ a, ψ a ≠ 0 := fun a h => by have := hφψ a; rw [h, mul_zero] at this; exact zero_ne_one this
  have hψinv : ∀ a, ψ a = (φ a)⁻¹ := fun a => eq_inv_of_mul_eq_one_right (hφψ a)
  have hmem : ∀ a, ∀ y ∈ C4' a, ∃ n : ℕ, y * φ a ^ n ∈ C4 := by
    intro a y hy
    have hy' : y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv C4 (φ a) := by
      rw [hloc a]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ hy
    obtain ⟨z, hz, n, rfl⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff (hφ a) (hφ0 a)).1 hy'
    refine ⟨n, ?_⟩
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (hφ0 a), one_pow, mul_one]
    exact hz
  choose! n hn using fun a x (hx : x ∈ Ha a) => hmem a x (hHa a x hx).1
  let H : List (FractionRing A) :=
    (List.finRange m).flatMap fun a => (Ha a).map fun x => x * φ a ^ (n a x + 1)
  have hH : ∀ η, η ∈ H ↔ ∃ a, ∃ x ∈ Ha a, x * φ a ^ (n a x + 1) = η := by
    intro η
    simp [H, List.mem_flatMap, List.mem_map]
  have hHC : ∀ a, ∀ x ∈ Ha a, x * φ a ^ (n a x + 1) ∈ C4 := fun a x hx => by
    rw [pow_succ, ← mul_assoc]
    exact C4.mul_mem (hn a x hx) (hφ a)
  let M := Submodule.span C4 {η | η ∈ H}
  have hpow : ∀ a, ∃ N : ℕ, φ a ^ N ∈ M := by
    intro a
    obtain ⟨k', b, xs, hsum⟩ := Submodule.mem_span_set'.1 (hsp a)
    have hb : ∀ i, ∃ mi : ℕ, ((b i : C4' a) : FractionRing A) * φ a ^ mi ∈ C4 := fun i => hmem a _ (b i).2
    choose mb hmb using hb
    let N : ℕ := ∑ i, (mb i + n a (xs i) + 1)
    refine ⟨N, ?_⟩
    have e : φ a ^ N = ∑ i, ((b i : FractionRing A) * φ a ^ mb i * φ a ^ (N - (mb i + n a (xs i) + 1))) *
        ((xs i : FractionRing A) * φ a ^ (n a (xs i) + 1)) := by
      have h1' : φ a ^ N = (∑ i, (b i : FractionRing A) * (xs i : FractionRing A)) * φ a ^ N := by
        have : ∑ i, (b i : FractionRing A) * (xs i : FractionRing A) = 1 := hsum
        rw [this, one_mul]
      rw [h1', Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : mb i + n a (xs i) + 1 ≤ N :=
        Finset.single_le_sum (f := fun i => mb i + n a (xs i) + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hN : N = mb i + (N - (mb i + n a (xs i) + 1)) + (n a (xs i) + 1) := by omega
      conv_lhs => rw [hN, pow_add, pow_add]
      ring
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hc : (b i : FractionRing A) * φ a ^ mb i * φ a ^ (N - (mb i + n a (xs i) + 1)) ∈ C4 :=
      C4.mul_mem (hmb i) (C4.pow_mem (hφ a) _)
    have hx : (xs i : FractionRing A) ∈ Ha a := (xs i).2
    have hηH : (xs i : FractionRing A) * φ a ^ (n a (xs i) + 1) ∈ {η | η ∈ H} :=
      (hH _).2 ⟨a, _, hx, rfl⟩
    have := Submodule.smul_mem M (⟨_, hc⟩ : C4) (Submodule.subset_span hηH)
    exact this
  choose Na hNa using hpow
  let N0 : ℕ := ∑ a, Na a
  have hN0 : ∀ a, φ a ^ N0 ∈ M := by
    intro a
    have hle : Na a ≤ N0 := Finset.single_le_sum (f := Na) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have e : φ a ^ N0 = φ a ^ (N0 - Na a) * φ a ^ Na a := by rw [← pow_add]; congr 1; omega
    rw [e]
    exact Submodule.smul_mem M (⟨_, C4.pow_mem (hφ a) _⟩ : C4) (hNa a)
  have h1M : (1 : FractionRing A) ∈ M := by
    let φ' : Fin m → C4 := fun a => ⟨φ a, hφ a⟩
    have htop : Ideal.span (Set.range φ') = ⊤ := by
      rw [Ideal.eq_top_iff_one, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_ideal_span_iff_coe_mem]
      have e : (fun x : C4 => (x : FractionRing A)) '' Set.range φ' = Set.range φ := by
        rw [← Set.range_comp]; rfl
      rw [e]
      exact h1
    have hp := Ideal.span_pow_eq_top (Set.range φ') htop N0
    have h1' : (1 : C4) ∈ Ideal.span ((fun x => x ^ N0) '' Set.range φ') := by
      rw [hp]; exact Submodule.mem_top
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_ideal_span_iff_coe_mem] at h1'
    refine Submodule.span_le.2 ?_ h1'
    rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
    exact hN0 a
  refine ⟨H, ?_, ?_, h1M, ?_⟩
  · intro hnil
    have : M = ⊥ := by
      change Submodule.span C4 {η | η ∈ H} = ⊥
      rw [hnil]
      simp
    have h1' := h1M
    rw [this, Submodule.mem_bot] at h1'
    exact one_ne_zero h1'
  · intro η hη
    obtain ⟨a, x, hx, rfl⟩ := (hH η).1 hη
    exact ⟨hHC a x hx, mul_ne_zero (hHa a x hx).2 (pow_ne_zero _ (hφ0 a))⟩
  · intro η hη
    obtain ⟨a, x, hx, rfl⟩ := (hH η).1 hη
    refine ⟨a, x, hx, le_antisymm ?_ ?_⟩
    · have hxinv : x⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C4' a) (x * ψ a) :=
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem (hψ0 a)
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (hψ a)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
      have hψinv' : (ψ a)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C4' a) (x * ψ a) :=
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem (hHa a x hx).2
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (hHa a x hx).1)
          (by rw [mul_comm]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
      have hC4le : C4 ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C4' a) (x * ψ a) := by
        refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv C4 (φ a)).trans ?_
        rw [hloc a]
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _) hψinv'
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le hC4le ?_
      have e : (x * φ a ^ (n a x + 1))⁻¹ = x⁻¹ * ψ a ^ (n a x + 1) := by
        rw [mul_inv, hψinv, inv_pow]
      rw [e]
      exact Subalgebra.mul_mem _ hxinv
        (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (hψ a)) _)
    · have hφinv : (φ a)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv C4 (x * φ a ^ (n a x + 1)) :=
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem (mul_ne_zero (hHa a x hx).2 (pow_ne_zero _ (hφ0 a)))
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (hn a x hx))
          (by
            have e : φ a * (x * φ a ^ n a x) = x * φ a ^ (n a x + 1) := by ring
            rw [e]
            exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
      have hle : C4' a ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv C4 (x * φ a ^ (n a x + 1)) := by
        refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (C4' a) (ψ a)).trans ?_
        rw [← hloc a]
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _) hφinv
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le hle ?_
      have e : (x * ψ a)⁻¹ = φ a ^ (n a x + 2) * (x * φ a ^ (n a x + 1))⁻¹ := by
        rw [hψinv]
        have := hφ0 a
        have := (hHa a x hx).2
        field_simp
        ring
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (hφ a)) _)
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)

end

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isConstructedChart_of (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    [IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) (cn : FractionRing Γ(W.variety.X, ⊤)) (nn : Fin G.rank → ℤ)
    (hA : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (hGnfin : Gn.Finite)
    (hGnhom : ∀ g ∈ Gn, ∃ (n : Fin G.rank → ℤ) (c : FractionRing Γ(W.variety.X, ⊤)), c ≠ 0 ∧ g = single n c)
    (hGnY : Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (hcn : cn ≠ 0) (hnn : single nn cn ∈ Gn)
    (hGnspan : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))))
    (he : ∃ e : ℕ, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e,
      single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn)
    {m : ℕ} (wt : Fin m → Fin G.rank → ℤ) (c : Fin m → FractionRing Γ(W.variety.X, ⊤)) (hc : ∀ a, c a ≠ 0)
    (hxS : ∀ a, (single (wt a) (c a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (hGJspan : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
        (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn))))
    (hJe : ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, ∃ N : ℕ, single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c))
    (a0 : Fin m) (h : FractionRing Γ(W.variety.X, ⊤)) (hh : h ≠ 0)
    (hhW : single 0 h ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) (c a0 ^ 2) (2 • wt a0))
    (hPL : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) (c a0 ^ 2) (2 • wt a0)) h 0)
      (fun D => (l D)⁻¹))
    (Cn : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (hCn : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) (c a0 ^ 2) (2 • wt a0)) h 0) :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) = (fun x => single 0 x) '' (Cn : Set (FractionRing Γ(W.variety.X, ⊤))))
    (hOCn : (O : Set (FractionRing Γ(W.variety.X, ⊤))) ⊆ Cn)
    (cπ : FractionRing Γ(W.variety.X, ⊤)) (nπ : Fin G.rank → ℤ) (hcπ : cπ ≠ 0)
    (hπW : single nπ cπ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) (c a0 ^ 2) (2 • wt a0))
    (hπ : ∃ hπ : single nπ cπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) (c a0 ^ 2) (2 • wt a0)) h 0,
      Ideal.span {(⟨_, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) (c a0 ^ 2) (2 • wt a0)) h 0)} =
        (Ideal.span {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) (c a0 ^ 2) (2 • wt a0)) h 0 |
          ∃ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) =
            single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a)}).radical) :
    ∃ d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d := by
  obtain ⟨hAO, s', hsm, hs0, hsq⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.base_mem_and_exists_center_ratio R W G hA
  have hsK : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) s' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hs0
  have hOY : ∀ x ∈ O, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := fun x hx =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
  have hYS : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup _ _ _ _
  have hSW : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn ≤
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c) (c a0 ^ 2) (2 • wt a0) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup _ _ _ _
  have hca : c a0 ^ 2 ≠ 0 := pow_ne_zero _ (hc a0)
  obtain ⟨hl0, hFG, hFK, hGood, hb, t, htO, ht0, hta, htd⟩ := hA.2
  refine ⟨⟨O, l, Gn, cn, nn, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts wt c, c a0 ^ 2, 2 • wt a0, cπ, nπ,
    algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) s', 0, h⟩, ?_, ?_⟩
  · refine ⟨hCn, hPL, hl0, fun g hg => ?_, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isHomEl_of_mem_pairwiseProducts wt c, hGnfin, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts_finite wt c, hFG, hFK, hcn, hnn, hGnY, hca,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.single_sq_mem_pairwiseProducts wt c a0, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts_subset wt c hxS, fun a ha => ?_, fun a ha => ?_, hcπ, hsK, hπ, hOY _ (hAO s'),
      ⟨fun a ha => ⟨1, _, hOY _ (hsq a ha), ?_⟩, 1, ?_⟩, hGood, ?_, t, hOCn htO, ht0, ?_, fun D => ?_, hAO, hh,
      hhW, hπW⟩
    · obtain ⟨n, c', -, rfl⟩ := hGnhom g hg
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isHomEl_single n c'
    · obtain ⟨e, he⟩ := he
      refine ⟨e, ?_⟩
      have hz := he (a ^ e) (Ideal.pow_mem_pow ha e)
      have e1 : (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) :
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ^ e =
            single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) (a ^ e)) := by
        rw [single_pow, map_pow, nsmul_zero]
      rw [e1]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_eq_single_mul_of_mem_span hcn (hYS.trans hSW) (fun g hg => hSW (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mul_homInv_mem_nblGr hg)) hz
    · obtain ⟨N, hN⟩ := hJe a ha
      exact ⟨N, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_eq_single_mul_of_mem_span hca hSW (fun g hg => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mul_homInv_mem_nblGr hg) hN⟩
    · rw [pow_one, single_mul_single, zero_add, mul_left_comm, mul_inv_cancel₀ hsK, mul_one]
    · exact Submodule.subset_span ⟨s', hsm, (pow_one _).symm⟩
    · obtain ⟨f0, hf0, hf0', hf⟩ := hb
      exact ⟨f0, hf0, hf0', fun g hg => hOCn (hf g hg)⟩
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_eq_of_subset_ring hOCn hta
    · refine ⟨by rw [inv_inv]; exact hOCn (htd D).1, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.map_eq_span_singleton_of _ _ _ ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_eq_of_subset_ring hOCn (htd D).2]
      congr 2
      simp
  · exact ⟨hA, hcn, hnn, hGnY, hca, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.single_sq_mem_pairwiseProducts wt c a0, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts_subset wt c hxS, hGnspan, hGJspan⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.PairwiseProducts
