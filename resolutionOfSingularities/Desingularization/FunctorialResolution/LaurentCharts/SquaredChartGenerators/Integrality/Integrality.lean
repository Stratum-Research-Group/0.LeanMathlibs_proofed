import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IntegralClosureFormula
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DivisibilityBounds
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.Integrality
universe u

section

open AddMonoidAlgebra

section

section

variable {K : Type u} [Field K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.monomialInverse_sq (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c ^ 2) (2 • n) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
  rw [single_mul_single, two_nsmul, neg_add, sq, mul_inv]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.single_mul_monomialInverse (c c0 : K) (n n0 : Fin r → ℤ) :
    (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c0 n0 = single (n - n0) (c * c0⁻¹) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
  rw [single_mul_single, sub_eq_add_neg]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.single_mul_monomialInverse_self {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.single_mul_monomialInverse, sub_self, mul_inv_cancel₀ hc]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.prod_zpow_add_mul_neg_mul_neg (τ : Fin r → K) (hτ : ∀ D, τ D ≠ 0) (wa wb : Fin r → ℤ) :
    (∏ D, τ D ^ (wa D + wb D)) * (∏ D, τ D ^ (-(wa D))) * (∏ D, τ D ^ (-(wb D))) = 1 := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun D _ => ?_
  rw [← zpow_add₀ (hτ D), ← zpow_add₀ (hτ D)]
  have : wa D + wb D + -wa D + -wb D = 0 := by ring
  rw [this, zpow_zero]

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.square_mem_of_term (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    (wa wb : Fin r → ℤ) (ca cb σ : FractionRing A) (hσ : single (-(wa + wb)) σ ∈ S) :
    ∃ e ∈ C3, (σ * (ca * cb)) ^ 2 = e * ((ca ^ 2 * ∏ D, τ D ^ (-(wa D))) * (cb ^ 2 * ∏ D, τ D ^ (-(wb D)))) := by
  classical
  set n : Fin r → ℤ := -(wa + wb) with hn
  have htp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n ∈ S := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked hτ S (fun _ => True) (fun D _ => hτS D) n (fun D h => absurd trivial h)
  set e : FractionRing A := σ ^ 2 * ∏ D, τ D ^ (wa D + wb D) with he
  have hsingle : (single 0 e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single n σ * single n σ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
    rw [single_mul_single, single_mul_single]
    congr 1
    · rw [hn]; abel
    · rw [he, sq]
      congr 1
      refine Finset.prod_congr rfl fun D _ => ?_
      rw [hn]; simp
  have hmem : (single 0 e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
    refine Algebra.mem_inf.2 ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
    rw [hsingle]
    exact S.mul_mem (S.mul_mem hσ hσ) htp
  rw [← hC3] at hmem
  obtain ⟨e', he'C, he'⟩ := hmem
  have hee : e' = e := single_right_inj.1 he'
  refine ⟨e, hee ▸ he'C, ?_⟩
  have hc := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.prod_zpow_add_mul_neg_mul_neg τ hτ wa wb
  rw [he]
  calc (σ * (ca * cb)) ^ 2 = σ ^ 2 * ca ^ 2 * cb ^ 2 *
        ((∏ D, τ D ^ (wa D + wb D)) * (∏ D, τ D ^ (-(wa D))) * (∏ D, τ D ^ (-(wb D)))) := by
          rw [hc]; ring
    _ = σ ^ 2 * (∏ D, τ D ^ (wa D + wb D)) *
        (ca ^ 2 * (∏ D, τ D ^ (-(wa D))) * (cb ^ 2 * ∏ D, τ D ^ (-(wb D)))) := by ring

end

end

section

section

variable {K : Type u} [Field K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue (τ : Fin r → K) (c : K) (w : Fin r → ℤ) : K := c ^ 2 * ∏ D : Fin r, τ D ^ (-(w D))

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) : Fin m → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := fun a => single (w a) (c a)

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Set.image2 (· * ·) (Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c)) (Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.isIntegral_of_mem {R0 B : Type u} [CommRing R0] [CommRing B] [Algebra R0 B] {T : Subalgebra R0 B} {y : B}
    (hy : y ∈ T) : IsIntegral T y :=
  isIntegral_algebraMap (R := T) (x := (⟨y, hy⟩ : T))

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.term_mem_span_squares (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S) (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → FractionRing A) (g : FractionRing A) (a b : Fin m)
    (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hs : s ∈ S) :
    ∃ e ∈ C3, ((s * (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c a * _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c b)).coeff 0 * g⁻¹) ^ 2 =
      e * (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a) * g⁻¹) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c b) (w b) * g⁻¹) := by
  have hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c a * _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c b = single (w a + w b) (c a * c b) := by
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial; exact single_mul_single _ _ _ _
  rw [hx, coeff_mul_single_apply, zero_add]
  have hσ : single (-(w a + w b)) (s.coeff (-(w a + w b))) ∈ S := hS s hs _
  obtain ⟨e, heC, heq⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.square_mem_of_term S C3 hC3 τ hτ hτS (w a) (w b) (c a) (c b) _ hσ
  refine ⟨e, heC, ?_⟩
  rw [mul_pow, heq]
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue
  ring

variable (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S) (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → FractionRing A)

include hS hC3 hτ hτS in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.coeff_isIntegral (g : FractionRing A) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hf : f ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c)) :
    ∀ s ∈ S, IsIntegral (Algebra.adjoin A ((C3 : Set (FractionRing A)) ∪
      (fun n => n * g⁻¹) '' Set.range (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a)))) ((s * f).coeff 0 * g⁻¹) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := hx
    intro s hs
    obtain ⟨e, heC, heq⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.term_mem_span_squares S hS C3 hC3 τ hτ hτS w c g a b s hs
    refine IsIntegral.of_pow two_pos ?_
    rw [heq]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.isIntegral_of_mem (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl heC)) ?_) ?_)
    · exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨b, rfl⟩, rfl⟩)
  | zero =>
    intro s _
    rw [mul_zero]
    simpa using isIntegral_zero
  | add x y _ _ hx hy =>
    intro s hs
    rw [mul_add, coeff_add, Finsupp.add_apply, add_mul]
    exact (hx s hs).add (hy s hs)
  | smul t x _ hx =>
    intro s hs
    show IsIntegral _ ((s * ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * x)).coeff 0 * g⁻¹)
    rw [← mul_assoc]
    exact hx (s * t) (S.mul_mem hs t.2)

end

end

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.isIntegral_mono {R0 B : Type u} [CommRing R0] [CommRing B] [Algebra R0 B] {T₁ T₂ : Subalgebra R0 B} (h : T₁ ≤ T₂)
    {x : B} (hx : IsIntegral T₁ x) : IsIntegral T₂ x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h : T₁ →+* T₂) (RingHom.id B) (RingHom.ext fun _ => rfl)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNorm_mul_monomialInverse {K : Type u} [Field K] (τ : Fin r → K) (c x : K) (w : Fin r → ℤ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse x 0 = single 0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ c w * x⁻¹) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue
  rw [neg_zero, single_mul_single, add_zero]

variable (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S) (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → FractionRing A)

include hS hC3 hτ hτS in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.normalizedBlowup_squares_eq (L : List (FractionRing A)) (hL1 : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a) ∈ L)
    (hL2 : ∀ z ∈ L, single 0 z ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c)) (g : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) (Set.range fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a)) g =
      _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g := by
  apply le_antisymm
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral hx)
      (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem hx) ?_
    rintro _ ⟨a, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra (hL1 a)
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral hx)
      (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem hx) ?_
    intro z hz
    have hi := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.coeff_isIntegral S hS C3 hC3 τ hτ hτS w c g (hL2 z hz) 1 S.one_mem
    rw [one_mul] at hi
    have e : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff 0 = z := by simp
    rw [e] at hi
    have hle : Algebra.adjoin A ((C3 : Set (FractionRing A)) ∪
        (fun n => n * g⁻¹) '' Set.range (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a))) ≤
        _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) (Set.range fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a)) g := by
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem hx) ?_)
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra ⟨a, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.isIntegral_mono hle hi)

include hS hC3 hτ hτS in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.degree_zero_part_chart_of_squares (hk : ∀ c : k, algebraMap k (FractionRing A) c ∈ C3) (hc : ∀ a, c a ≠ 0)
    (hxS : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c a ∈ S) (L : List (FractionRing A)) (hL1 : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a) ∈ L)
    (hL2 : ∀ z ∈ L, single 0 z ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c)) (a0 : Fin m) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c) (c a0 ^ 2) (2 • w a0)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a0) (w a0)) :
        Set (FractionRing A)) := by
  classical
  set cc : Fin (m + 1) → FractionRing A := Fin.cons (c a0) c with hccd
  set wt : Fin (m + 1) → Fin r → ℤ := Fin.cons (w a0) w with hwtd
  have hcc : ∀ i, cc i ≠ 0 := by
    intro i
    induction i using Fin.cases with
    | zero => simpa [hccd] using hc a0
    | succ a => simpa [hccd] using hc a
  have hgR : ∀ i, single (wt i) (cc i) ∈ S := by
    intro i
    induction i using Fin.cases with
    | zero => simp only [hccd, hwtd, Fin.cons_zero]; exact hxS a0
    | succ a => simp only [hccd, hwtd, Fin.cons_succ]; exact hxS a
  have hadj : Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
      (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0 ^ 2) (2 • w a0)) '' _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c) =
      Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
        Set.range (fun i => single (wt i) (cc i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cc 0) (wt 0))) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
      rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, rfl⟩
      have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c a * _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c b * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0 ^ 2) (2 • w a0) =
          (single (wt a.succ) (cc a.succ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cc 0) (wt 0)) *
            (single (wt b.succ) (cc b.succ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cc 0) (wt 0)) := by
        simp only [hccd, hwtd, Fin.cons_succ, Fin.cons_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial]
        rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.monomialInverse_sq]
        ring
      show _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c a * _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c b * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0 ^ 2) (2 • w a0) ∈ _
      rw [e]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
        (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
      rintro _ ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero =>
        simp only [hccd, hwtd, Fin.cons_zero]
        rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.single_mul_monomialInverse_self (hc a0)]
        exact Subalgebra.one_mem _
      | succ a =>
        simp only [hccd, hwtd, Fin.cons_succ, Fin.cons_zero]
        have e : (single (w a) (c a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0) (w a0) =
            _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c a * _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial w c a0 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0 ^ 2) (2 • w a0) := by
          rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.monomialInverse_sq]
          simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomial]
          rw [show (single (w a) (c a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single (w a0) (c a0) *
              (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0) (w a0) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0) (w a0)) =
              single (w a) (c a) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0) (w a0) * (single (w a0) (c a0) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0) (w a0)) by ring,
            _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.single_mul_monomialInverse_self (hc a0), mul_one]
        rw [e]
        exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨a0, rfl⟩, rfl⟩, rfl⟩)
  have hN : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c) (c a0 ^ 2) (2 • w a0) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
      Set.range (fun i => single (wt i) (cc i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cc 0) (wt 0)))) := by
    exact (rfl : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c) (c a0 ^ 2) (2 • w a0) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
      (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c a0 ^ 2) (2 • w a0)) '' _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c))).trans (congrArg _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent hadj)
  have hq := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZero_integralClosure_blowup_eq_masked k (FractionRing A) r S τ hS hτ (fun D => Or.inl (hτS D)) m cc wt hcc hgR
  have hset : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ Set.range (fun i =>
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (cc i) (wt i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((cc 0) ^ 2 * ∏ D : Fin r, τ D ^ (-(wt 0 D))) 0)) =
      (fun x => single 0 x) '' ((C3 : Set (FractionRing A)) ∪
        (fun y => y * (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a0) (w a0))⁻¹) '' Set.range (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a))) := by
    rw [Set.image_union, hC3]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero =>
        refine ⟨_, ⟨_, ⟨a0, rfl⟩, rfl⟩, ?_⟩
        simp only [hccd, hwtd, Fin.cons_zero]
        rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNorm_mul_monomialInverse]
        rfl
      | succ a =>
        refine ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ?_⟩
        simp only [hccd, hwtd, Fin.cons_zero, Fin.cons_succ]
        rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNorm_mul_monomialInverse]
        rfl
    · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
      refine ⟨a.succ, ?_⟩
      simp only [hccd, hwtd, Fin.cons_zero, Fin.cons_succ]
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNorm_mul_monomialInverse]
      rfl
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.image_normalizedBlowup_eq_degreeZeroPart_of_mem k A r C3 (Set.range fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a0) (w a0)) hk
  rw [hN, hq, hset, ← ht, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.normalizedBlowup_squares_eq S hS C3 hC3 τ hτ hτS w c L hL1 hL2]

end

end

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

variable (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S) (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → FractionRing A)

include hS hC3 hτ hτS in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.span_squares_eq_top_of_mem (L : List (FractionRing A)) (hL1 : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a) ∈ L)
    (hL2 : ∀ z ∈ L, single 0 z ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c)) (g : FractionRing A) (hgL : g ∈ L) (hg : g ≠ 0) :
    (1 : FractionRing A) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g)
      (Set.range fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a) * g⁻¹) := by
  set N := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g with hNd
  have hT0N : Algebra.adjoin A ((C3 : Set (FractionRing A)) ∪
      (fun n => n * g⁻¹) '' Set.range (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a))) ≤ N := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem hx) ?_)
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra (hL1 a)
  have hmemN : ∀ f (hf : f ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c)) (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hs : s ∈ S),
      (s * f).coeff 0 * g⁻¹ ∈ N := fun f hf s hs =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.isIntegral_mono hT0N (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.coeff_isIntegral S hS C3 hC3 τ hτ hτS w c g hf s hs))
  have hsqN : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a) * g⁻¹ ∈ N := fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra (hL1 a)
  set I : Ideal N := Ideal.span {y : N | ∃ a, (y : FractionRing A) = _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a) * g⁻¹} with hId
  have hrad : ∀ f (hf : f ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareMonomialSet w c)) (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hs : s ∈ S),
      (⟨_, hmemN f hf s hs⟩ : N) ∈ I.radical := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := hx
      intro s hs
      obtain ⟨e, heC, heq⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.term_mem_span_squares S hS C3 hC3 τ hτ hτS w c g a b s hs
      refine ⟨2, ?_⟩
      have hsq : (⟨_, hmemN _ (Submodule.subset_span ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩) s hs⟩ : N) ^ 2 =
          ⟨e, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem heC⟩ * ⟨_, hsqN a⟩ * ⟨_, hsqN b⟩ := Subtype.ext (by
        simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]
        exact heq)
      rw [hsq]
      exact I.mul_mem_left _ (Ideal.subset_span ⟨b, rfl⟩)
    | zero =>
      intro s hs
      have h0 : (⟨_, hmemN 0 (Submodule.zero_mem _) s hs⟩ : N) = 0 := Subtype.ext (by simp)
      rw [h0]
      exact Ideal.zero_mem _
    | add x y hx' hy' hx hy =>
      intro s hs
      have h0 : (⟨_, hmemN (x + y) (Submodule.add_mem _ hx' hy') s hs⟩ : N) =
          ⟨_, hmemN x hx' s hs⟩ + ⟨_, hmemN y hy' s hs⟩ := Subtype.ext (by
        simp only [AddMemClass.coe_add]
        rw [mul_add, coeff_add, Finsupp.add_apply, add_mul])
      rw [h0]
      exact Ideal.add_mem _ (hx s hs) (hy s hs)
    | smul t x hx' hx =>
      intro s hs
      have h0 : (⟨_, hmemN (t • x) (Submodule.smul_mem _ t hx') s hs⟩ : N) =
          ⟨_, hmemN x hx' (s * t) (S.mul_mem hs t.2)⟩ := Subtype.ext (by
        show (s * ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * x)).coeff 0 * g⁻¹ = _
        rw [← mul_assoc])
      rw [h0]
      exact hx _ (S.mul_mem hs t.2)
  have h1 := hrad _ (hL2 g hgL) 1 S.one_mem
  have hone : (⟨_, hmemN _ (hL2 g hgL) 1 S.one_mem⟩ : N) = 1 := Subtype.ext (by
    show ((1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single 0 g).coeff 0 * g⁻¹ = 1
    rw [one_mul]
    simp [hg])
  rw [hone] at h1
  have hI : (1 : N) ∈ I := by
    obtain ⟨n, hn⟩ := h1
    simpa using hn
  have key : ∀ y ∈ I, (y : FractionRing A) ∈ Submodule.span N (Set.range fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.squareNormValue τ (c a) (w a) * g⁻¹) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha⟩ := hx
      rw [ha]
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [AddMemClass.coe_add]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      show ((t * x : N) : FractionRing A) ∈ _
      rw [MulMemClass.coe_mul]
      exact Submodule.smul_mem _ t hx
  simpa using key 1 hI

omit [Algebra k (FractionRing A)] in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.localization_le (C3 : Subalgebra A (FractionRing A)) (L : List (FractionRing A)) (g g' : FractionRing A)
    (hg : g ∈ L) (hg0 : g ≠ 0) (hg0' : g' ≠ 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g) (g' * g⁻¹) ≤
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g') (g * g'⁻¹) := by
  have hT : ∀ y : FractionRing A, IsIntegral (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g') y →
      y ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g' := fun y hy =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral (X := (C3 : Set (FractionRing A))) (G := {z | z ∈ L}) (g := g') hy
  have hf : g * g'⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g' :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra (X := (C3 : Set (FractionRing A))) (G := {z | z ∈ L}) (g := g') hg
  have hf0 : g * g'⁻¹ ≠ 0 := mul_ne_zero hg0 (inv_ne_zero hg0')
  have hle := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g') (g * g'⁻¹)
  have hinv := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} g') (g * g'⁻¹)
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le ?_ ?_
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le
      (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hT hf hf0 x hx)
      (fun x hx => hle (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem hx)) ?_
    intro z hz
    have e : z * g⁻¹ = z * g'⁻¹ * (g * g'⁻¹)⁻¹ := by field_simp
    rw [e]
    exact Subalgebra.mul_mem _ (hle (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra hz)) hinv
  · have e : (g' * g⁻¹)⁻¹ = g * g'⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
    rw [e]
    exact hle hf

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.Integrality.Integrality
