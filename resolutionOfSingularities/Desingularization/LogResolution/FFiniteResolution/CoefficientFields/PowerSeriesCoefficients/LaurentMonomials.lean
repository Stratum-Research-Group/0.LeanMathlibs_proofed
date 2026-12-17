import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.CommutativeAlgebra.KrullDimMvPolynomial
import Desingularization.LogResolution.ValuationCharts.TrivialValuationCharts
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.CorankZeroUniformization
open scoped NNReal
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.LaurentMonomials
open Desingularization.LogResolution.LocalMonomialization

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

def toIntExponents {n : ℕ} (γ : Fin n →₀ ℕ) : Fin n → ℤ := fun i => (γ i : ℤ)

theorem eq_of_toIntExponents_eq {n : ℕ} {γ δ : Fin n →₀ ℕ} (h : toIntExponents γ = toIntExponents δ) : γ = δ := by
  ext i; have := congrFun h i; simp only [toIntExponents] at this; exact_mod_cast this

theorem aeval_monomial_eq_laurentMonomial {n : ℕ} (x : Fin n → K) (γ : Fin n →₀ ℕ) (c : k) :
    MvPolynomial.aeval x (MvPolynomial.monomial γ c) = algebraMap k K c * laurentMonomial x (toIntExponents γ) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [laurentMonomial, toIntExponents]

theorem laurentMonomial_ne_zero {n : ℕ} {x : Fin n → K} (hx : ∀ i, x i ≠ 0) (a : Fin n → ℤ) : laurentMonomial x a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)

theorem valuation_laurentMonomial {n : ℕ} (x : Fin n → K) (a : Fin n → ℤ) : v (laurentMonomial x a) = ∏ i, v (x i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]

theorem laurentMonomial_add {n : ℕ} {x : Fin n → K} (hx : ∀ i, x i ≠ 0) (a b : Fin n → ℤ) :
    laurentMonomial x (a + b) = laurentMonomial x a * laurentMonomial x b := by
  simp only [laurentMonomial, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem laurentMonomial_sub {n : ℕ} {x : Fin n → K} (hx : ∀ i, x i ≠ 0) (a b : Fin n → ℤ) :
    laurentMonomial x (a - b) = laurentMonomial x a / laurentMonomial x b := by
  simp only [laurentMonomial, Pi.sub_apply, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (hx i) _ _

theorem laurentMonomial_zero {n : ℕ} (x : Fin n → K) : laurentMonomial x 0 = 1 := by simp [laurentMonomial]

theorem eq_of_valuation_laurentMonomial_eq {n : ℕ} {x : Fin n → K} (hx : Desingularization.MultiplicativelyIndependentValues v x) {a b : Fin n → ℤ}
    (h : v (laurentMonomial x a) = v (laurentMonomial x b)) : a = b := by
  have hb : v (laurentMonomial x b) ≠ 0 := by simpa using laurentMonomial_ne_zero hx.1 b
  have h1 : v (laurentMonomial x (a - b)) = 1 := by
    rw [laurentMonomial_sub hx.1, map_div₀, h, div_self hb]
  rw [valuation_laurentMonomial] at h1
  exact sub_eq_zero.1 (hx.2 _ h1)

theorem aeval_eq_sum_laurentMonomial {n : ℕ} (x : Fin n → K) (P : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval x P = ∑ γ ∈ P.support, algebraMap k K (P.coeff γ) * laurentMonomial x (toIntExponents γ) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun γ _ => aeval_monomial_eq_laurentMonomial x γ _

theorem exists_mem_support_valuation_laurentMonomial_lt {n : ℕ} {x : Fin n → K} (hx : Desingularization.MultiplicativelyIndependentValues v x) {P : MvPolynomial (Fin n) k} (hP : P ≠ 0) :
    ∃ α ∈ P.support, ∀ γ ∈ P.support, γ ≠ α → v (laurentMonomial x (toIntExponents γ)) < v (laurentMonomial x (toIntExponents α)) := by
  obtain ⟨α, hα, hmax⟩ := P.support.exists_max_image (fun γ => v (laurentMonomial x (toIntExponents γ)))
    (Finset.nonempty_iff_ne_empty.2 fun h => hP (MvPolynomial.support_eq_empty.1 h))
  refine ⟨α, hα, fun γ hγ hne => lt_of_le_of_ne (hmax γ hγ) fun h => hne (eq_of_toIntExponents_eq (eq_of_valuation_laurentMonomial_eq hx h))⟩

theorem valuation_coeff_mul_laurentMonomial (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) {n : ℕ} (x : Fin n → K)
    {P : MvPolynomial (Fin n) k} {γ : Fin n →₀ ℕ} (hγ : γ ∈ P.support) :
    v (algebraMap k K (P.coeff γ) * laurentMonomial x (toIntExponents γ)) = v (laurentMonomial x (toIntExponents γ)) := by
  rw [map_mul, hk _ (MvPolynomial.mem_support_iff.1 hγ), one_mul]

theorem valuation_aeval_eq_laurentMonomial_of_dominant (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) {n : ℕ} {x : Fin n → K}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) {P : MvPolynomial (Fin n) k} {α : Fin n →₀ ℕ} (hα : α ∈ P.support)
    (hd : ∀ γ ∈ P.support, γ ≠ α → v (laurentMonomial x (toIntExponents γ)) < v (laurentMonomial x (toIntExponents α))) :
    v (MvPolynomial.aeval x P - algebraMap k K (P.coeff α) * laurentMonomial x (toIntExponents α)) < v (laurentMonomial x (toIntExponents α)) ∧
      v (MvPolynomial.aeval x P) = v (laurentMonomial x (toIntExponents α)) := by
  have h0 : v (laurentMonomial x (toIntExponents α)) ≠ 0 := by simpa using laurentMonomial_ne_zero hx.1 (toIntExponents α)
  have hs : MvPolynomial.aeval x P - algebraMap k K (P.coeff α) * laurentMonomial x (toIntExponents α) =
      ∑ γ ∈ P.support.erase α, algebraMap k K (P.coeff γ) * laurentMonomial x (toIntExponents γ) := by
    rw [aeval_eq_sum_laurentMonomial, ← Finset.add_sum_erase _ _ hα, add_sub_cancel_left]
  have hlt : v (MvPolynomial.aeval x P - algebraMap k K (P.coeff α) * laurentMonomial x (toIntExponents α)) <
      v (laurentMonomial x (toIntExponents α)) := by
    rw [hs]
    refine Valuation.map_sum_lt _ h0 fun γ hγ => ?_
    rw [valuation_coeff_mul_laurentMonomial hk x (Finset.mem_of_mem_erase hγ)]
    exact hd γ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ)
  refine ⟨hlt, ?_⟩
  have e : MvPolynomial.aeval x P = algebraMap k K (P.coeff α) * laurentMonomial x (toIntExponents α) +
      (MvPolynomial.aeval x P - algebraMap k K (P.coeff α) * laurentMonomial x (toIntExponents α)) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, valuation_coeff_mul_laurentMonomial hk x hα]
  rwa [valuation_coeff_mul_laurentMonomial hk x hα]

theorem aeval_eq_coeff_mul_laurentMonomial_mul {n : ℕ} {x : Fin n → K} (hx : ∀ i, x i ≠ 0) {P : MvPolynomial (Fin n) k} {α : Fin n →₀ ℕ}
    (hα : α ∈ P.support) :
    MvPolynomial.aeval x P = algebraMap k K (P.coeff α) * laurentMonomial x (toIntExponents α) *
      (1 + ∑ γ ∈ P.support.erase α, algebraMap k K (P.coeff γ / P.coeff α) * laurentMonomial x (toIntExponents γ - toIntExponents α)) := by
  have hc : algebraMap k K (P.coeff α) ≠ 0 :=
    (map_ne_zero _).2 (MvPolynomial.mem_support_iff.1 hα)
  have hm := laurentMonomial_ne_zero hx (toIntExponents α)
  rw [aeval_eq_sum_laurentMonomial, ← Finset.add_sum_erase _ _ hα, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [laurentMonomial_sub hx, map_div₀]
  field_simp

theorem apply_mem_centerSubalgebra_adjoin_range {r : ℕ} (y : Fin r → K) (j : Fin r) : y j ∈ centerSubalgebra v (Algebra.adjoin k (Set.range y)) :=
  le_centerSubalgebra (w := v) _ (Algebra.subset_adjoin ⟨j, rfl⟩)

theorem ker_constantCoeff_eq_span_X (r : ℕ) :
    RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin r)) =
      Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) k)) := by
  ext G
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image, RingHom.mem_ker]
  constructor
  · intro h m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hm
      exact hm h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
    exact ⟨i, Set.mem_univ _, by simpa using hi⟩
  · intro h
    rw [MvPolynomial.constantCoeff_eq]
    by_contra hc
    obtain ⟨i, -, hi⟩ := h 0 (MvPolynomial.mem_support_iff.2 hc)
    exact hi rfl

theorem aeval_mem_adjoin_range {r : ℕ} (y : Fin r → K) (G : MvPolynomial (Fin r) k) :
    MvPolynomial.aeval y G ∈ Algebra.adjoin k (Set.range y) := by
  rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩

theorem valuation_aeval_le_one {r : ℕ} (y : Fin r → K) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hy1 : ∀ j, v (y j) < 1) (G : MvPolynomial (Fin r) k) : v (MvPolynomial.aeval y G) ≤ 1 :=
  AdjoinFractions.valuation_le_one_of_mem_adjoin hk (by rintro _ ⟨j, rfl⟩; exact (hy1 j).le) _ (aeval_mem_adjoin_range y G)

theorem valuation_aeval_lt_one_of_constantCoeff_eq_zero {r : ℕ} (y : Fin r → K) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hy1 : ∀ j, v (y j) < 1) (G : MvPolynomial (Fin r) k) (hG : MvPolynomial.constantCoeff G = 0) :
    v (MvPolynomial.aeval y G) < 1 := by
  have hG' : G ∈ Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) k)) := by
    rw [← ker_constantCoeff_eq_span_X]; exact hG
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin r) k)).1 hG'
  rw [map_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [smul_eq_mul, map_mul, MvPolynomial.aeval_X, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right (valuation_aeval_le_one y hk hy1 _) zero_le (hy1 i)

theorem valuation_aeval_eq_one_of_constantCoeff_ne_zero {r : ℕ} (y : Fin r → K) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hy1 : ∀ j, v (y j) < 1) (G : MvPolynomial (Fin r) k) (hG : MvPolynomial.constantCoeff G ≠ 0) :
    v (MvPolynomial.aeval y G) = 1 := by
  have e : G = MvPolynomial.C (MvPolynomial.constantCoeff G) + (G - MvPolynomial.C (MvPolynomial.constantCoeff G)) := by
    ring
  have h0 : MvPolynomial.constantCoeff (G - MvPolynomial.C (MvPolynomial.constantCoeff G)) = 0 := by simp
  rw [e, map_add, MvPolynomial.aeval_C, Valuation.map_add_eq_of_lt_left, hk _ hG]
  rw [hk _ hG]; exact valuation_aeval_lt_one_of_constantCoeff_eq_zero y hk hy1 _ h0

theorem exists_isRegularLocalRing_centerSubalgebra_adjoin {r : ℕ} (y : Fin r → K) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hy1 : ∀ j, v (y j) < 1) (hyi : AlgebraicIndependent k y) :
    ∃ _ : IsRegularLocalRing (centerSubalgebra v (Algebra.adjoin k (Set.range y))),
      Algebra.EssFiniteType k (centerSubalgebra v (Algebra.adjoin k (Set.range y))) ∧
      (∀ f : centerSubalgebra v (Algebra.adjoin k (Set.range y)), v f ≤ 1) ∧
      (∀ f : centerSubalgebra v (Algebra.adjoin k (Set.range y)), f ∈ IsLocalRing.maximalIdeal _ ↔ v f < 1) ∧
      Ideal.span (Set.range fun j => (⟨y j, apply_mem_centerSubalgebra_adjoin_range y j⟩ : centerSubalgebra v (Algebra.adjoin k (Set.range y)))) =
        IsLocalRing.maximalIdeal _ ∧
      ringKrullDim (centerSubalgebra v (Algebra.adjoin k (Set.range y))) = r := by
  set B := Algebra.adjoin k (Set.range y) with hB
  set R := centerSubalgebra v B
  have hinj : Function.Injective (MvPolynomial.aeval (R := k) y) :=
    (algebraicIndependent_iff_injective_aeval).1 hyi
  let phi : MvPolynomial (Fin r) k →ₐ[k] R :=
    (MvPolynomial.aeval y).codRestrict R (fun G => le_centerSubalgebra (w := v) _ (aeval_mem_adjoin_range y G))
  have hphi : ∀ G, ((phi G : R) : K) = MvPolynomial.aeval y G := fun _ => rfl
  let P0 : Ideal (MvPolynomial (Fin r) k) := RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin r))
  haveI hP0m : P0.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C _ _⟩)
  haveI hP0p : P0.IsPrime := hP0m.isPrime
  have hRle : ∀ f : R, v f ≤ 1 := fun f =>
    centerSubalgebra_le_one (AdjoinFractions.valuation_le_one_of_mem_adjoin hk (by rintro _ ⟨j, rfl⟩; exact (hy1 j).le)) _ f.2
  have hunit1 : ∀ f : R, v f = 1 → IsUnit f := by
    intro f hf
    have hf0 : (f : K) ≠ 0 := by intro h; rw [h, map_zero] at hf; exact zero_ne_one hf
    refine isUnit_iff_exists_inv.2 ⟨⟨(f : K)⁻¹, inv_mem_centerSubalgebra f.2 hf⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hf0]
  have hmax : ∀ [IsLocalRing R], ∀ f : R, f ∈ IsLocalRing.maximalIdeal R ↔ v f < 1 := by
    intro _ f
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h; exact lt_of_le_of_ne (hRle f) fun h1 => h (hunit1 f h1)
    · rintro h ⟨u, hu⟩
      have h1 : v ((u : R) : K) * v (((u⁻¹ : Rˣ) : R) : K) = 1 := by
        rw [← map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, map_one]
      rw [hu] at h1
      have h2 := hRle ((u⁻¹ : Rˣ) : R)
      have : v (f : K) * v (((u⁻¹ : Rˣ) : R) : K) < 1 :=
        mul_lt_one_of_nonneg_of_lt_one_left zero_le h h2
      exact this.ne h1
  letI : Algebra (MvPolynomial (Fin r) k) R := phi.toRingHom.toAlgebra
  have halg : ∀ G, algebraMap (MvPolynomial (Fin r) k) R G = phi G := fun _ => rfl
  haveI : IsScalarTower k (MvPolynomial (Fin r) k) R :=
    IsScalarTower.of_algebraMap_eq (fun c => by rw [halg]; exact (phi.commutes c).symm)
  haveI hloc : IsLocalization.AtPrime R P0 := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨G, hG⟩
      refine hunit1 _ ?_
      rw [halg, hphi]
      exact valuation_aeval_eq_one_of_constantCoeff_ne_zero y hk hy1 G (fun h => hG h)
    · rintro ⟨f, g, hg, h, hh, h1, rfl⟩
      rw [hB, Algebra.adjoin_range_eq_range_aeval] at hg hh
      obtain ⟨Gg, rfl⟩ := hg
      obtain ⟨Gh, rfl⟩ := hh
      have hGh : Gh ∈ P0.primeCompl := by
        intro hc
        have := valuation_aeval_lt_one_of_constantCoeff_eq_zero y hk hy1 Gh hc
        exact (ne_of_lt this) h1
      have h0 : (MvPolynomial.aeval y Gh : K) ≠ 0 := by
        intro h; erw [h, map_zero] at h1; exact zero_ne_one h1
      refine ⟨(Gg, ⟨Gh, hGh⟩), Subtype.ext ?_⟩
      simp only [Subalgebra.coe_mul, halg, hphi]
      erw [div_mul_cancel₀ _ h0]
      rfl
    · intro a b h
      refine ⟨1, ?_⟩
      have : a = b := hinj (by rw [halg, halg] at h; exact congrArg Subtype.val h)
      rw [this]
  haveI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P0
  have hreg : IsRegularLocalRing R :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv P0.primeCompl (Localization.AtPrime P0) R).toRingEquiv
  refine ⟨hreg, ?_, hRle, ?_, ?_, ?_⟩
  · haveI : Algebra.EssFiniteType (MvPolynomial (Fin r) k) R :=
      Algebra.EssFiniteType.of_isLocalization R P0.primeCompl
    exact Algebra.EssFiniteType.comp k (MvPolynomial (Fin r) k) R
  · exact hmax
  · have hP0 : P0 = Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) k)) := ker_constantCoeff_eq_span_X r
    have hf : ((algebraMap (MvPolynomial (Fin r) k) R) ∘ MvPolynomial.X) = fun j => (⟨y j, apply_mem_centerSubalgebra_adjoin_range y j⟩ : R) :=
      funext fun j => Subtype.ext (by simp only [Function.comp_apply, halg, hphi, MvPolynomial.aeval_X])
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P0 R, hP0, Ideal.map_span, ← Set.range_comp, hf]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height P0 R, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.height_eq_of_isMaximal_mvPolynomial k r P0]
    rfl

theorem laurentMonomial_zsmul {n : ℕ} (x : Fin n → K) (c : ℤ) (a : Fin n → ℤ) : laurentMonomial x (c • a) = laurentMonomial x a ^ c := by
  simp only [laurentMonomial, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul]

theorem laurentMonomial_sum {n : ℕ} {x : Fin n → K} (hx : ∀ i, x i ≠ 0) {ι : Type} (s : Finset ι) (f : ι → Fin n → ℤ) :
    laurentMonomial x (∑ i ∈ s, f i) = ∏ i ∈ s, laurentMonomial x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add hx, ih]

private theorem ne_zero_of_aeval_ne_zero {n : ℕ} {x : Fin n → K} {P : MvPolynomial (Fin n) k}
    (h : MvPolynomial.aeval x P ≠ 0) : P ≠ 0 := by
  rintro rfl; simp at h

theorem exists_valuation_eq_laurentMonomial (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) {r : ℕ} {x : Fin r → K}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hgen : ∀ f : K, ∃ P Q : MvPolynomial (Fin r) k,
      MvPolynomial.aeval x Q ≠ 0 ∧ f = MvPolynomial.aeval x P / MvPolynomial.aeval x Q)
    {f : K} (hf : f ≠ 0) : ∃ e : Fin r → ℤ, v f = v (laurentMonomial x e) := by
  obtain ⟨P, Q, hQ, rfl⟩ := hgen f
  have hP : MvPolynomial.aeval x P ≠ 0 := by
    intro h; rw [h, zero_div] at hf; exact hf rfl
  obtain ⟨α, hα, hdα⟩ := exists_mem_support_valuation_laurentMonomial_lt hx (ne_zero_of_aeval_ne_zero hP)
  obtain ⟨β, hβ, hdβ⟩ := exists_mem_support_valuation_laurentMonomial_lt hx (ne_zero_of_aeval_ne_zero hQ)
  refine ⟨toIntExponents α - toIntExponents β, ?_⟩
  rw [map_div₀, (valuation_aeval_eq_laurentMonomial_of_dominant hk hx hα hdα).2, (valuation_aeval_eq_laurentMonomial_of_dominant hk hx hβ hdβ).2, laurentMonomial_sub hx.1, map_div₀]

theorem rationalRank_eq (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) {r : ℕ} {x : Fin r → K}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hgen : ∀ f : K, ∃ P Q : MvPolynomial (Fin r) k,
      MvPolynomial.aeval x Q ≠ 0 ∧ f = MvPolynomial.aeval x P / MvPolynomial.aeval x Q) :
    Desingularization.rationalRank v = r := by
  unfold Desingularization.rationalRank
  refine IsGreatest.csSup_eq ⟨⟨x, hx⟩, ?_⟩
  rintro m ⟨z, hz⟩
  by_contra hlt
  push Not at hlt
  choose e he using fun i => exists_valuation_eq_laurentMonomial hk hx hgen (hz.1 i)
  have hnli : ¬ LinearIndependent ℤ e := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have h1 : ∏ i, v (z i) ^ g i = 1 := by
    have : ∏ i, v (z i) ^ g i = v (laurentMonomial x (∑ i, g i • e i)) := by
      rw [laurentMonomial_sum hx.1, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [he i, laurentMonomial_zsmul, map_zpow₀]
    rw [this, hg, laurentMonomial_zero, map_one]
  exact hi (congrFun (hz.2 g h1) i)

theorem residueTrdeg_eq_zero (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) {r : ℕ} {x : Fin r → K}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hgen : ∀ f : K, ∃ P Q : MvPolynomial (Fin r) k,
      MvPolynomial.aeval x Q ≠ 0 ∧ f = MvPolynomial.aeval x P / MvPolynomial.aeval x Q) :
    Desingularization.residueTrdeg k v = 0 := by
  unfold Desingularization.residueTrdeg
  refine Nat.le_zero.1 (csSup_le' ?_)
  rintro m ⟨W, hW⟩
  by_contra hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by simpa using hm)
  set i0 : Fin m := ⟨0, hm'⟩
  by_cases h1 : v (W i0) = 1
  · have hW0 : W i0 ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
    obtain ⟨P, Q, hQ, hPQ⟩ := hgen (W i0)
    have hP : MvPolynomial.aeval x P ≠ 0 := by
      intro h; rw [h, zero_div] at hPQ; exact hW0 hPQ
    obtain ⟨α, hα, hdα⟩ := exists_mem_support_valuation_laurentMonomial_lt hx (ne_zero_of_aeval_ne_zero hP)
    obtain ⟨β, hβ, hdβ⟩ := exists_mem_support_valuation_laurentMonomial_lt hx (ne_zero_of_aeval_ne_zero hQ)
    have dP := valuation_aeval_eq_laurentMonomial_of_dominant hk hx hα hdα
    have dQ := valuation_aeval_eq_laurentMonomial_of_dominant hk hx hβ hdβ
    have hvQ : v (MvPolynomial.aeval x Q) ≠ 0 := by simpa using hQ
    have hαβ : α = β := by
      refine eq_of_toIntExponents_eq (eq_of_valuation_laurentMonomial_eq hx ?_)
      rw [← dP.2, ← dQ.2]
      have := h1; rw [hPQ, map_div₀] at this
      exact (div_eq_one_iff_eq hvQ).1 this
    subst hαβ
    have hcQ : Q.coeff α ≠ 0 := MvPolynomial.mem_support_iff.1 hβ
    set c : k := P.coeff α / Q.coeff α
    have hc0 : c ≠ 0 := div_ne_zero (MvPolynomial.mem_support_iff.1 hα) hcQ
    set m0 := laurentMonomial x (toIntExponents α)
    have hm0 : v m0 ≠ 0 := by simpa using laurentMonomial_ne_zero hx.1 (toIntExponents α)
    have hkey : MvPolynomial.aeval x P - algebraMap k K c * MvPolynomial.aeval x Q =
        (MvPolynomial.aeval x P - algebraMap k K (P.coeff α) * m0) -
          algebraMap k K c * (MvPolynomial.aeval x Q - algebraMap k K (Q.coeff α) * m0) := by
      have : algebraMap k K c * algebraMap k K (Q.coeff α) = algebraMap k K (P.coeff α) := by
        rw [← map_mul]; congr 1; simp only [c]; field_simp
      rw [mul_sub, ← mul_assoc, this]; ring
    have hlt : v (MvPolynomial.aeval x P - algebraMap k K c * MvPolynomial.aeval x Q) < v m0 := by
      rw [hkey]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt dP.1 ?_)
      rw [map_mul, hk c hc0, one_mul]; exact dQ.1
    have hlt1 : v (W i0 - algebraMap k K c) < 1 := by
      have e : W i0 - algebraMap k K c =
          (MvPolynomial.aeval x P - algebraMap k K c * MvPolynomial.aeval x Q) / MvPolynomial.aeval x Q := by
        rw [hPQ]; field_simp
      rw [e, map_div₀, dQ.2]
      exact (div_lt_one (pos_iff_ne_zero.2 hm0)).2 hlt
    have hne : (MvPolynomial.X i0 - MvPolynomial.C c : MvPolynomial (Fin m) k) ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.coeff (Finsupp.single i0 1)) h
      have hs : (0 : Fin m →₀ ℕ) ≠ Finsupp.single i0 1 := fun h => one_ne_zero (Finsupp.single_eq_zero.1 h.symm)
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hs] at this
    have := hW _ hne
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at this
    rw [this] at hlt1; exact lt_irrefl _ hlt1
  · have := hW (MvPolynomial.X i0) (MvPolynomial.X_ne_zero i0)
    rw [MvPolynomial.aeval_X] at this
    exact h1 this

theorem exists_isValuationChart_of_isRegularLocalModel {rr : ℕ} {A : Subalgebra k K} {Ψ : Finset K} (R : Subalgebra k K) (z : Fin rr → R)
    (hrr : Desingularization.rationalRank v = rr) (hres : Desingularization.residueTrdeg k v = 0) (hreg : Desingularization.IsRegularLocalModel v R z)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) (hzi : Desingularization.MultiplicativelyIndependentValues v (fun i => (z i : K))) (hA : A ≤ R) (hDen : Desingularization.IsLocalizationOfMonomialQuotientAlgebra v A R z)
    (hΨ : ∀ ψ ∈ Ψ, Desingularization.IsUnitTimesMonomial R z ψ ∧ (v ψ ≤ 1 → ψ ∈ R)) :
    ∃ (R : Subalgebra k K) (x : Fin (Desingularization.rationalRank v) → R),
      Desingularization.IsValuationChart v R x ∧ A ≤ R ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra v A R x ∧ ∀ ψ ∈ Ψ, Desingularization.IsUnitTimesMonomial R x ψ ∧ (v ψ ≤ 1 → ψ ∈ R) := by
  subst hrr
  refine ⟨R, z, ⟨⟨0, Fin.elim0, ?_⟩, hzi, ?_⟩, hA, hDen, hΨ⟩
  · simpa using hreg
  · rw [hres]
    refine ⟨Fin.elim0, fun P hP => ?_⟩
    have hP' : P = MvPolynomial.C (P.coeff 0) := by
      ext m; rw [Subsingleton.elim m 0]; simp
    rw [hP', MvPolynomial.aeval_C]
    exact hk _ fun h0 => hP (by rw [hP', h0, map_zero])

theorem laurentMonomial_mem_adjoin_of_nonneg {n : ℕ} (y : Fin n → K) (e : Fin n → ℤ) (he : ∀ j, 0 ≤ e j) :
    laurentMonomial y e ∈ Algebra.adjoin k (Set.range y) := by
  refine Subalgebra.prod_mem _ fun j _ => ?_
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (he j)
  rw [hm, zpow_natCast]
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _

theorem pow_mul_laurentMonomial_mem {n : ℕ} {x : Fin n → K} (A : Subalgebra k K) {D : K} (h1 : ∀ i, D * x i ∈ A) (h2 : ∀ i, D * (x i)⁻¹ ∈ A) (e : Fin n → ℤ) :
    D ^ (∑ i, (e i).natAbs) * laurentMonomial x e ∈ A := by
  rw [← Finset.prod_pow_eq_pow_sum, laurentMonomial, ← Finset.prod_mul_distrib]
  refine Subalgebra.prod_mem _ fun i _ => ?_
  rcases Int.natAbs_eq (e i) with h | h
  · have e1 : x i ^ e i = x i ^ (e i).natAbs := by
      rw [← zpow_natCast]; exact congrArg (x i ^ ·) h
    rw [e1, ← mul_pow]; exact Subalgebra.pow_mem _ (h1 i) _
  · have e1 : x i ^ e i = (x i)⁻¹ ^ (e i).natAbs := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]; exact congrArg (x i ^ ·) h
    rw [e1, ← mul_pow]; exact Subalgebra.pow_mem _ (h2 i) _

theorem exists_unit_of_valuation_eq_one {B : Subalgebra k K} {e : K} (he : e ∈ centerSubalgebra v B) (h1 : v e = 1) :
    ∃ u : (centerSubalgebra v B)ˣ, ((u : centerSubalgebra v B) : K) = e := by
  have h0 : e ≠ 0 := by rintro rfl; simp at h1
  refine ⟨⟨⟨e, he⟩, ⟨e⁻¹, inv_mem_centerSubalgebra he h1⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [h0]

theorem one_add_sum_mem_adjoin_and_valuation_eq_one (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) {r rr : ℕ} {x : Fin r → K}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (y : Fin rr → K) (ρ : (Fin r → ℤ) → (Fin rr → ℤ)) (hρ : ∀ a, laurentMonomial x a = laurentMonomial y (ρ a))
    {P : MvPolynomial (Fin r) k} {α : Fin r →₀ ℕ} (hα : α ∈ P.support)
    (hd : ∀ γ ∈ P.support, γ ≠ α → v (laurentMonomial x (toIntExponents γ)) < v (laurentMonomial x (toIntExponents α)))
    (hpos : ∀ γ ∈ P.support, γ ≠ α → ∀ j, 0 ≤ ρ (toIntExponents γ - toIntExponents α) j) :
    (1 + ∑ γ ∈ P.support.erase α, algebraMap k K (P.coeff γ / P.coeff α) * laurentMonomial x (toIntExponents γ - toIntExponents α))
        ∈ Algebra.adjoin k (Set.range y) ∧
      v (1 + ∑ γ ∈ P.support.erase α, algebraMap k K (P.coeff γ / P.coeff α) * laurentMonomial x (toIntExponents γ - toIntExponents α)) = 1 := by
  constructor
  · refine add_mem (one_mem _) (Subalgebra.sum_mem _ fun γ hγ => mul_mem (Subalgebra.algebraMap_mem _ _) ?_)
    rw [hρ]
    exact laurentMonomial_mem_adjoin_of_nonneg y _ (hpos γ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ))
  · have hlt : v (∑ γ ∈ P.support.erase α, algebraMap k K (P.coeff γ / P.coeff α) * laurentMonomial x (toIntExponents γ - toIntExponents α)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun γ hγ => ?_
      have hγP := Finset.mem_of_mem_erase hγ
      have hc : P.coeff γ / P.coeff α ≠ 0 :=
        div_ne_zero (MvPolynomial.mem_support_iff.1 hγP) (MvPolynomial.mem_support_iff.1 hα)
      have h0 : v (laurentMonomial x (toIntExponents α)) ≠ 0 := by simpa using laurentMonomial_ne_zero hx.1 (toIntExponents α)
      rw [map_mul, hk _ hc, one_mul, laurentMonomial_sub hx.1, map_div₀, div_lt_one (pos_iff_ne_zero.2 h0)]
      exact hd γ hγP (Finset.ne_of_mem_erase hγ)
    rw [Valuation.map_add_eq_of_lt_left] <;> simpa using hlt

theorem aeval_div_aeval_eq_unit_mul_laurentMonomial (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) {r rr : ℕ} {x : Fin r → K}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (y : Fin rr → K) (ρ : (Fin r → ℤ) → (Fin rr → ℤ)) (hρ : ∀ a, laurentMonomial x a = laurentMonomial y (ρ a))
    {P Q : MvPolynomial (Fin r) k} {α β : Fin r →₀ ℕ} (hα : α ∈ P.support) (hβ : β ∈ Q.support)
    (hdP : ∀ γ ∈ P.support, γ ≠ α → v (laurentMonomial x (toIntExponents γ)) < v (laurentMonomial x (toIntExponents α)))
    (hdQ : ∀ γ ∈ Q.support, γ ≠ β → v (laurentMonomial x (toIntExponents γ)) < v (laurentMonomial x (toIntExponents β)))
    (hpP : ∀ γ ∈ P.support, γ ≠ α → ∀ j, 0 ≤ ρ (toIntExponents γ - toIntExponents α) j)
    (hpQ : ∀ γ ∈ Q.support, γ ≠ β → ∀ j, 0 ≤ ρ (toIntExponents γ - toIntExponents β) j) :
    ∃ u : (centerSubalgebra v (Algebra.adjoin k (Set.range y)))ˣ,
      MvPolynomial.aeval x P / MvPolynomial.aeval x Q = (u.1 : K) * laurentMonomial y (ρ (toIntExponents α - toIntExponents β)) := by
  obtain ⟨hPm, hP1⟩ := one_add_sum_mem_adjoin_and_valuation_eq_one hk hx y ρ hρ hα hdP hpP
  obtain ⟨hQm, hQ1⟩ := one_add_sum_mem_adjoin_and_valuation_eq_one hk hx y ρ hρ hβ hdQ hpQ
  set uP := (1 + ∑ γ ∈ P.support.erase α, algebraMap k K (P.coeff γ / P.coeff α) * laurentMonomial x (toIntExponents γ - toIntExponents α))
  set uQ := (1 + ∑ γ ∈ Q.support.erase β, algebraMap k K (Q.coeff γ / Q.coeff β) * laurentMonomial x (toIntExponents γ - toIntExponents β))
  have hcP := MvPolynomial.mem_support_iff.1 hα
  have hcQ := MvPolynomial.mem_support_iff.1 hβ
  have hc : P.coeff α / Q.coeff β ≠ 0 := div_ne_zero hcP hcQ
  have hmem : algebraMap k K (P.coeff α / Q.coeff β) * uP / uQ ∈ centerSubalgebra v (Algebra.adjoin k (Set.range y)) :=
    ⟨_, mul_mem (Subalgebra.algebraMap_mem _ _) hPm, uQ, hQm, hQ1, rfl⟩
  have hv : v (algebraMap k K (P.coeff α / Q.coeff β) * uP / uQ) = 1 := by
    rw [map_div₀, map_mul, hk _ hc, hP1, hQ1]; simp
  obtain ⟨u, hu⟩ := exists_unit_of_valuation_eq_one hmem hv
  refine ⟨u, ?_⟩
  have huQ : uQ ≠ 0 := by intro h; rw [h] at hQ1; simp at hQ1
  have hmβ := laurentMonomial_ne_zero hx.1 (toIntExponents β)
  have hmα := laurentMonomial_ne_zero hx.1 (toIntExponents α)
  rw [hu, ← hρ, laurentMonomial_sub hx.1, aeval_eq_coeff_mul_laurentMonomial_mul hx.1 hα, aeval_eq_coeff_mul_laurentMonomial_mul hx.1 hβ, map_div₀]
  have hcQ' : algebraMap k K (Q.coeff β) ≠ 0 := (map_ne_zero _).2 hcQ
  field_simp
  show algebraMap k K (P.coeff α) * uP * uQ / uQ = algebraMap k K (P.coeff α) * uP
  exact mul_div_cancel_right₀ _ huQ

theorem exists_ne_zero_mul_mem_and_mul_inv_mem {n : ℕ} (A : Subalgebra k K) [IsFractionRing A K] {x : Fin n → K} (hx : ∀ i, x i ≠ 0) :
    ∃ D ∈ A, D ≠ 0 ∧ (∀ i, D * x i ∈ A) ∧ ∀ i, D * (x i)⁻¹ ∈ A := by
  classical
  choose a b hb hab using fun i => IsFractionRing.div_surjective (A := A) (K := K) (x i)
  have hb0 : ∀ i, (b i : K) ≠ 0 := fun i h =>
    (nonZeroDivisors.ne_zero (hb i)) (Subtype.ext (by simpa using h))
  have ha0 : ∀ i, (a i : K) ≠ 0 := fun i h => hx i (by rw [← hab i]; simp [h])
  have hab' : ∀ i, (a i : K) / (b i : K) = x i := fun i => by simpa using hab i
  refine ⟨∏ i, ((a i : K) * (b i : K)), Subalgebra.prod_mem _ fun i _ => mul_mem (a i).2 (b i).2,
    Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (ha0 i) (hb0 i), fun i => ?_, fun i => ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab' i]
    have : (a i : K) * (b i : K) * (∏ j ∈ Finset.univ.erase i, (a j : K) * (b j : K)) * ((a i : K) / (b i : K))
        = (a i : K) * (a i : K) * ∏ j ∈ Finset.univ.erase i, (a j : K) * (b j : K) := by
      field_simp [hb0 i]
    rw [this]
    exact mul_mem (mul_mem (a i).2 (a i).2) (Subalgebra.prod_mem _ fun j _ => mul_mem (a j).2 (b j).2)
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab' i]
    have : (a i : K) * (b i : K) * (∏ j ∈ Finset.univ.erase i, (a j : K) * (b j : K)) * ((a i : K) / (b i : K))⁻¹
        = (b i : K) * (b i : K) * ∏ j ∈ Finset.univ.erase i, (a j : K) * (b j : K) := by
      field_simp [hb0 i, ha0 i]
    rw [this]
    exact mul_mem (mul_mem (b i).2 (b i).2) (Subalgebra.prod_mem _ fun j _ => mul_mem (a j).2 (b j).2)

theorem monomialChartUniformization_of_multiplicativelyIndependentValues (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) {r : ℕ} {x : Fin r → K}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hgen : ∀ f : K, ∃ P Q : MvPolynomial (Fin r) k,
      MvPolynomial.aeval x Q ≠ 0 ∧ f = MvPolynomial.aeval x P / MvPolynomial.aeval x Q) :
    Desingularization.MonomialChartUniformization k v := by
  classical
  intro A hAfg hAfrac hA1 Ψ hΨ
  have hrank := rationalRank_eq hk hx hgen
  have hres := residueTrdeg_eq_zero hk hx hgen
  obtain ⟨D, hDA, hD0, hDx, hDxi⟩ := exists_ne_zero_mul_mem_and_mul_inv_mem A hx.1
  obtain ⟨sA, hsA⟩ := hAfg
  set T : Finset K := (insert D (Ψ ∪ sA)).filter (· ≠ 0) with hT
  choose P Q hQ hPQ using hgen
  have hQ0 : ∀ f, Q f ≠ 0 := fun f h => hQ f (by simp [h])
  have hP0 : ∀ f, f ≠ 0 → P f ≠ 0 := fun f hf h => hf (by rw [hPQ f, h]; simp)
  have hdom : ∀ R : MvPolynomial (Fin r) k, R ≠ 0 → ∃ α ∈ R.support,
      ∀ γ ∈ R.support, γ ≠ α → v (laurentMonomial x (toIntExponents γ)) < v (laurentMonomial x (toIntExponents α)) := fun R hR => exists_mem_support_valuation_laurentMonomial_lt hx hR
  choose! dα hdαm hdα using hdom
  let E : MvPolynomial (Fin r) k → Finset (Fin r → ℤ) := fun R =>
    (R.support.erase (dα R)).image (fun γ => toIntExponents γ - toIntExponents (dα R))
  let dif : K → (Fin r → ℤ) := fun f => toIntExponents (dα (P f)) - toIntExponents (dα (Q f))
  let S : Finset (Fin r → ℤ) := T.biUnion fun f =>
    E (P f) ∪ E (Q f) ∪ (if v (laurentMonomial x (dif f)) < 1 then {dif f} else ∅)
  have hE : ∀ R : MvPolynomial (Fin r) k, R ≠ 0 → ∀ a ∈ E R, v (laurentMonomial x a) < 1 := by
    intro R hR a ha
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 ha
    have h0 : v (laurentMonomial x (toIntExponents (dα R))) ≠ 0 := by simpa using laurentMonomial_ne_zero hx.1 (toIntExponents (dα R))
    rw [laurentMonomial_sub hx.1, map_div₀, div_lt_one (pos_iff_ne_zero.2 h0)]
    exact hdα R hR γ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ)
  have hTne : ∀ f ∈ T, f ≠ 0 := fun f hf => (Finset.mem_filter.1 hf).2
  have hS : ∀ a ∈ S, v (laurentMonomial x a) < 1 := by
    intro a ha
    obtain ⟨f, hf, ha⟩ := Finset.mem_biUnion.1 ha
    rcases Finset.mem_union.1 ha with ha | ha
    · rcases Finset.mem_union.1 ha with ha | ha
      · exact hE _ (hP0 f (hTne f hf)) a ha
      · exact hE _ (hQ0 f) a ha
    · split_ifs at ha with h
      · rw [Finset.mem_singleton.1 ha]; exact h
      · simp at ha
  obtain ⟨rr, c, b, hrc, hyi, hy1, hker, hpos, -, hrep⟩ :=
    Desingularization.LogResolution.LocalUniformizationCharts.existsMonomialBasis_of_existsPositiveLatticeBasis (Ω := K) (w := v) Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.existsPositiveLatticeBasis (Fin r) x hx.1 S hS
  have hc : c = 0 := by
    by_contra hc
    have l : Fin c := ⟨0, Nat.pos_of_ne_zero hc⟩
    have h1 := hker l
    exact b.ne_zero _ (eq_of_valuation_laurentMonomial_eq hx (a := b (.inr l)) (b := 0) (by rw [h1, laurentMonomial_zero, map_one]))
  subst hc
  simp only [Fintype.card_fin, add_zero] at hrc
  set y : Fin rr → K := fun j => laurentMonomial x (b (Sum.inl j)) with hydef
  let ρ : (Fin r → ℤ) → (Fin rr → ℤ) := fun a j => b.repr a (Sum.inl j)
  have hρ : ∀ a, laurentMonomial x a = laurentMonomial y (ρ a) := by
    intro a; rw [hrep a]; simp [laurentMonomial, Fintype.prod_sum_type, y, ρ]
  have hρ0 : ρ 0 = 0 := by ext j; simp [ρ]
  have hyAI : AlgebraicIndependent k y := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro G hG
    by_contra hG0
    obtain ⟨α, hα, hd⟩ := exists_mem_support_valuation_laurentMonomial_lt hyi hG0
    have := (valuation_aeval_eq_laurentMonomial_of_dominant hk hyi hα hd).2
    rw [hG, map_zero] at this
    exact laurentMonomial_ne_zero hyi.1 (toIntExponents α) (by simpa using this.symm)
  obtain ⟨hRL, hEss, hle1, hmax, hspan, hdim⟩ := exists_isRegularLocalRing_centerSubalgebra_adjoin y hk hy1 hyAI
  set R := centerSubalgebra v (Algebra.adjoin k (Set.range y)) with hRdef
  let z : Fin rr → R := fun j => ⟨y j, apply_mem_centerSubalgebra_adjoin_range y j⟩
  have hadjR : Algebra.adjoin k (Set.range y) ≤ R := le_centerSubalgebra (w := v) _
  have hmono : ∀ f ∈ T, ∃ u : Rˣ, f = (u.1 : K) * laurentMonomial y (ρ (dif f)) ∧
      (v f ≤ 1 → ∀ j, 0 ≤ ρ (dif f) j) := by
    intro f hf
    have hPf := hP0 f (hTne f hf)
    have hinS : ∀ a, (a ∈ E (P f) ∨ a ∈ E (Q f) ∨ (v (laurentMonomial x (dif f)) < 1 ∧ a = dif f)) → ∀ j, 0 < ρ a j := by
      intro a ha j
      refine hpos a (Finset.mem_biUnion.2 ⟨f, hf, ?_⟩) j
      rcases ha with ha | ha | ⟨h, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · exact Finset.mem_union_right _ (by rw [if_pos h]; exact Finset.mem_singleton_self _)
    have hpP : ∀ γ ∈ (P f).support, γ ≠ dα (P f) → ∀ j, 0 ≤ ρ (toIntExponents γ - toIntExponents (dα (P f))) j :=
      fun γ hγ hne j => (hinS _ (Or.inl (Finset.mem_image.2 ⟨γ, Finset.mem_erase.2 ⟨hne, hγ⟩, rfl⟩)) j).le
    have hpQ : ∀ γ ∈ (Q f).support, γ ≠ dα (Q f) → ∀ j, 0 ≤ ρ (toIntExponents γ - toIntExponents (dα (Q f))) j :=
      fun γ hγ hne j => (hinS _ (Or.inr (Or.inl (Finset.mem_image.2 ⟨γ, Finset.mem_erase.2 ⟨hne, hγ⟩, rfl⟩))) j).le
    obtain ⟨u, hu⟩ := aeval_div_aeval_eq_unit_mul_laurentMonomial hk hx y ρ hρ (hdαm _ hPf) (hdαm _ (hQ0 f)) (hdα _ hPf) (hdα _ (hQ0 f)) hpP hpQ
    refine ⟨u, (hPQ f).trans hu, fun hv j => ?_⟩
    have hvf : v f = v (laurentMonomial x (dif f)) := by
      conv_lhs => rw [hPQ f]
      rw [map_div₀, (valuation_aeval_eq_laurentMonomial_of_dominant hk hx (hdαm _ hPf) (hdα _ hPf)).2,
        (valuation_aeval_eq_laurentMonomial_of_dominant hk hx (hdαm _ (hQ0 f)) (hdα _ (hQ0 f))).2, ← map_div₀, ← laurentMonomial_sub hx.1]
    rcases lt_or_eq_of_le (hvf ▸ hv) with h | h
    · exact (hinS _ (Or.inr (Or.inr ⟨h, rfl⟩)) j).le
    · have : dif f = 0 := eq_of_valuation_laurentMonomial_eq hx (by rw [h, laurentMonomial_zero, map_one])
      rw [this, hρ0]; rfl
  have hmemR : ∀ f ∈ T, v f ≤ 1 → f ∈ R := by
    intro f hf hv
    obtain ⟨u, hu, hnn⟩ := hmono f hf
    rw [hu]
    exact mul_mem u.1.2 (hadjR (laurentMonomial_mem_adjoin_of_nonneg y _ (hnn hv)))
  have hmonoR : ∀ f ∈ T, Desingularization.IsUnitTimesMonomial R z f := by
    intro f hf
    obtain ⟨u, hu, -⟩ := hmono f hf
    exact ⟨u, ρ (dif f), hu⟩
  have hTmem : ∀ f ∈ insert D (Ψ ∪ sA), f ≠ 0 → f ∈ T := fun f hf h0 => Finset.mem_filter.2 ⟨hf, h0⟩
  have hAR : A ≤ R := by
    rw [← hsA]
    refine Algebra.adjoin_le fun a ha => ?_
    by_cases h0 : a = 0
    · rw [h0]; exact zero_mem _
    · exact hmemR a (hTmem a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)) h0) (hA1 a (hsA ▸ Algebra.subset_adjoin ha))
  have hΨR : ∀ ψ ∈ Ψ, Desingularization.IsUnitTimesMonomial R z ψ ∧ (v ψ ≤ 1 → ψ ∈ R) := by
    intro ψ hψ
    have h0 : ψ ≠ 0 := fun h => hΨ (h ▸ hψ)
    have hψT := hTmem ψ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hψ)) h0
    exact ⟨hmonoR ψ hψT, hmemR ψ hψT⟩
  have hfrac : IsFractionRing R K := by
    refine IsFractionRing.of_field _ _ fun f => ?_
    obtain ⟨a, b', -, hab⟩ := IsFractionRing.div_surjective (A := A) f
    exact ⟨⟨a, hAR a.2⟩, ⟨b', hAR b'.2⟩, hab.symm⟩
  have hreg : Desingularization.IsRegularLocalModel v R z := ⟨hRL, hEss, hfrac, hle1, hmax, hspan, hdim⟩
  have hDT := hTmem D (Finset.mem_insert_self _ _) hD0
  obtain ⟨uD, huD, hnnD⟩ := hmono D hDT
  have hnD := hnnD (hA1 D hDA)
  let N : ℕ := ∑ j, ∑ i, (b (Sum.inl j) i).natAbs
  have hyA : ∀ j, D ^ N * y j ∈ A := by
    intro j
    have hle : ∑ i, (b (Sum.inl j) i).natAbs ≤ N :=
      Finset.single_le_sum (f := fun j => ∑ i, (b (Sum.inl j) i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h1 := pow_mul_laurentMonomial_mem A hDx hDxi (b (Sum.inl j))
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (Subalgebra.pow_mem _ hDA _) h1
  have hDN0 : D ^ N ≠ 0 := pow_ne_zero _ hD0
  have himg : (fun a => a / D ^ N) '' ((Finset.univ.image fun j => D ^ N * y j : Finset K) : Set K) =
      Set.range y := by
    ext f; simp [hDN0]
  have hBR : A ⊔ Algebra.adjoin k (Set.range y) ≤ R := sup_le hAR hadjR
  have hDen : Desingularization.IsLocalizationOfMonomialQuotientAlgebra v A R z := by
    refine ⟨Finset.univ.image fun j => D ^ N * y j, D ^ N, ?_, Subalgebra.pow_mem _ hDA _, ?_, ?_⟩
    · intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact hyA j
    · refine ⟨uD ^ N, fun j => (N : ℤ) * ρ (dif D) j, ?_⟩
      conv_lhs => rw [huD]
      simp only [Units.val_pow_eq_pow_val, Subalgebra.coe_pow, mul_pow, laurentMonomial, zpow_mul, zpow_natCast,
        ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      show (y j ^ ρ (dif D) j) ^ N = (y j ^ N) ^ ρ (dif D) j
      rw [← zpow_natCast (y j ^ ρ (dif D) j), ← zpow_natCast (y j) N, ← zpow_mul, ← zpow_mul, mul_comm]
    · show (∀ f ∈ A ⊔ Algebra.adjoin k ((fun a => a / D ^ N) '' _), v f ≤ 1) ∧ _
      rw [himg]
      refine ⟨fun f hf => hle1 ⟨f, hBR hf⟩, fun f => ⟨?_, ?_⟩⟩
      · rintro ⟨g, hg, h, hh, h1, rfl⟩
        exact ⟨g, le_sup_right (a := A) hg, h, le_sup_right (a := A) hh, h1, rfl⟩
      · rintro ⟨g, hg, h, hh, h1, rfl⟩
        rw [div_eq_mul_inv]
        exact mul_mem (hBR hg) (inv_mem_centerSubalgebra (hBR hh) h1)
  exact exists_isValuationChart_of_isRegularLocalModel R z (hrank.trans hrc.symm) hres hreg hk hyi hAR hDen hΨR

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.LaurentMonomials

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem abhyankarExtensionLocalUniformization : AbhyankarExtensionLocalUniformization.{u} := by
  intro Ω _ w κ' r x' _ hκ hx'
  set L := IntermediateField.adjoin κ' (Set.range x') with hL
  have hmem : ∀ i, x' i ∈ L := fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  let x : Fin r → L := fun i => ⟨x' i, hmem i⟩
  have hv : ∀ f : L, Desingularization.restrict w L f = w (f : Ω) := fun f => rfl
  refine LaurentMonomials.monomialChartUniformization_of_multiplicativelyIndependentValues (r := r) (x := x) ?_ ?_ ?_
  · intro c hc
    rw [hv]
    exact hκ c (by simpa using hc)
  · refine ⟨fun i h => hx'.1 i (congrArg Subtype.val h), fun a ha => hx'.2 a ?_⟩
    simpa [hv] using ha
  · intro f
    have hco : ∀ P : MvPolynomial (Fin r) κ', ((MvPolynomial.aeval x P : L) : Ω) = MvPolynomial.aeval x' P := by
      intro P
      have := MvPolynomial.aeval_algebraMap_apply (R := κ') (A := L) (B := Ω) x P
      exact this.symm
    by_cases hf : f = 0
    · refine ⟨0, 1, by simp, by simp [hf]⟩
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.1 f.2
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hab
    have hQ : (MvPolynomial.aeval x' Q : Ω) ≠ 0 := by
      intro h; apply hf; apply Subtype.ext; rw [hab, h]; simp
    refine ⟨P, Q, fun h => hQ (by rw [← hco, h]; rfl), Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, hco, hco]
    exact hab

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
