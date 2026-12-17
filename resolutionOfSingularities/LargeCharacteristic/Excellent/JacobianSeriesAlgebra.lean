import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.PBasis

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

section Series

variable {κ : Type u} [Field κ]

private def jacobianSeries_psSub (p : ℕ) (F : Subfield κ) (n : ℕ) :
    Subring (MvPowerSeries (Fin n) κ) where
  carrier := {φ | ∀ α, MvPowerSeries.coeff α φ ∈ F ∧ (MvPowerSeries.coeff α φ ≠ 0 → ∀ i, p ∣ α i)}
  mul_mem' := by
    intro φ ψ hφ hψ
    simp only [Set.mem_ofPred_eq] at hφ hψ ⊢
    intro α
    classical
    rw [MvPowerSeries.coeff_mul]
    refine ⟨Subfield.sum_mem _ fun x _ => Subfield.mul_mem _ (hφ x.1).1 (hψ x.2).1, fun h i => ?_⟩
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, Finsupp.add_apply]
    exact dvd_add ((hφ x.1).2 (left_ne_zero_of_mul hne) i) ((hψ x.2).2 (right_ne_zero_of_mul hne) i)
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro α
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs with h
    · exact ⟨F.one_mem, fun _ i => by simp [h]⟩
    · exact ⟨F.zero_mem, fun h' => absurd rfl h'⟩
  add_mem' := by
    intro φ ψ hφ hψ
    simp only [Set.mem_ofPred_eq] at hφ hψ ⊢
    intro α
    rw [map_add]
    refine ⟨F.add_mem (hφ α).1 (hψ α).1, fun h i => ?_⟩
    by_cases h1 : MvPowerSeries.coeff α φ = 0
    · rw [h1, zero_add] at h
      exact (hψ α).2 h i
    · exact (hφ α).2 h1 i
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro α
    exact ⟨by simp, by simp⟩
  neg_mem' := by
    intro φ hφ
    simp only [Set.mem_ofPred_eq] at hφ ⊢
    intro α
    rw [map_neg]
    exact ⟨F.neg_mem (hφ α).1, fun h => (hφ α).2 (neg_ne_zero.mp h)⟩

private theorem jacobianSeries_mem_psSub {p : ℕ} {F : Subfield κ} {n : ℕ} {φ : MvPowerSeries (Fin n) κ} :
    φ ∈ jacobianSeries_psSub p F n ↔
      ∀ α, MvPowerSeries.coeff α φ ∈ F ∧ (MvPowerSeries.coeff α φ ≠ 0 → ∀ i, p ∣ α i) :=
  Iff.rfl

def jacobianSeries_sub (p : ℕ) (F : Subfield κ) (n m : ℕ) : Subring (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) where
  carrier := {f | ∀ β, (MvPolynomial.coeff β f ≠ 0 → ∀ j, p ∣ β j) ∧
    ∀ α, MvPowerSeries.coeff α (MvPolynomial.coeff β f) ∈ F ∧
      (MvPowerSeries.coeff α (MvPolynomial.coeff β f) ≠ 0 → ∀ i, p ∣ α i)}
  mul_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    intro β
    classical
    have hf' : ∀ β, MvPolynomial.coeff β f ∈ jacobianSeries_psSub p F n := fun β => (hf β).2
    have hg' : ∀ β, MvPolynomial.coeff β g ∈ jacobianSeries_psSub p F n := fun β => (hg β).2
    rw [MvPolynomial.coeff_mul]
    refine ⟨fun h j => ?_, jacobianSeries_mem_psSub.mp
      (Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hf' x.1) (hg' x.2))⟩
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, Finsupp.add_apply]
    exact dvd_add ((hf x.1).1 (left_ne_zero_of_mul hne) j) ((hg x.2).1 (right_ne_zero_of_mul hne) j)
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro β
    classical
    rw [MvPolynomial.coeff_one]
    split_ifs with h
    · exact ⟨fun _ j => by simp [← h], jacobianSeries_mem_psSub.mp (Subring.one_mem _)⟩
    · exact ⟨fun h' => absurd rfl h', jacobianSeries_mem_psSub.mp (Subring.zero_mem _)⟩
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    intro β
    rw [MvPolynomial.coeff_add_apply]
    refine ⟨fun h j => ?_, jacobianSeries_mem_psSub.mp
      (Subring.add_mem _ (jacobianSeries_mem_psSub.mpr (hf β).2) (jacobianSeries_mem_psSub.mpr (hg β).2))⟩
    by_cases h1 : MvPolynomial.coeff β f = 0
    · rw [h1, zero_add] at h
      exact (hg β).1 h j
    · exact (hf β).1 h1 j
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro β
    exact ⟨by simp, jacobianSeries_mem_psSub.mp (by simp only [MvPolynomial.coeff_zero_apply]; exact Subring.zero_mem _)⟩
  neg_mem' := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    intro β
    rw [MvPolynomial.coeff_neg]
    exact ⟨fun h => (hf β).1 (neg_ne_zero.mp h),
      jacobianSeries_mem_psSub.mp (Subring.neg_mem _ (jacobianSeries_mem_psSub.mpr (hf β).2))⟩

private theorem jacobianSeries_mem_sub {p : ℕ} {F : Subfield κ} {n m : ℕ}
    {f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)} :
    f ∈ jacobianSeries_sub p F n m ↔
      ∀ β, (MvPolynomial.coeff β f ≠ 0 → ∀ j, p ∣ β j) ∧ MvPolynomial.coeff β f ∈ jacobianSeries_psSub p F n :=
  Iff.rfl

def jacobianSeries_subfield (p : ℕ) (B : Set κ) (Γ : Finset κ) : Subfield κ :=
  Subfield.closure ((Set.range fun c : κ => c ^ p) ∪ (B \ (Γ : Set κ)))

def jacobianSeries_monomial {p : ℕ} {Γ : Finset κ} {n m : ℕ}
    (μ : (Γ → Fin p) × (Fin n → Fin p) × (Fin m → Fin p)) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) :=
  (∏ b : Γ, MvPolynomial.C (MvPowerSeries.C (b : κ)) ^ (μ.1 b : ℕ)) *
    (∏ i, MvPolynomial.C (MvPowerSeries.X i) ^ (μ.2.1 i : ℕ)) *
    ∏ j, MvPolynomial.X j ^ (μ.2.2 j : ℕ)
private theorem jacobianSeries_smul_div {p : ℕ} {n : ℕ} (α : Fin n →₀ ℕ) (h : ∀ i, p ∣ α i) :
    p • (Finsupp.equivFunOnFinite.symm fun i => α i / p) = α := by
  ext i
  simp [Nat.mul_div_cancel' (h i)]

private theorem jacobianSeries_pow_coeff_ps {p : ℕ} [Fact p.Prime] [CharP κ p] {n : ℕ}
    (φ : MvPowerSeries (Fin n) κ) (α : Fin n →₀ ℕ) :
    (MvPowerSeries.coeff α (φ ^ p) ≠ 0 → ∀ i, p ∣ α i) ∧ ∃ c, MvPowerSeries.coeff α (φ ^ p) = c ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← MvPowerSeries.map_frobenius_expand p hp, MvPowerSeries.coeff_map]
  by_cases h : ∀ i, p ∣ α i
  · rw [← jacobianSeries_smul_div α h, MvPowerSeries.coeff_expand_smul, frobenius_def]
    exact ⟨fun _ => by rw [jacobianSeries_smul_div α h]; exact h, _, rfl⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [MvPowerSeries.coeff_expand_of_not_dvd p hp φ hi, map_zero]
    exact ⟨fun h => absurd rfl h, 0, by rw [zero_pow hp]⟩

private theorem jacobianSeries_expChar {p : ℕ} [Fact p.Prime] [CharP κ p] (n m : ℕ) :
    ExpChar (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) p := by
  have : CharP (MvPowerSeries (Fin n) κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (MvPowerSeries (Fin n) κ)).injective p
  have : CharP (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) p := inferInstance
  exact ExpChar.prime (Fact.out : p.Prime)

theorem jacobianSeries_pow_mem_sub {p : ℕ} [Fact p.Prime] [CharP κ p] (F : Subfield κ)
    (hF : ∀ c : κ, c ^ p ∈ F) (n m : ℕ) (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) :
    f ^ p ∈ jacobianSeries_sub p F n m := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := jacobianSeries_expChar (κ := κ) (p := p) n m
  rw [f.as_sum, sum_pow_char]
  refine Subring.sum_mem _ fun β _ => ?_
  rw [MvPolynomial.monomial_pow, jacobianSeries_mem_sub]
  intro γ
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · refine ⟨fun _ j => by rw [← h]; simp, ?_⟩
    rw [jacobianSeries_mem_psSub]
    intro α
    obtain ⟨h1, c, hc⟩ := jacobianSeries_pow_coeff_ps (MvPolynomial.coeff β f) α
    exact ⟨hc ▸ hF c, h1⟩
  · exact ⟨fun h' => absurd rfl h', Subring.zero_mem _⟩

private theorem jacobianSeries_exists_root_ps {p : ℕ} [Fact p.Prime] [CharP κ p] {n : ℕ}
    (φ : MvPowerSeries (Fin n) κ)
    (h : ∀ α, (∃ c : κ, c ^ p = MvPowerSeries.coeff α φ) ∧
      (MvPowerSeries.coeff α φ ≠ 0 → ∀ i, p ∣ α i)) :
    ∃ ψ : MvPowerSeries (Fin n) κ, ψ ^ p = φ := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  choose r hr using fun α => (h α).1
  refine ⟨(show MvPowerSeries (Fin n) κ from fun α => r (p • α)), ?_⟩
  rw [← MvPowerSeries.map_frobenius_expand p hp]
  ext α
  rw [MvPowerSeries.coeff_map]
  by_cases hα : ∀ i, p ∣ α i
  · rw [← jacobianSeries_smul_div α hα, MvPowerSeries.coeff_expand_smul, frobenius_def]
    exact hr _
  · push Not at hα
    obtain ⟨i, hi⟩ := hα
    rw [MvPowerSeries.coeff_expand_of_not_dvd p hp _ hi, map_zero]
    by_contra hne
    exact hi ((h α).2 (Ne.symm hne) i)

theorem jacobianSeries_exists_pow_eq {p : ℕ} [Fact p.Prime] [CharP κ p] {n m : ℕ}
    (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (hf : ∀ β, (MvPolynomial.coeff β f ≠ 0 → ∀ j, p ∣ β j) ∧
      ∀ α, (∃ c : κ, c ^ p = MvPowerSeries.coeff α (MvPolynomial.coeff β f)) ∧
        (MvPowerSeries.coeff α (MvPolynomial.coeff β f) ≠ 0 → ∀ i, p ∣ α i)) :
    ∃ w, w ^ p = f := by
  classical
  have hψ : ∀ β, ∃ ψ : MvPowerSeries (Fin n) κ, ψ ^ p = MvPolynomial.coeff β f :=
    fun β => jacobianSeries_exists_root_ps _ (hf β).2
  choose ψ hψ using hψ
  refine ⟨∑ β ∈ f.support,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => β j / p) (ψ β), ?_⟩
  have := jacobianSeries_expChar (κ := κ) (p := p) n m
  rw [sum_pow_char]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [MvPolynomial.monomial_pow, hψ,
    jacobianSeries_smul_div β ((hf β).1 (MvPolynomial.mem_support_iff.mp hβ))]

private def jacobianSeries_psMap {R : Type*} [CommRing R] {σ : Type*} (δ : R →+ R) :
    MvPowerSeries σ R →+ MvPowerSeries σ R where
  toFun φ := (fun α => δ (MvPowerSeries.coeff α φ) : MvPowerSeries σ R)
  map_zero' := by
    ext α
    exact (congrArg δ (map_zero (MvPowerSeries.coeff α))).trans (map_zero δ)
  map_add' φ ψ := by
    ext α
    exact (congrArg δ (map_add (MvPowerSeries.coeff α) φ ψ)).trans (map_add δ _ _)

private theorem jacobianSeries_coeff_psMap {R : Type*} [CommRing R] {σ : Type*} (δ : R →+ R)
    (φ : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (jacobianSeries_psMap δ φ) = δ (MvPowerSeries.coeff α φ) :=
  rfl

private theorem jacobianSeries_psMap_mul {R : Type*} [CommRing R] {σ : Type*} (δ : R →+ R)
    (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) (φ ψ : MvPowerSeries σ R) :
    jacobianSeries_psMap δ (φ * ψ) = φ * jacobianSeries_psMap δ ψ + ψ * jacobianSeries_psMap δ φ := by
  classical
  ext α
  rw [jacobianSeries_coeff_psMap, map_add, mul_comm ψ, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [jacobianSeries_coeff_psMap, hδ]
  ring

private def jacobianSeries_polyMap {R : Type*} [CommRing R] {σ : Type*} (δ : R →+ R) :
    MvPolynomial σ R →+ MvPolynomial σ R where
  toFun f := AddMonoidAlgebra.map δ f
  map_zero' := MvPolynomial.ext _ _ fun β => by
    rw [MvPolynomial.coeff_addMonoidAlgebraMap]
    simp
  map_add' f g := MvPolynomial.ext _ _ fun β => by
    rw [MvPolynomial.coeff_add_apply, MvPolynomial.coeff_addMonoidAlgebraMap,
      MvPolynomial.coeff_addMonoidAlgebraMap, MvPolynomial.coeff_addMonoidAlgebraMap,
      MvPolynomial.coeff_add_apply, map_add]

private theorem jacobianSeries_coeff_polyMap {R : Type*} [CommRing R] {σ : Type*} (δ : R →+ R)
    (f : MvPolynomial σ R) (β : σ →₀ ℕ) :
    MvPolynomial.coeff β (jacobianSeries_polyMap δ f) = δ (MvPolynomial.coeff β f) :=
  rfl

private theorem jacobianSeries_polyMap_mul {R : Type*} [CommRing R] {σ : Type*} (δ : R →+ R)
    (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) (f g : MvPolynomial σ R) :
    jacobianSeries_polyMap δ (f * g) =
      f * jacobianSeries_polyMap δ g + g * jacobianSeries_polyMap δ f := by
  classical
  refine MvPolynomial.ext _ _ fun β => ?_
  rw [jacobianSeries_coeff_polyMap, MvPolynomial.coeff_add_apply, mul_comm g, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [jacobianSeries_coeff_polyMap, hδ]
  ring

theorem jacobianSeries_exists_derivation_coeff (n m : ℕ) (δ : κ →+ κ)
    (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) :
    ∃ D : Derivation ℤ (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)), ∀ f β α,
      MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
        δ (MvPowerSeries.coeff α (MvPolynomial.coeff β f)) :=
  ⟨Derivation.mk' (jacobianSeries_polyMap (jacobianSeries_psMap δ)).toIntLinearMap fun a b => by
      simp only [smul_eq_mul]
      exact jacobianSeries_polyMap_mul _ (jacobianSeries_psMap_mul δ hδ) a b,
    fun f β α => rfl⟩

theorem jacobianSeries_exists_derivation_t (n m : ℕ) (i : Fin n) :
    ∃ D : Derivation ℤ (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)), ∀ f β α,
      MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
        ((α i : κ) + 1) * MvPowerSeries.coeff (α + Finsupp.single i 1) (MvPolynomial.coeff β f) := by
  have hl : ∀ a b : MvPowerSeries (Fin n) κ,
      (MvPowerSeries.pderiv (R := κ) i).toLinearMap.toAddMonoidHom (a * b) =
        a * (MvPowerSeries.pderiv (R := κ) i).toLinearMap.toAddMonoidHom b +
          b * (MvPowerSeries.pderiv (R := κ) i).toLinearMap.toAddMonoidHom a := fun a b => by
    simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  refine ⟨Derivation.mk' (jacobianSeries_polyMap _).toIntLinearMap fun a b => by
      simp only [smul_eq_mul]
      exact jacobianSeries_polyMap_mul _ hl a b, fun f β α => ?_⟩
  show MvPowerSeries.coeff α (MvPolynomial.coeff β (jacobianSeries_polyMap _ f)) = _
  rw [jacobianSeries_coeff_polyMap]
  simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe]
  rw [MvPowerSeries.coeff_pderiv, mul_comm]

theorem jacobianSeries_exists_derivation_X (n m : ℕ) (j : Fin m) :
    ∃ D : Derivation ℤ (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)), ∀ f β α,
      MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
        ((β j : κ) + 1) * MvPowerSeries.coeff α (MvPolynomial.coeff (β + Finsupp.single j 1) f) := by
  have hl : ∀ a b : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ),
      (MvPolynomial.pderiv j).toLinearMap.toAddMonoidHom (a * b) =
        a * (MvPolynomial.pderiv j).toLinearMap.toAddMonoidHom b +
          b * (MvPolynomial.pderiv j).toLinearMap.toAddMonoidHom a := fun a b => by
    simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  refine ⟨Derivation.mk' (MvPolynomial.pderiv j).toLinearMap.toAddMonoidHom.toIntLinearMap fun a b => by
      simp only [smul_eq_mul]
      exact hl a b, fun f β α => ?_⟩
  show MvPowerSeries.coeff α (MvPolynomial.coeff β ((MvPolynomial.pderiv j).toLinearMap.toAddMonoidHom f)) = _
  simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe]
  rw [MvPolynomial.coeff_pderiv]
  have hc : ((β j : MvPowerSeries (Fin n) κ) + 1) = MvPowerSeries.C ((β j : κ) + 1) := by
    simp
  rw [hc, MvPowerSeries.coeff_mul_C, mul_comm]

private theorem jacobianSeries_natCast_pow {p : ℕ} [Fact p.Prime] [CharP κ p] (k : ℕ) :
    (k : κ) ^ p = k := by
  rw [← frobenius_def, map_natCast]

private theorem jacobianSeries_pmono_single_add {B : Set κ} (i : B) (k : ℕ) (μ : B →₀ ℕ) :
    PBasis.monomial Subtype.val (Finsupp.single i k + μ) =
      (i : κ) ^ k * PBasis.monomial Subtype.val μ := by
  unfold PBasis.monomial
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

open scoped Classical in

theorem jacobianSeries_pow_of_dual {p : ℕ} [Fact p.Prime] [CharP κ p] {B : Set κ}
    (hB : IsPBasis p (Subtype.val : B → κ)) (δ : B → κ →+ κ)
    (hδl : ∀ b x y, δ b (x * y) = x * δ b y + y * δ b x)
    (hδ : ∀ b b' : B, δ b b' = if b' = b then 1 else 0) (c : κ) (hc : ∀ b, δ b c = 0) :
    ∃ w : κ, w ^ p = c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let D : B → Derivation ℤ κ κ := fun b => Derivation.mk' (δ b).toIntLinearMap fun x y => by
    simp only [smul_eq_mul]
    exact hδl b x y
  have hD : ∀ b x, D b x = δ b x := fun b x => rfl
  have hpow : ∀ b (x : κ), δ b (x ^ p) = 0 := by
    intro b x
    rw [← hD, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hone : ∀ b, δ b 1 = 0 := fun b => by rw [← hD]; exact (D b).map_one_eq_zero
  have hsingle : ∀ (b i : B) (k : ℕ),
      (b : κ) * δ b ((i : κ) ^ k) = ((Finsupp.single i k b : ℕ) : κ) * (i : κ) ^ k := by
    intro b i k
    rw [← hD, Derivation.leibniz_pow, hD, hδ]
    by_cases hib : i = b
    · subst hib
      simp only [if_true, Finsupp.single_eq_same, smul_eq_mul, nsmul_eq_mul, mul_one]
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        push_cast
        ring
    · simp [hib]
  have heuler : ∀ (b : B) (μ : B →₀ ℕ), (b : κ) * δ b (PBasis.monomial Subtype.val μ) =
      (μ b : κ) * PBasis.monomial Subtype.val μ := by
    intro b μ
    refine Finsupp.induction μ ?_ ?_
    · simp [PBasis.monomial_zero, hone]
    · intro i k μ _ _ ih
      rw [jacobianSeries_pmono_single_add, hδl, Finsupp.add_apply, Nat.cast_add]
      have h1 := hsingle b i k
      calc (b : κ) * ((i : κ) ^ k * δ b (PBasis.monomial Subtype.val μ) +
              PBasis.monomial Subtype.val μ * δ b ((i : κ) ^ k))
          = (i : κ) ^ k * ((b : κ) * δ b (PBasis.monomial Subtype.val μ)) +
              PBasis.monomial Subtype.val μ * ((b : κ) * δ b ((i : κ) ^ k)) := by ring
        _ = _ := by rw [ih, h1]; ring
  obtain ⟨a, ha, rfl⟩ := hB.isPGenerating c
  have hcomb : ∀ b : B, (b : κ) * δ b (PBasis.combination p Subtype.val a) =
      PBasis.combination p Subtype.val (Finsupp.onFinset a.support (fun μ => (μ b : κ) * a μ)
        (fun μ h => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h))) := by
    intro b
    unfold PBasis.combination
    rw [Finsupp.onFinset_sum _ (fun μ => by rw [zero_pow hp, zero_mul])]
    unfold Finsupp.sum
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hδl, hpow, mul_zero, add_zero, mul_pow, jacobianSeries_natCast_pow]
    calc (b : κ) * (a μ ^ p * δ b (PBasis.monomial Subtype.val μ))
        = a μ ^ p * ((b : κ) * δ b (PBasis.monomial Subtype.val μ)) := by ring
      _ = _ := by rw [heuler]; ring
  have hzero : ∀ μ ∈ a.support, μ = 0 := by
    intro μ hμ
    ext b
    have h0 := hB.isPIndependent _ (fun ν hν => ha ν (Finsupp.support_onFinset_subset hν))
      (by rw [← hcomb b, hc b, mul_zero])
    have h1 := DFunLike.congr_fun h0 μ
    rw [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
    have h2 : ((μ b : ℕ) : κ) = 0 :=
      (mul_eq_zero.mp h1).resolve_right (Finsupp.mem_support_iff.mp hμ)
    rw [CharP.cast_eq_zero_iff κ p] at h2
    rw [Finsupp.coe_zero, Pi.zero_apply]
    exact Nat.eq_zero_of_dvd_of_lt h2 (ha μ hμ b)
  refine ⟨a 0, ?_⟩
  unfold PBasis.combination Finsupp.sum
  rw [Finset.sum_eq_single 0 (fun μ hμ hne => absurd (hzero μ hμ) hne)
    (fun h => by simp only [Finsupp.notMem_support_iff.mp h, zero_pow hp, zero_mul])]
  simp only [PBasis.monomial_zero, mul_one]

private def jacobianSeries_ex {p : ℕ} {ι : Type*} [Finite ι] (ν : ι → Fin p) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (ν i : ℕ)

private theorem jacobianSeries_ex_apply {p : ℕ} {ι : Type*} [Finite ι] (ν : ι → Fin p) (i : ι) :
    jacobianSeries_ex ν i = ν i := by
  simp [jacobianSeries_ex]

private def jacobianSeries_res (p : ℕ) [Fact p.Prime] {ι : Type*} (α : ι →₀ ℕ) : ι → Fin p :=
  fun i => ⟨α i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

private theorem jacobianSeries_res_le {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι] (α : ι →₀ ℕ) :
    jacobianSeries_ex (jacobianSeries_res p α) ≤ α := by
  rw [Finsupp.le_def]
  intro i
  rw [jacobianSeries_ex_apply]
  exact Nat.mod_le _ _

private theorem jacobianSeries_res_dvd {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι] (α : ι →₀ ℕ)
    (i : ι) : p ∣ (α - jacobianSeries_ex (jacobianSeries_res p α)) i := by
  rw [Finsupp.tsub_apply, jacobianSeries_ex_apply]
  exact Nat.dvd_sub_mod _

private theorem jacobianSeries_res_unique {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    {α : ι →₀ ℕ} {ν : ι → Fin p} (h1 : jacobianSeries_ex ν ≤ α)
    (h2 : ∀ i, p ∣ (α - jacobianSeries_ex ν) i) : ν = jacobianSeries_res p α := by
  funext i
  apply Fin.ext
  have hle : (ν i : ℕ) ≤ α i := by
    have := Finsupp.le_def.mp h1 i
    rwa [jacobianSeries_ex_apply] at this
  have hd : p ∣ α i - ν i := by
    have := h2 i
    rwa [Finsupp.tsub_apply, jacobianSeries_ex_apply] at this
  have hm : (ν i : ℕ) % p = α i % p := (Nat.modEq_iff_dvd' hle).mpr hd
  rw [Nat.mod_eq_of_lt (ν i).2] at hm
  exact hm

private theorem jacobianSeries_prod_X_pow_ps {p : ℕ} {n : ℕ} (ν : Fin n → Fin p) :
    (∏ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) κ) ^ (ν i : ℕ)) =
      MvPowerSeries.monomial (jacobianSeries_ex ν) 1 := by
  classical
  have h : ∀ s : Finset (Fin n), (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries (Fin n) κ) ^ (ν i : ℕ)) =
      MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (ν i : ℕ)) 1 := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul]
  have hs : ∑ i, Finsupp.single i (ν i : ℕ) = jacobianSeries_ex ν := by
    ext i
    simp [jacobianSeries_ex_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [h, hs]

private theorem jacobianSeries_prod_X_pow_poly {p : ℕ} {n m : ℕ} (ν : Fin m → Fin p) :
    (∏ j, (MvPolynomial.X j : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) ^ (ν j : ℕ)) =
      MvPolynomial.monomial (jacobianSeries_ex ν) 1 := by
  classical
  have h : ∀ s : Finset (Fin m),
      (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) ^ (ν j : ℕ)) =
        MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j (ν j : ℕ)) 1 := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul]
  have hs : ∑ j, Finsupp.single j (ν j : ℕ) = jacobianSeries_ex ν := by
    ext i
    simp [jacobianSeries_ex_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [h, hs]

private theorem jacobianSeries_pow_mem_subfield (p : ℕ) (B : Set κ) (Γ : Finset κ) (c : κ) :
    c ^ p ∈ jacobianSeries_subfield p B Γ :=
  Subfield.subset_closure (Set.mem_union_left _ ⟨c, rfl⟩)

private theorem jacobianSeries_mem_subfield_of (p : ℕ) {B : Set κ} {Γ : Finset κ} {b : κ}
    (hb : b ∈ B) (hbΓ : b ∉ Γ) : b ∈ jacobianSeries_subfield p B Γ :=
  Subfield.subset_closure (Set.mem_union_right _ ⟨hb, hbΓ⟩)

private theorem jacobianSeries_monomial_split {p : ℕ} [Fact p.Prime] {B : Set κ} (Γ : Finset κ)
    (μ : B →₀ ℕ) : ∃ e ∈ jacobianSeries_subfield p B Γ, ∃ l : Γ → Fin p,
      PBasis.monomial Subtype.val μ = e * ∏ b : Γ, (b : κ) ^ (l b : ℕ) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  refine Finsupp.induction μ ?_ ?_
  · exact ⟨1, Subfield.one_mem _, fun _ => ⟨0, hp⟩, by simp [PBasis.monomial_zero]⟩
  · rintro i k μ - - ⟨e, he, l, hl⟩
    rw [jacobianSeries_pmono_single_add, hl]
    by_cases hi : (i : κ) ∈ Γ
    · let b0 : Γ := ⟨i, hi⟩
      refine ⟨e * ((i : κ) ^ (((l b0 : ℕ) + k) / p)) ^ p,
        Subfield.mul_mem _ he (jacobianSeries_pow_mem_subfield _ _ _ _),
        Function.update l b0 ⟨((l b0 : ℕ) + k) % p, Nat.mod_lt _ hp⟩, ?_⟩
      have e1 : ∏ b : Γ, (b : κ) ^ (l b : ℕ) =
          (i : κ) ^ (l b0 : ℕ) * ∏ b ∈ Finset.univ.erase b0, (b : κ) ^ (l b : ℕ) :=
        (Finset.mul_prod_erase _ (fun b : Γ => (b : κ) ^ (l b : ℕ)) (Finset.mem_univ b0)).symm
      have e2 : ∏ b : Γ, (b : κ) ^ (Function.update l b0 ⟨((l b0 : ℕ) + k) % p, Nat.mod_lt _ hp⟩ b : ℕ) =
          (i : κ) ^ (((l b0 : ℕ) + k) % p) * ∏ b ∈ Finset.univ.erase b0, (b : κ) ^ (l b : ℕ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b0)]
        congr 1
        · simp [b0]
        · exact Finset.prod_congr rfl fun x hx => by
            simp only [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      have hpow : (i : κ) ^ k * (i : κ) ^ (l b0 : ℕ) =
          ((i : κ) ^ (((l b0 : ℕ) + k) / p)) ^ p * (i : κ) ^ (((l b0 : ℕ) + k) % p) := by
        rw [← pow_add, ← pow_mul', ← pow_add, Nat.div_add_mod, add_comm]
      rw [e1, e2]
      linear_combination (e * ∏ b ∈ Finset.univ.erase b0, (b : κ) ^ (l b : ℕ)) * hpow
    · exact ⟨(i : κ) ^ k * e, Subfield.mul_mem _
        (Subfield.pow_mem _ (jacobianSeries_mem_subfield_of p i.2 hi) k) he, l, by ring⟩

open scoped Classical in
private theorem jacobianSeries_field_E {p : ℕ} [Fact p.Prime] {B : Set κ}
    (hB : IsPBasis p (Subtype.val : B → κ)) (Γ : Finset κ) :
    ∃ E : κ → (Γ → Fin p) → κ, (∀ c l, E c l ∈ jacobianSeries_subfield p B Γ) ∧
      ∀ c, c = ∑ l, E c l * ∏ b : Γ, (b : κ) ^ (l b : ℕ) := by
  classical
  have h : ∀ c : κ, ∃ e : (Γ → Fin p) → κ, (∀ l, e l ∈ jacobianSeries_subfield p B Γ) ∧
      c = ∑ l, e l * ∏ b : Γ, (b : κ) ^ (l b : ℕ) := by
    intro c
    obtain ⟨a, -, rfl⟩ := hB.isPGenerating c
    choose e he l hl using fun μ : B →₀ ℕ => jacobianSeries_monomial_split (p := p) Γ μ
    refine ⟨fun l0 => ∑ μ ∈ a.support.filter (fun μ => l μ = l0), a μ ^ p * e μ, fun l0 => ?_, ?_⟩
    · exact Subfield.sum_mem _ fun μ _ =>
        Subfield.mul_mem _ (jacobianSeries_pow_mem_subfield _ _ _ _) (he μ)
    · unfold PBasis.combination Finsupp.sum
      rw [← Finset.sum_fiberwise a.support l]
      refine Finset.sum_congr rfl fun l0 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      show a μ ^ p * PBasis.monomial Subtype.val μ = _
      rw [hl μ, (Finset.mem_filter.mp hμ).2, mul_assoc]
  choose E hE using h
  exact ⟨E, fun c l => (hE c).1 l, fun c => (hE c).2⟩

open scoped Classical in
private def jacobianSeries_dps {p : ℕ} {Γ : Finset κ} {n : ℕ} (E : κ → (Γ → Fin p) → κ)
    (l : Γ → Fin p) (ν : Fin n → Fin p) (φ : MvPowerSeries (Fin n) κ) : MvPowerSeries (Fin n) κ :=
  fun α => if ∀ i, p ∣ α i then E (MvPowerSeries.coeff (α + jacobianSeries_ex ν) φ) l else 0

open scoped Classical in
private theorem jacobianSeries_coeff_dps {p : ℕ} {Γ : Finset κ} {n : ℕ} (E : κ → (Γ → Fin p) → κ)
    (l : Γ → Fin p) (ν : Fin n → Fin p) (φ : MvPowerSeries (Fin n) κ) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (jacobianSeries_dps E l ν φ) =
      if ∀ i, p ∣ α i then E (MvPowerSeries.coeff (α + jacobianSeries_ex ν) φ) l else 0 :=
  rfl

private def jacobianSeries_T {p : ℕ} {Γ : Finset κ} {n : ℕ} (E : κ → (Γ → Fin p) → κ)
    (l : Γ → Fin p) (ν : Fin n → Fin p) (φ : MvPowerSeries (Fin n) κ) : MvPowerSeries (Fin n) κ :=
  MvPowerSeries.C (∏ b : Γ, (b : κ) ^ (l b : ℕ)) * (∏ i, MvPowerSeries.X i ^ (ν i : ℕ)) *
    jacobianSeries_dps E l ν φ

open scoped Classical in
private theorem jacobianSeries_ps_decomp {p : ℕ} [Fact p.Prime] {Γ : Finset κ} {n : ℕ}
    (E : κ → (Γ → Fin p) → κ) (hE : ∀ c, c = ∑ l, E c l * ∏ b : Γ, (b : κ) ^ (l b : ℕ))
    (φ : MvPowerSeries (Fin n) κ) : φ = ∑ l, ∑ ν : Fin n → Fin p, jacobianSeries_T E l ν φ := by
  ext α
  simp only [map_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (jacobianSeries_res p α)]
  · conv_lhs => rw [hE (MvPowerSeries.coeff α φ)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [jacobianSeries_T, mul_assoc, MvPowerSeries.coeff_C_mul, jacobianSeries_prod_X_pow_ps,
      MvPowerSeries.coeff_monomial_mul, if_pos (jacobianSeries_res_le α), one_mul,
      jacobianSeries_coeff_dps, if_pos (jacobianSeries_res_dvd α),
      tsub_add_cancel_of_le (jacobianSeries_res_le α), mul_comm]
  · intro ν _ hν
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [jacobianSeries_T, mul_assoc, MvPowerSeries.coeff_C_mul, jacobianSeries_prod_X_pow_ps,
      MvPowerSeries.coeff_monomial_mul]
    split_ifs with h1
    · rw [one_mul, jacobianSeries_coeff_dps,
        if_neg (fun h2 => hν (jacobianSeries_res_unique h1 h2)), mul_zero]
    · rw [mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem jacobianSeries_monomial_mem {p : ℕ} {F : Subfield κ} {n m : ℕ} (γ : Fin m →₀ ℕ)
    (D : MvPowerSeries (Fin n) κ) (hγ : ∀ j, p ∣ γ j) (hD : D ∈ jacobianSeries_psSub p F n) :
    MvPolynomial.monomial γ D ∈ jacobianSeries_sub p F n m := by
  classical
  rw [jacobianSeries_mem_sub]
  intro β
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · exact ⟨fun _ => by rw [← h]; exact hγ, hD⟩
  · exact ⟨fun h' => absurd rfl h', Subring.zero_mem _⟩

private theorem jacobianSeries_dps_mem {p : ℕ} {B : Set κ} {Γ : Finset κ} {n : ℕ}
    (E : κ → (Γ → Fin p) → κ) (hEF : ∀ c l, E c l ∈ jacobianSeries_subfield p B Γ)
    (l : Γ → Fin p) (ν : Fin n → Fin p) (φ : MvPowerSeries (Fin n) κ) :
    jacobianSeries_dps E l ν φ ∈ jacobianSeries_psSub p (jacobianSeries_subfield p B Γ) n := by
  rw [jacobianSeries_mem_psSub]
  intro α
  rw [jacobianSeries_coeff_dps]
  split_ifs with h
  · exact ⟨hEF _ _, fun _ => h⟩
  · exact ⟨Subfield.zero_mem _, fun h' => absurd rfl h'⟩

open scoped Classical in
private def jacobianSeries_S {p : ℕ} [Fact p.Prime] {Γ : Finset κ} {n m : ℕ}
    (E : κ → (Γ → Fin p) → κ) (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (l : Γ → Fin p) (ν : Fin n → Fin p) (ν' : Fin m → Fin p) :
    MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) :=
  ∑ β ∈ f.support.filter (fun β => jacobianSeries_res p β = ν'),
    MvPolynomial.monomial (β - jacobianSeries_ex ν') (jacobianSeries_dps E l ν (MvPolynomial.coeff β f))

private theorem jacobianSeries_monomial_eq {p : ℕ} {Γ : Finset κ} {n m : ℕ} (l : Γ → Fin p)
    (ν : Fin n → Fin p) (ν' : Fin m → Fin p) :
    jacobianSeries_monomial (l, ν, ν') =
      MvPolynomial.C (MvPowerSeries.C (∏ b : Γ, (b : κ) ^ (l b : ℕ)) *
        ∏ i, MvPowerSeries.X i ^ (ν i : ℕ)) * MvPolynomial.monomial (jacobianSeries_ex ν') 1 := by
  unfold jacobianSeries_monomial
  simp only [map_mul, map_prod, map_pow]
  rw [jacobianSeries_prod_X_pow_poly]

open scoped Classical in

theorem jacobianSeries_generation {p : ℕ} [Fact p.Prime] [CharP κ p] {B : Set κ}
    (hB : IsPBasis p (Subtype.val : B → κ)) (Γ : Finset κ) (hΓ : (Γ : Set κ) ⊆ B) (n m : ℕ)
    (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) :
    ∃ s : ((Γ → Fin p) × (Fin n → Fin p) × (Fin m → Fin p)) → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ),
      (∀ μ, s μ ∈ jacobianSeries_sub p (jacobianSeries_subfield p B Γ) n m) ∧
      f = ∑ μ, s μ * jacobianSeries_monomial μ := by
  obtain ⟨E, hEF, hE⟩ := jacobianSeries_field_E hB Γ
  refine ⟨fun μ => jacobianSeries_S E f μ.1 μ.2.1 μ.2.2, fun μ => ?_, ?_⟩
  · exact Subring.sum_mem _ fun β hβ => jacobianSeries_monomial_mem _ _
      (fun j => by rw [← (Finset.mem_filter.mp hβ).2]; exact jacobianSeries_res_dvd β j)
      (jacobianSeries_dps_mem E hEF _ _ _)
  · have key : ∀ l ν ν', jacobianSeries_S E f l ν ν' * jacobianSeries_monomial (l, ν, ν') =
        ∑ β ∈ f.support.filter (fun β => jacobianSeries_res p β = ν'),
          MvPolynomial.monomial β (jacobianSeries_T E l ν (MvPolynomial.coeff β f)) := by
      intro l ν ν'
      rw [jacobianSeries_monomial_eq, jacobianSeries_S, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hle : jacobianSeries_ex ν' ≤ β := by
        rw [← (Finset.mem_filter.mp hβ).2]
        exact jacobianSeries_res_le β
      rw [MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, tsub_add_cancel_of_le hle,
        mul_one, mul_comm]
      rfl
    symm
    calc (∑ μ : (Γ → Fin p) × (Fin n → Fin p) × (Fin m → Fin p),
          jacobianSeries_S E f μ.1 μ.2.1 μ.2.2 * jacobianSeries_monomial μ)
        = ∑ l : Γ → Fin p, ∑ ν : Fin n → Fin p, ∑ ν' : Fin m → Fin p,
            ∑ β ∈ f.support.filter (fun β => jacobianSeries_res p β = ν'),
              MvPolynomial.monomial β (jacobianSeries_T E l ν (MvPolynomial.coeff β f)) := by
          simp only [Fintype.sum_prod_type, key]
      _ = ∑ l : Γ → Fin p, ∑ ν : Fin n → Fin p, ∑ β ∈ f.support,
              MvPolynomial.monomial β (jacobianSeries_T E l ν (MvPolynomial.coeff β f)) := by
          simp only [Finset.sum_fiberwise]
      _ = ∑ l : Γ → Fin p, ∑ β ∈ f.support, ∑ ν : Fin n → Fin p,
              MvPolynomial.monomial β (jacobianSeries_T E l ν (MvPolynomial.coeff β f)) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ β ∈ f.support, ∑ l : Γ → Fin p, ∑ ν : Fin n → Fin p,
              MvPolynomial.monomial β (jacobianSeries_T E l ν (MvPolynomial.coeff β f)) :=
          Finset.sum_comm
      _ = ∑ β ∈ f.support, MvPolynomial.monomial β
              (∑ l : Γ → Fin p, ∑ ν : Fin n → Fin p, jacobianSeries_T E l ν (MvPolynomial.coeff β f)) := by
          simp only [map_sum]
      _ = ∑ β ∈ f.support, MvPolynomial.monomial β (MvPolynomial.coeff β f) :=
          Finset.sum_congr rfl fun β _ => by rw [← jacobianSeries_ps_decomp E hE]
      _ = f := f.as_sum.symm

end Series

end Excellent

end LargeCharacteristic

end
