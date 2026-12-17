import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.RootResidueLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.IntegralValuationBounds.ValuationLeOne
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.GaloisPGroup

theorem isPGroup_of_card {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∀ g : G, orderOf g ≠ ℓ) : IsPGroup p G := by
  intro g
  have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.one_lt.ne'
  by_cases hm1 : m = 1
  · refine ⟨a, ?_⟩
    rw [← orderOf_dvd_iff_pow_eq_one, he, hm1, mul_one]
  · obtain ⟨ℓ, hℓ, hℓm⟩ := Nat.exists_prime_and_dvd hm1
    have hℓp : ℓ ≠ p := by rintro rfl; exact hm hℓm
    have hdvd : ℓ ∣ orderOf g := he ▸ dvd_mul_of_dvd_right hℓm _
    exact absurd (orderOf_pow_orderOf_div hn hdvd) (h ℓ hℓ hℓp _)

theorem exists_lagrangeResolvent {F K : Type*} [Field F] [Field K] [Algebra F K] (σ : K ≃ₐ[F] K) (ℓ : ℕ)
    (hσ : σ ^ ℓ = 1) (z : K) (hz : IsPrimitiveRoot z ℓ) (hzσ : σ z = z) (hℓ : (ℓ : K) ≠ 0)
    (θ : K) (hθ : σ θ ≠ θ) : ∃ α : K, α ≠ 0 ∧ ∃ j, 0 < j ∧ j < ℓ ∧ z ^ j * σ α = α := by
  classical
  set v : ℕ → K := fun j => ∑ i ∈ Finset.range ℓ, z ^ (j * i) * (σ ^ i) θ with hv
  have heig : ∀ j, z ^ j * σ (v j) = v j := by
    intro j
    set f : ℕ → K := fun i => z ^ (j * i) * (σ ^ i) θ with hf
    have hσv : z ^ j * σ (v j) = ∑ i ∈ Finset.range ℓ, f (i + 1) := by
      simp only [hv, map_sum, map_mul, map_pow, hzσ, Finset.mul_sum, hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ' σ i, AlgEquiv.mul_apply, mul_add, mul_one, pow_add]; ring
    have hfl : f ℓ = f 0 := by
      show z ^ (j * ℓ) * (σ ^ ℓ) θ = z ^ (j * 0) * (σ ^ 0) θ
      rw [hσ, mul_zero, pow_zero, pow_zero, mul_comm j ℓ, pow_mul, hz.pow_eq_one, one_pow]
    have h1 := Finset.sum_range_succ f ℓ
    have h2 := Finset.sum_range_succ' f ℓ
    rw [hσv]
    show _ = ∑ i ∈ Finset.range ℓ, f i
    linear_combination h2.symm.trans h1 + hfl
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; exact hℓ Nat.cast_zero)
  have hsum : ∑ j ∈ Finset.range ℓ, v j = (ℓ : K) * θ := by
    simp only [hv]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      rw [← Finset.sum_mul]
      have hzi : z ^ i ≠ 1 := hz.pow_ne_one_of_pos_of_lt hi0
        (Finset.mem_range.mp hi)
      have hg : ∑ j ∈ Finset.range ℓ, z ^ (j * i) = 0 := by
        have hgm := geom_sum_mul (z ^ i) ℓ
        rw [← pow_mul, mul_comm i ℓ, pow_mul, hz.pow_eq_one, one_pow, sub_self] at hgm
        have := (mul_eq_zero.mp hgm).resolve_right (sub_ne_zero.mpr hzi)
        rw [← this]; refine Finset.sum_congr rfl fun j _ => ?_; rw [← pow_mul, mul_comm]
      rw [hg, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hℓpos) h
  by_contra hno
  push Not at hno
  have hzero : ∀ j, 0 < j → j < ℓ → v j = 0 := by
    intro j hj hjl
    by_contra hne
    exact hno (v j) hne j hj hjl (heig j)
  have hv0 : v 0 = (ℓ : K) * θ := by
    rw [← hsum, Finset.sum_eq_single 0]
    · intro j hj hj0; exact hzero j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj)
    · intro h; exact absurd (Finset.mem_range.mpr hℓpos) h
  have hfix := heig 0
  rw [pow_zero, one_mul, hv0, map_mul, map_natCast] at hfix
  exact hθ (mul_left_cancel₀ hℓ hfix)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.GaloisPGroup

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.GaloisPGroup
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem natCast_le (_hw : trivialValuation k Ω w) (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (by simp))

theorem natCast_eq {p : ℕ} [CharP k p] [Fact p.Prime] (_hw : trivialValuation k Ω w) (n : ℕ) (hn : ¬ p ∣ n) :
    w (n : Ω) = 1 := by
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_natCast_eq_one p n (fun h => hn ((CharP.cast_eq_zero_iff Ω p n).mp h))

theorem valuation_algEquiv_eq (E : IntermediateField k Ω) (hG : HasIsomorphicValueGroup w E) (M : IntermediateField E Ω)
    [FiniteDimensional E M] (σ : M ≃ₐ[E] M) (x : M) : w ((σ x : M) : Ω) = w (x : Ω) := by
  have hxi : IsIntegral E (x : Ω) := (IsIntegral.of_finite E x).algebraMap (B := Ω)
  apply hG _ _ hxi
  have h1 : minpoly E (x : Ω) = minpoly E x := minpoly.algebraMap_eq (algebraMap M Ω).injective x
  rw [h1]
  have h2 : aeval ((σ x : M) : Ω) (minpoly E x) = algebraMap M Ω (aeval (σ x) (minpoly E x)) :=
    aeval_algebraMap_apply Ω (σ x) (minpoly E x)
  rw [h2, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]

theorem valuation_sub_one {η : Ω} {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (hwℓ : w (ℓ : Ω) = 1) (hη : η ^ ℓ = 1)
    (hη1 : η ≠ 1) : w (η - 1) = 1 := by
  have hwη : w η = 1 := (pow_eq_one_iff_of_nonneg zero_le hℓ0).mp (by rw [← map_pow, hη, map_one])
  have hle : ∀ i, w (η ^ i - 1) ≤ w (η - 1) := by
    intro i
    rw [← geom_sum_mul, map_mul]
    have : w (∑ j ∈ Finset.range i, η ^ j) ≤ 1 :=
      w.map_sum_le (fun j _ => by rw [map_pow, hwη, one_pow])
    calc _ ≤ 1 * w (η - 1) := mul_le_mul_of_nonneg_right this zero_le
      _ = _ := one_mul _
  have hgeom : ∑ i ∈ Finset.range ℓ, η ^ i = 0 := by
    have h := geom_sum_mul η ℓ
    rw [hη, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hη1)
  have hsum : (ℓ : Ω) = - ∑ i ∈ Finset.range ℓ, (η ^ i - 1) := by
    rw [Finset.sum_sub_distrib, hgeom]; simp
  have h1 : w (ℓ : Ω) ≤ w (η - 1) := by
    rw [hsum, Valuation.map_neg]; exact w.map_sum_le (fun i _ => hle i)
  have h2 : w (η - 1) ≤ 1 := by
    calc w (η - 1) ≤ max (w η) (w 1) := w.map_sub _ _
      _ = 1 := by rw [hwη, map_one, max_self]
  exact le_antisymm h2 (hwℓ ▸ h1)

theorem exists_root_mem [IsAlgClosed Ω] (E : IntermediateField k Ω) (hG : HasIsomorphicValueGroup w E)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (hwℓ : w (ℓ : Ω) = 1) : ∃ ζ ∈ E, IsPrimitiveRoot ζ ℓ := by
  have hℓΩ : (ℓ : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hwℓ; exact zero_ne_one hwℓ
  have : NeZero (ℓ : Ω) := ⟨hℓΩ⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω ℓ
  have hwζ : w ζ = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le hℓ0).mp (by rw [← map_pow, hζ.pow_eq_one, map_one])
  obtain ⟨c, hcE, hc⟩ := hres (X ^ ℓ - C 1) (monic_X_pow_sub_C _ hℓ0)
    (fun i => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      refine ⟨?_, ?_⟩ <;> split_ifs <;>
        simp)
    ζ (by simp [hζ.pow_eq_one])
    (by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
        eval_pow, eval_X, eval_natCast, map_natCast]
      rw [map_mul, map_pow, hwζ, one_pow, mul_one]
      simpa using hwℓ)
  have hint : IsIntegral E ζ :=
    ⟨X ^ ℓ - C 1, monic_X_pow_sub_C _ hℓ0, by simp [hζ.pow_eq_one]⟩
  set f := minpoly E ζ with hf
  have hℓE : (ℓ : E) ≠ 0 := by
    intro h; apply hℓΩ; have := congrArg (algebraMap E Ω) h; simpa using this
  have hdvd : f ∣ X ^ ℓ - C 1 := minpoly.dvd E ζ (by simp [hζ.pow_eq_one])
  have hsep : f.Separable := (separable_X_pow_sub_C (1 : E) hℓE one_ne_zero).of_dvd hdvd
  have hf0 : f ≠ 0 := minpoly.ne_zero hint
  have hall : ∀ η ∈ (f.map (algebraMap E Ω)).roots, η = ζ := by
    intro η hη
    have hη0 : aeval η f = 0 := by
      rw [mem_roots_map hf0] at hη; simpa [aeval_def] using hη
    have hηℓ : η ^ ℓ = 1 := by
      obtain ⟨q, hq⟩ := hdvd
      have := congrArg (aeval η) hq
      rw [map_mul, hη0, zero_mul] at this
      simpa [sub_eq_zero] using this
    have hc' : (c : Ω) = algebraMap E Ω ⟨c, hcE⟩ := rfl
    have hwη : w (η - c) = w (ζ - c) := by
      refine hG (ζ - c) (η - c) (hint.sub (isIntegral_algebraMap (x := (⟨c, hcE⟩ : E)))) ?_
      rw [hc', minpoly.sub_algebraMap, aeval_comp]
      simpa using hη0
    by_contra hne
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hℓ0
    have hu : (η * ζ⁻¹) ^ ℓ = 1 := by rw [mul_pow, inv_pow, hηℓ, hζ.pow_eq_one, inv_one, one_mul]
    have hu1 : η * ζ⁻¹ ≠ 1 := by
      intro h; apply hne; rw [mul_inv_eq_one₀ hζ0] at h; exact h
    have h1 := valuation_sub_one hℓ0 hwℓ hu hu1
    have heq : η - ζ = ζ * (η * ζ⁻¹ - 1) := by field_simp
    have hw1 : w (η - ζ) = 1 := by rw [heq, map_mul, hwζ, h1, one_mul]
    have hlt : w (η - ζ) < 1 := by
      have : η - ζ = (η - c) - (ζ - c) := by ring
      rw [this]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (hwη ▸ hc) hc)
    exact absurd hw1 hlt.ne
  classical
  have hcard : (f.map (algebraMap E Ω)).roots.card = f.natDegree :=
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective f (algebraMap E Ω).injective
  have hnd := nodup_roots (hsep.map (f := algebraMap E Ω))
  have hcount : Multiset.count ζ (f.map (algebraMap E Ω)).roots =
      (f.map (algebraMap E Ω)).roots.card := Multiset.count_eq_card.mpr (fun η hη => (hall η hη).symm)
  have hle : f.natDegree ≤ 1 := by
    rw [← hcard, ← hcount]; exact (Multiset.nodup_iff_count_le_one.mp hnd) ζ
  have hpos := minpoly.natDegree_pos hint
  have hdeg : f.degree = 1 := by
    rw [degree_eq_natDegree hf0, show f.natDegree = 1 from le_antisymm hle hpos]; rfl
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one E ζ hdeg
  exact ⟨ζ, hy ▸ y.2, hζ⟩

theorem galoisGroup_isPGroup [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω] {p : ℕ} [hpf : Fact p.Prime] [CharP k p]
    (hw : trivialValuation k Ω w) (E : IntermediateField k Ω) (hG : HasIsomorphicValueGroup w E)
    (hdiv : ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    (M : IntermediateField E Ω) [FiniteDimensional E M] : IsPGroup p (M ≃ₐ[E] M) := by
  have hp := hpf.out
  refine isPGroup_of_card hp fun ℓ hℓ hℓp σ hσ => ?_
  have hwℓ : w (ℓ : Ω) = 1 := natCast_eq hw ℓ (fun h =>
    hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm)
  have hℓΩ : (ℓ : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hwℓ; exact zero_ne_one hwℓ
  obtain ⟨ζ, hζE, hζ⟩ := exists_root_mem E hG hres hℓ.ne_zero hwℓ
  have hζ' : IsPrimitiveRoot (⟨ζ, hζE⟩ : E) ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap E Ω) hζ (algebraMap E Ω).injective
  set z : M := algebraMap E M ⟨ζ, hζE⟩ with hz
  have hzσ : σ z = z := σ.commutes _
  have hzp : IsPrimitiveRoot z ℓ := hζ'.map_of_injective (algebraMap E M).injective
  have hℓM : (ℓ : M) ≠ 0 := by
    intro h; apply hℓΩ; have := congrArg (algebraMap M Ω) h; simpa using this
  have hσ1 : σ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hσ; exact hℓ.one_lt.ne hσ
  obtain ⟨θ, hθ⟩ : ∃ θ, σ θ ≠ θ := by
    by_contra h; push Not at h; exact hσ1 (AlgEquiv.ext h)
  obtain ⟨α, hα0, j, hj0, hjℓ, hαe⟩ :=
    exists_lagrangeResolvent σ ℓ (hσ ▸ pow_orderOf_eq_one σ) z hzp hzσ hℓM θ hθ
  have hαi : IsIntegral E (α : Ω) := (IsIntegral.of_finite E α).algebraMap (B := Ω)
  have hα0' : (α : Ω) ≠ 0 := by simpa using hα0
  obtain ⟨m, hmℓ, c, hcE, hc⟩ := approx_pow E hG hp (natCast_le hw) (natCast_eq hw) hres hdiv hℓ hℓp
    (α : Ω) hαi hα0'
  set β : M := α ^ m with hβ
  have hβe : z ^ (j * m) * σ β = β := by
    rw [hβ, map_pow, pow_mul, ← mul_pow, hαe]
  set cM : M := algebraMap E M ⟨c, hcE⟩ with hcM
  have hcMΩ : (cM : Ω) = c := rfl
  have hσc : σ cM = cM := σ.commutes _
  have hβc : w ((β : Ω) - c) < w c := by rw [hβ]; push_cast; exact hc
  have hσβc : w (((σ β : M) : Ω) - c) < w c := by
    have := valuation_algEquiv_eq E hG M σ (β - cM)
    rw [map_sub, hσc] at this
    push_cast at this
    rw [hcMΩ] at this
    rw [this]; exact hβc
  have hwβ : w (β : Ω) = w c := Valuation.map_eq_of_sub_lt _ hβc
  have hwσβ : w ((σ β : M) : Ω) = w c := by rw [valuation_algEquiv_eq E hG M σ β, hwβ]
  have hdiff : w (((z : Ω) ^ (j * m) - 1) * ((σ β : M) : Ω)) < w c := by
    have : ((z : Ω) ^ (j * m) - 1) * ((σ β : M) : Ω) = ((β : Ω) - c) - (((σ β : M) : Ω) - c) := by
      have h := congrArg (fun x : M => (x : Ω)) hβe
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h
      rw [← h]; ring
    rw [this]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hβc hσβc)
  rw [map_mul, hwσβ] at hdiff
  have hlt : w ((z : Ω) ^ (j * m) - 1) < 1 := by
    by_contra h; push Not at h
    exact absurd hdiff (not_lt.mpr (le_mul_of_one_le_left zero_le h))
  have hzΩ : (z : Ω) = ζ := rfl
  have hne : ζ ^ (j * m) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    rw [hζ.pow_eq_one_iff_dvd] at h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact absurd (Nat.le_of_dvd hj0 h) (not_le.mpr hjℓ)
    · exact hmℓ h
  have := valuation_sub_one hℓ.ne_zero hwℓ
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) (sub_ne_zero.mp hne)
  rw [hzΩ, this] at hlt
  exact lt_irrefl _ hlt

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.GaloisPGroup
