import Desingularization.LogResolution.UniformizationStates.ValuationDistanceBounds
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma isSeparable_of_le {F E : IntermediateField k K} (h : F ≤ E) {x : K} (hs : IsSeparable F x) :
    IsSeparable E x := by
  have hint := hs.isIntegral
  have hdvd : minpoly E x ∣ (minpoly F x).map (inclusion h).toRingHom := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_map]
    have : (algebraMap E K).comp (inclusion h).toRingHom = algebraMap F K := rfl
    rw [this, ← aeval_def, minpoly.aeval]
  exact Polynomial.Separable.of_dvd ((show (minpoly F x).Separable from hs).map) hdvd

lemma mem_of_isSeparable_of_pow_mem {p : ℕ} [Fact p.Prime] [CharP K p] (E : IntermediateField k K) (x : K)
    (hs : IsSeparable E x) (hp : x ^ p ∈ E) : x ∈ E := by
  have hint : IsIntegral E x := hs.isIntegral
  set m := minpoly E x
  have hdvd : m ∣ X ^ p - C (⟨x ^ p, hp⟩ : E) := by
    apply minpoly.dvd
    simp
  have hmap : m.map (algebraMap E K) ∣ (X - C x) ^ p := by
    have := Polynomial.map_dvd (algebraMap E K) hdvd
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at this
    have e : (X - C x) ^ p = X ^ p - C (algebraMap E K ⟨x ^ p, hp⟩) := by
      rw [sub_pow_char, ← C_pow]; rfl
    rwa [e]
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow (prime_X_sub_C x) p).1 hmap
  have heq : m.map (algebraMap E K) = (X - C x) ^ i :=
    eq_of_monic_of_associated ((minpoly.monic hint).map _) ((monic_X_sub_C x).pow i) hassoc
  have hsep : ((X - C x) ^ i).Separable := heq ▸ (show m.Separable from hs).map
  have hdeg : m.natDegree = i := by
    have := congrArg natDegree heq
    rwa [natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
  have hi0 : i ≠ 0 := by
    rw [← hdeg]; exact (minpoly.natDegree_pos hint).ne'
  have hi1 := (hsep.of_pow (not_isUnit_X_sub_C x) hi0).2
  have : m.natDegree = 1 := hdeg.trans hi1
  obtain ⟨y, hy⟩ := (minpoly.natDegree_eq_one_iff).mp this
  rw [← hy]; exact y.2

noncomputable def distToIntermediateField (v : Valuation K ℝ≥0) (E : IntermediateField k K) (x : K) : ℝ≥0 :=
  ⨅ h : E, v (x - h)

variable (v : Valuation K ℝ≥0)

lemma distToIntermediateField_le (E : IntermediateField k K) (x h : K) (hh : h ∈ E) : distToIntermediateField v E x ≤ v (x - h) :=
  ciInf_le (OrderBot.bddBelow _) (⟨h, hh⟩ : E)

lemma le_distToIntermediateField (E : IntermediateField k K) (x : K) (r : ℝ≥0) (hb : ∀ h ∈ E, r ≤ v (x - h)) :
    r ≤ distToIntermediateField v E x :=
  le_ciInf fun h => hb h h.2

variable {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (f : K →ₐ[k] Ω)
  (hf : ∀ a, w (f a) = v a)
include hf

lemma valDist_map (E : IntermediateField k K) (x : K) :
    LocalMonomialization.valDist w (f x) (E.map f) = distToIntermediateField v E x := by
  apply le_antisymm
  · apply le_distToIntermediateField; intro h hh
    rw [← hf, map_sub]
    exact ciInf_le (OrderBot.bddBelow _) (⟨f h, (mem_map E).2 ⟨h, hh, rfl⟩⟩ : E.map f)
  · apply le_ciInf; rintro ⟨c, hc⟩
    obtain ⟨h, hh, rfl⟩ := (mem_map E).1 hc
    show distToIntermediateField v E x ≤ w (f x - f h)
    rw [← map_sub, hf]; exact distToIntermediateField_le v E x h hh

lemma valuation_coeff_mul_pow_le_of_distToIntermediateField [IsAlgClosed Ω] {p : ℕ} (h4 : LocalMonomialization.PurelyInsepDistBound k Ω w p) (E : IntermediateField k K) (τ : K)
    (hτp : τ ^ p ∈ E) (hpos : 0 < distToIntermediateField v E τ) (c' : ℝ≥0) (hc : 1 ≤ c')
    (hρ : v τ ≤ c' * distToIntermediateField v E τ) (G : Polynomial E) (hG : G.natDegree < p) (j : ℕ) :
    v (G.coeff j : K) * v τ ^ j ≤ c' ^ (p - 1) * v (aeval τ G) := by
  set E' := E.map f
  have hzp : f τ ^ p ∈ E' := by rw [← map_pow]; exact (mem_map E).2 ⟨_, hτp, rfl⟩
  have hz : f τ ∉ E' := by
    intro hz
    have h1 : LocalMonomialization.valDist w (f τ) E' ≤ w (f τ - f τ) :=
      ciInf_le (OrderBot.bddBelow _) (⟨f τ, hz⟩ : E')
    rw [sub_self, map_zero, valDist_map v w f hf] at h1
    exact absurd (le_antisymm h1 zero_le) hpos.ne'
  have hρ' : w (f τ) ≤ c' * LocalMonomialization.valDist w (f τ) E' := by rw [valDist_map v w f hf, hf]; exact hρ
  let φ : E →+* E' := (equivMap E f).toAlgHom.toRingHom
  have hφ : Function.Injective φ := (equivMap E f).injective
  have hdeg : (G.map φ).natDegree = G.natDegree := natDegree_map_eq_of_injective hφ G
  have key := valuation_coeff_mul_pow_le_of_valDist w h4 E' (f τ) hzp hz c' hc hρ' (G.map φ) (by rw [hdeg]; exact hG) j
  have hcoef : ((G.map φ).coeff j : Ω) = f (G.coeff j) := by
    rw [coeff_map]; rfl
  have hev : aeval (f τ) (G.map φ) = f (aeval τ G) := by
    rw [aeval_def, eval₂_map, aeval_def,
      show f (eval₂ (algebraMap E K) τ G) = (f : K →+* Ω) (eval₂ (algebraMap E K) τ G) from rfl,
      Polynomial.hom_eval₂]
    rfl
  rw [hcoef, hev, hf, hf, hf] at key
  exact key

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor
