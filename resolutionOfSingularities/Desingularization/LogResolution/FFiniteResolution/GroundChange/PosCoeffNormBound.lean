import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace PositiveCoeffNormBound

section
variable {F R : Type*} [NormedField F] [IsUltrametricDist F] [CommRing R]
  (ψ : F →+* PowerSeries F) (al : R →+* F)

def PosCoeffNormLE (ρ : ℝ) (x : R) : Prop := ∀ m : ℕ, 0 < m → ‖coeff m (ψ (al x))‖ ≤ ρ

variable {ψ al}

theorem posCoeffNormLE_mul (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖) (hal : ∀ c, ‖al c‖ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {x y : R} (hx : PosCoeffNormLE ψ al ρ x) (hy : PosCoeffNormLE ψ al ρ y) : PosCoeffNormLE ψ al ρ (x * y) := by
  intro m hm
  rw [map_mul, map_mul, coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun ab hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [norm_mul]
  have h1 : ∀ a, ‖coeff a (ψ (al x))‖ ≤ 1 := fun a => (hle _ a).trans (hal x)
  have h2 : ∀ a, ‖coeff a (ψ (al y))‖ ≤ 1 := fun a => (hle _ a).trans (hal y)
  rcases Nat.eq_zero_or_pos ab.1 with h0 | h0
  · have : 0 < ab.2 := by omega
    calc ‖coeff ab.1 (ψ (al x))‖ * ‖coeff ab.2 (ψ (al y))‖ ≤ 1 * ρ :=
          mul_le_mul (h1 _) (hy _ this) (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  · calc ‖coeff ab.1 (ψ (al x))‖ * ‖coeff ab.2 (ψ (al y))‖ ≤ ρ * 1 :=
          mul_le_mul (hx _ h0) (h2 _) (norm_nonneg _) hρ
      _ = ρ := mul_one ρ

theorem posCoeffNormLE_one {ρ : ℝ} (hρ : 0 ≤ ρ) : PosCoeffNormLE ψ al ρ 1 := by
  intro m hm
  rw [map_one, map_one, coeff_one, if_neg (by omega), norm_zero]
  exact hρ

theorem posCoeffNormLE_of_mem_closure (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖) (hal : ∀ c, ‖al c‖ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {S : Set R} (hS : ∀ s ∈ S, PosCoeffNormLE ψ al ρ s) :
    ∀ x ∈ Submonoid.closure S, PosCoeffNormLE ψ al ρ x := by
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem s hs => exact hS s hs
  | one => exact posCoeffNormLE_one hρ
  | mul a b _ _ ha hb => exact posCoeffNormLE_mul hle hal hρ hρ1 ha hb

end

section
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_sum_closure_mul_pow_of_isPBasis {b : ι → R} (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p b) (N : ℕ) (f : R) :
    ∃ (α : Type) (_ : Fintype α) (w c : α → R), (∀ l, w l ∈ Submonoid.closure (Set.range b)) ∧
      f = ∑ l, w l * c l ^ p ^ N := by
  induction N with
  | zero => exact ⟨Unit, inferInstance, fun _ => 1, fun _ => f, fun _ => Submonoid.one_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨α, hα, w, c, hw, hf⟩ := ih
    choose a ha using fun l => (hb (c l)).exists
    refine ⟨α × (ι → Fin p), inferInstance, fun lI => w lI.1 * (∏ i, b i ^ (lI.2 i : ℕ)) ^ p ^ N,
      fun lI => a lI.1 lI.2, fun lI => ?_, ?_⟩
    · refine Submonoid.mul_mem _ (hw _) (Submonoid.pow_mem _ (Submonoid.prod_mem _ fun i _ =>
        Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_range_self i)) _) _)
    · rw [hf, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ha l, sum_pow_char_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_succ', mul_assoc]

end

section
variable {F R : Type*} [NormedField F] [IsUltrametricDist F] [CommRing R] {p : ℕ} [Fact p.Prime]
  [CharP F p] {ψ : F →+* PowerSeries F} {al : R →+* F}

theorem norm_coeff_sum_mul_pow_le (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖) (hal : ∀ c, ‖al c‖ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {α : Type} [Fintype α] (w c : α → R) (hw : ∀ l, PosCoeffNormLE ψ al ρ (w l)) (N m : ℕ) (hm : 0 < m)
    (hmN : m < p ^ N) : ‖coeff m (ψ (al (∑ l, w l * c l ^ p ^ N)))‖ ≤ ρ := by
  have : CharP (PowerSeries F) p := charP_of_injective_ringHom (f := PowerSeries.C (R := F))
    PowerSeries.C_injective p
  rw [map_sum, map_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun l _ => ?_
  set g := ψ (al (c l))
  have hg := eq_X_mul_shift_add_const g
  have hpow : g ^ p ^ N = X ^ p ^ N * (mk fun n => coeff (n + 1) g) ^ p ^ N + C (coeff 0 g ^ p ^ N) := by
    conv_lhs => rw [hg]
    rw [add_pow_char_pow, mul_pow]
    simp only [map_pow, coeff_zero_eq_constantCoeff_apply]
  rw [map_mul, map_mul, map_pow, map_pow]
  change ‖coeff m (ψ (al (w l)) * g ^ p ^ N)‖ ≤ ρ
  rw [hpow, mul_add, map_add, coeff_mul_C, mul_left_comm, coeff_X_pow_mul', if_neg (by omega), zero_add, norm_mul,
    norm_pow]
  have h0 : ‖coeff 0 g‖ ≤ 1 := (hle _ 0).trans (hal _)
  calc ‖coeff m (ψ (al (w l)))‖ * ‖coeff 0 g‖ ^ p ^ N ≤ ρ * 1 :=
        mul_le_mul (hw l m hm) (pow_le_one₀ (norm_nonneg _) h0) (by positivity) hρ
    _ = ρ := mul_one ρ

theorem posCoeffNormLE_of_isPBasis [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → R}
    (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p b) (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖) (hal : ∀ c, ‖al c‖ ≤ 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hgen : ∀ i, PosCoeffNormLE ψ al ρ (b i)) : ∀ x, PosCoeffNormLE ψ al ρ x := by
  intro x m hm
  obtain ⟨α, hα, w, c, hw, hx⟩ := exists_sum_closure_mul_pow_of_isPBasis hb m x
  rw [hx]
  exact norm_coeff_sum_mul_pow_le hle hal hρ w c (fun l => posCoeffNormLE_of_mem_closure hle hal hρ hρ1
    (by rintro _ ⟨i, rfl⟩; exact hgen i) _ (hw l)) m m hm (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)

end
end PositiveCoeffNormBound

namespace PositiveCoeffNormBound
section
variable {p : ℕ} [hp : Fact p.Prime]

theorem card_eq_of_le_of_pow_mem {K : Type u} [Field K] [CharP K p] {A B : Subfield K} (hAB : A ≤ B) (a : ℕ)
    (hq : ∀ c ∈ B, c ^ p ^ a ∈ A) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {sA : ι → A} {sB : ι' → B} (hA : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p sA) (hB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p sB) :
    Fintype.card ι = Fintype.card ι' := by
  classical
  let _ : Algebra A B := (Subfield.inclusion hAB).toAlgebra
  have hmap : ∀ c : A, ((algebraMap A B c : B) : K) = c := fun _ => rfl
  have hint : Algebra.IsIntegral A B := ⟨fun x => by
    refine ⟨Polynomial.X ^ p ^ a - Polynomial.C ⟨(x : K) ^ p ^ a, hq _ x.2⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    exact Subtype.ext (by rw [hmap]; rfl)⟩
  have hfg : Algebra.adjoin A (Set.range sB) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    obtain ⟨α, hα, w, c, hw, hf⟩ := exists_sum_closure_mul_pow_of_isPBasis hB a f
    rw [hf]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
    · exact (Submonoid.closure_le (S := (Algebra.adjoin A (Set.range sB)).toSubmonoid)).2
        Algebra.subset_adjoin (hw l)
    · have : c l ^ p ^ a = algebraMap A B ⟨((c l : B) : K) ^ p ^ a, hq _ (c l).2⟩ :=
        Subtype.ext (by rw [hmap]; rfl)
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
  have : Algebra.FiniteType A B := ⟨⟨Finset.univ.image sB, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hfg]⟩⟩
  have : Module.Finite A B := Algebra.IsIntegral.finite
  have hA' := Desingularization.LogResolution.PBasisDegree.PDegree.finrank_frobeniusFieldRange_of_isPBasis p sA hA
  have : FiniteDimensional (Desingularization.LogResolution.PBasisDegree.PDegree.frobeniusFieldRange p A) A := hA'.1
  have h2 := Desingularization.LogResolution.PBasisDegree.PDegree.finrank_frobeniusFieldRange_eq_of_finiteDimensional (K := A) (M := B) p (Fintype.card ι) hA'.2
  have h3 := (Desingularization.LogResolution.PBasisDegree.PDegree.finrank_frobeniusFieldRange_of_isPBasis p sB hB).2
  exact Nat.pow_right_injective hp.out.two_le (h2.2.symm.trans h3)

theorem mem_range_of_apply_mem_of_isPBasis {K : Type u} [Field K] [CharP K p] {n : ℕ} {t : Fin n → K}
    (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) {B : Subfield K} {e : ℕ} {sB : Fin e → B} (hB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p sB)
    (g : Fin e → Fin n) (hg : ∀ i, (sB i : K) = t (g i)) (m : Fin n) (hm : t m ∈ B) : m ∈ Set.range g := by
  by_contra hc
  have ht' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t := ht
  set D := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation ht' m
  have hD1 : D (t m) = 1 := by rw [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation_apply_basis ht' m m, if_pos rfl]
  have hDs : ∀ i, D (sB i : K) = 0 := fun i => by
    rw [hg, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation_apply_basis ht' (g i) m, if_neg fun h => hc ⟨i, h⟩]
  have hDp : ∀ x : K, D (x ^ p) = 0 := fun x => by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  obtain ⟨c, hc', -⟩ := hB ⟨t m, hm⟩
  have hx : t m = ∑ I, (∏ i, (sB i : K) ^ (I i : ℕ)) * ((c I : B) : K) ^ p := by
    have := congrArg B.subtype hc'
    simpa [map_sum, map_prod, map_mul, map_pow] using this
  have : D (t m) = 0 := by
    rw [hx, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    have hprod : D (∏ i, (sB i : K) ^ (I i : ℕ)) = 0 := by
      refine Finset.prod_induction _ (fun x => D x = 0) (fun x y hx hy => ?_) (Derivation.map_one_eq_zero D)
        fun i _ => ?_
      · rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
      · rw [Derivation.leibniz_pow, hDs, smul_zero, smul_zero]
    rw [Derivation.leibniz, hprod, hDp, smul_zero, smul_zero, add_zero]
  rw [hD1] at this
  exact one_ne_zero this

theorem injective_of_isPBasis {R : Type*} [CommRing R] [Nontrivial R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ι → R} (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p b) : Function.Injective b := by
  intro i i' h
  have hb' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p b := hb
  have h1 := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation_apply_basis hb' i i
  have h2 := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation_apply_basis hb' i' i
  rw [h] at h1
  rw [h1, if_pos rfl] at h2
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h2
  exact one_ne_zero h2

end
end PositiveCoeffNormBound

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
