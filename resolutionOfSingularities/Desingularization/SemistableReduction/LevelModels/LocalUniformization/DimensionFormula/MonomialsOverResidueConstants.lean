import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff_isUnit (R : Subalgebra vk.integer K) (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : R)) (Subtype.ext (by simp [h0]))
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_coe_iff_residue_ne_zero (R : Subalgebra vk.integer K) [IsLocalRing R] (x : R) :
    IsUnitIn R (x : K) ↔ residue R x ≠ 0 := by
  rw [isUnitIn_coe_iff_isUnit, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem mem_nonunitsIn_iff_mem_maximalIdeal (R : Subalgebra vk.integer K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonunitsIn R ↔ x ∈ maximalIdeal R := by
  simp only [nonunitsIn, Set.mem_ofPred_eq, isUnitIn_coe_iff_isUnit, SetLike.coe_mem, true_and, mem_maximalIdeal,
    mem_nonunits_iff]

theorem mem_nonunitsIn_iff_residue_eq_zero (R : Subalgebra vk.integer K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonunitsIn R ↔ residue R x = 0 := by
  rw [mem_nonunitsIn_iff_mem_maximalIdeal, residue_eq_zero_iff]

end

section
variable {k : Type*} [Field k] {κ : Type*} [Field κ] [Algebra k κ]

theorem exists_eq_div_of_mem_adjoin {d : ℕ} (Wb : Fin d → κ) (y : κ)
    (hy : y ∈ IntermediateField.adjoin k (Set.range Wb)) :
    ∃ r ∈ Algebra.adjoin k (Set.range Wb), ∃ s ∈ Algebra.adjoin k (Set.range Wb), s ≠ 0 ∧ y = r / s := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [h]⟩
  · exact ⟨r, hr, s, hs, h, rfl⟩

theorem exists_mvPolynomial_aeval_eq_eval_derivative {d : ℕ} (Wb : Fin d → κ) (x : κ) (P : Polynomial κ)
    (hP : ∀ j, P.coeff j ∈ Algebra.adjoin k (Set.range Wb)) :
    ∃ q : MvPolynomial (Option (Fin d)) k, aeval (fun o => Option.elim o x Wb) q = P.eval x ∧
      aeval (fun o => Option.elim o x Wb) (pderiv none q) = P.derivative.eval x := by
  classical
  have hP' : ∀ j, ∃ p : MvPolynomial (Fin d) k, aeval Wb p = P.coeff j := fun j => by
    have := hP j
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose p hp using hP'
  have hr : ∀ j, aeval (fun o => Option.elim o x Wb) (rename some (p j)) = P.coeff j := fun j => by
    rw [aeval_rename]; exact hp j
  have hd : ∀ j, pderiv (none : Option (Fin d)) (rename some (p j) : MvPolynomial (Option (Fin d)) k) = 0 :=
    fun j => by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename some (p j) h)
      exact Option.some_ne_none i hi
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), rename some (p j) * X none ^ j, ?_, ?_⟩
  · rw [map_sum, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, aeval_X, hr]; rfl
  · rw [map_sum, map_sum, Polynomial.derivative_eval, Polynomial.sum_over_range _ (fun n => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, hd, pderiv_pow, pderiv_X_self]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, map_mul, map_pow, aeval_X, hr, map_natCast]
    simp only [Option.elim_none]
    ring

theorem exists_mvPolynomial_aeval_eq_zero_pderiv_ne_zero {d : ℕ} (Wb : Fin d → κ) (x : κ)
    (hx : IsSeparable (IntermediateField.adjoin k (Set.range Wb)) x) :
    ∃ q : MvPolynomial (Option (Fin d)) k, aeval (fun o => Option.elim o x Wb) q = 0 ∧
      aeval (fun o => Option.elim o x Wb) (pderiv none q) ≠ 0 := by
  classical
  set L := IntermediateField.adjoin k (Set.range Wb)
  set μ := minpoly L x
  have h0 : Polynomial.aeval x μ = 0 := minpoly.aeval L x
  have h1 : Polynomial.aeval x (Polynomial.derivative μ) ≠ 0 := hx.aeval_derivative_ne_zero h0
  have hc : ∀ j, ∃ r ∈ Algebra.adjoin k (Set.range Wb), ∃ s ∈ Algebra.adjoin k (Set.range Wb),
      s ≠ 0 ∧ ((μ.coeff j : L) : κ) = r / s := fun j => exists_eq_div_of_mem_adjoin Wb _ (μ.coeff j).2
  choose r hr s hs hs0 hrs using hc
  set N := μ.natDegree
  set D := ∏ j ∈ Finset.range (N + 1), s j
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hs0 j
  set P : Polynomial κ := Polynomial.C D * μ.map (algebraMap L κ)
  have hPc : ∀ j, P.coeff j ∈ Algebra.adjoin k (Set.range Wb) := by
    intro j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hj : j ∈ Finset.range (N + 1)
    · have : D = s j * ∏ l ∈ (Finset.range (N + 1)).erase j, s l := (Finset.mul_prod_erase _ _ hj).symm
      rw [this, show algebraMap L κ (μ.coeff j) = ((μ.coeff j : L) : κ) from rfl, hrs j]
      have : (s j * ∏ l ∈ (Finset.range (N + 1)).erase j, s l) * (r j / s j) =
          r j * ∏ l ∈ (Finset.range (N + 1)).erase j, s l := by
        rw [mul_comm (s j), mul_assoc, mul_div_cancel₀ _ (hs0 j), mul_comm]
      rw [this]
      exact Subalgebra.mul_mem _ (hr j) (Subalgebra.prod_mem _ fun l _ => hs l)
    · have : N < j := by simp at hj; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt this, map_zero, mul_zero]
      exact Subalgebra.zero_mem _
  obtain ⟨q, hq0, hq1⟩ := exists_mvPolynomial_aeval_eq_eval_derivative Wb x P hPc
  refine ⟨q, ?_, ?_⟩
  · rw [hq0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, h0, mul_zero]
  · rw [hq1, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact mul_ne_zero hD h1

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem aeval_map_algebraMap {A B C σ : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower A B C] (x : σ → C) (p : MvPolynomial σ A) :
    aeval x (map (algebraMap A B) p) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq]

theorem exists_map_eq_of_valuation_coeff_le_one {τ : Type} (P : MvPolynomial τ k) (h : ∀ n, vk (P.coeff n) ≤ 1) :
    ∃ P₀ : MvPolynomial τ vk.integer, map (algebraMap vk.integer k) P₀ = P :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap vk.integer k) (x := P)).2 (by
    intro x hx
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, h n⟩, rfl⟩)

theorem exists_isPrimitive_C_inv_mul {τ : Type} (P : MvPolynomial τ k) (hP : P ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ (∃ n, c = P.coeff n) ∧ IsPrimitive vk (C c⁻¹ * P) := by
  classical
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun h => hP (support_eq_empty.1 h))
  obtain ⟨n0, hn0, hmax⟩ := Finset.exists_max_image P.support (fun n => vk (P.coeff n)) hne
  have hc0 : P.coeff n0 ≠ 0 := mem_support_iff.1 hn0
  have hv0 : vk (P.coeff n0) ≠ 0 := (Valuation.ne_zero_iff vk).2 hc0
  refine ⟨P.coeff n0, hc0, ⟨n0, rfl⟩, fun m => ?_, n0, ?_⟩
  · rw [coeff_C_mul, map_mul, map_inv₀]
    by_cases hm : m ∈ P.support
    · calc (vk (P.coeff n0))⁻¹ * vk (P.coeff m) ≤ (vk (P.coeff n0))⁻¹ * vk (P.coeff n0) := mul_le_mul' le_rfl (hmax m hm)
        _ = 1 := inv_mul_cancel₀ hv0
    · have h0 : P.coeff m = 0 := by
        by_contra h; exact hm (mem_support_iff.2 h)
      rw [h0, map_zero, mul_zero]; exact zero_le_one
  · rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_cancel₀ hv0]

theorem isPrimitive_X {τ : Type} (i : τ) : IsPrimitive vk (X i : MvPolynomial τ k) := by
  classical
  refine ⟨fun m => ?_, Finsupp.single i 1, by simp⟩
  rw [coeff_X']; split_ifs <;> simp

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra vk.integer K) {a : k} (h : vk a ≤ 1) : algebraMap k K a ∈ R :=
  R.algebraMap_mem (⟨a, h⟩ : vk.integer)

theorem isUnitIn_algebraMap_of_valuation_eq_one (R : Subalgebra vk.integer K) {a : k} (h : vk a = 1) : IsUnitIn R (algebraMap k K a) := by
  have h0 : a ≠ 0 := by rintro rfl; simp at h
  refine ⟨algebraMap_mem_of_valuation_le_one R h.le, (map_ne_zero _).2 h0, ?_⟩
  rw [← map_inv₀]; exact algebraMap_mem_of_valuation_le_one R (by rw [map_inv₀, h, inv_one])

theorem isUnitIn_mul (R : Subalgebra vk.integer K) {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv (R : Subalgebra vk.integer K) {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem mul_mem_nonunitsIn (R : Subalgebra vk.integer K) [IsLocalRing R] {a b : K} (ha : a ∈ R) (hb : b ∈ nonunitsIn R) :
    a * b ∈ nonunitsIn R :=
  (mem_nonunitsIn_iff_mem_maximalIdeal R ((⟨a, ha⟩ : R) * ⟨b, hb.1⟩)).2 (Ideal.mul_mem_left _ _ ((mem_nonunitsIn_iff_mem_maximalIdeal R ⟨b, hb.1⟩).1 hb))

theorem algebraMap_mul_aeval_C_inv_mul {τ : Type*} (W : τ → K) {c : k} (hc : c ≠ 0) (q : MvPolynomial τ k) :
    algebraMap k K c * aeval W (C c⁻¹ * q) = aeval W q := by
  rw [map_mul, aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

theorem exists_isPrimitive_of_isUnitIn_coeff (R : Subalgebra vk.integer K) {τ : Type} (p : MvPolynomial τ k) (hp : ∀ n, vk (p.coeff n) ≤ 1)
    (n₁ : τ →₀ ℕ) (h₁ : IsUnitIn R (algebraMap k K (p.coeff n₁))) :
    ∃ c : k, c ≠ 0 ∧ IsUnitIn R (algebraMap k K c) ∧ IsPrimitive vk (C c⁻¹ * p) := by
  have hp0 : p ≠ 0 := by rintro rfl; exact h₁.2.1 (by simp)
  obtain ⟨c, hc0, ⟨n, rfl⟩, hP⟩ := exists_isPrimitive_C_inv_mul (vk := vk) p hp0
  refine ⟨_, hc0, ⟨algebraMap_mem_of_valuation_le_one R (hp n), (map_ne_zero _).2 hc0, ?_⟩, hP⟩
  have h2 : algebraMap k K ((C (p.coeff n)⁻¹ * p).coeff n₁) ∈ R := algebraMap_mem_of_valuation_le_one R (hP.1 n₁)
  rw [coeff_C_mul, map_mul] at h2
  have h3 := R.mul_mem h2 h₁.2.2
  rwa [mul_assoc, mul_inv_cancel₀ h₁.2.1, mul_one, map_inv₀] at h3

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (R : Subalgebra vk.integer K) [IsLocalRing R]

noncomputable def residueAlgHom : R →ₐ[vk.integer] ResidueField R := IsScalarTower.toAlgHom vk.integer R (ResidueField R)

theorem residueAlgHom_apply (x : R) : residueAlgHom R x = residue R x := by
  simp [residueAlgHom, ResidueField.algebraMap_eq]

theorem aeval_coe_eq_coe_aeval {σ : Type*} (g : σ → R) (p : MvPolynomial σ vk.integer) :
    aeval (fun i => (g i : K)) (map (algebraMap vk.integer k) p) = ((aeval g p : R) : K) := by
  rw [aeval_map_algebraMap]; exact (comp_aeval_apply (f := g) R.val p).symm

theorem residue_aeval {σ : Type*} (g : σ → R) (p : MvPolynomial σ vk.integer) :
    residue R (aeval g p) = aeval (fun i => residue R (g i)) p := by
  rw [← residueAlgHom_apply, comp_aeval_apply]; simp only [residueAlgHom_apply]

theorem optionElim_coe {d : ℕ} (f : R) (w : Fin d → R) :
    (fun o : Option (Fin d) => Option.elim o (f : K) (fun i => (w i : K))) =
      fun o => ((Option.elim o f w : R) : K) := by
  funext o; cases o <;> rfl

theorem residue_optionElim {d : ℕ} (f : R) (w : Fin d → R) :
    (fun o : Option (Fin d) => residue R (Option.elim o f w)) =
      fun o => Option.elim o (residue R f) (fun i => residue R (w i)) := by
  funext o; cases o <;> rfl

def residueConstants : Subring (ResidueField R) := (algebraMap vk.integer (ResidueField R)).range

instance instAlgebraResidueConstants : Algebra (residueConstants R) (ResidueField R) := (residueConstants R).subtype.toAlgebra

def toResidueConstants : vk.integer →+* residueConstants R := (algebraMap vk.integer (ResidueField R)).rangeRestrict

theorem toResidueConstants_surjective : Function.Surjective (toResidueConstants R) := RingHom.rangeRestrict_surjective _

theorem aeval_map_toResidueConstants {σ : Type*} (x : σ → ResidueField R) (p : MvPolynomial σ vk.integer) :
    aeval x (map (toResidueConstants R) p) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map]; rfl

theorem toResidueConstants_ne_zero_iff (a : vk.integer) : toResidueConstants R a ≠ 0 ↔ IsUnitIn R (algebraMap k K (a : k)) := by
  have h : IsUnitIn R (algebraMap k K (a : k)) ↔ residue R (algebraMap vk.integer R a) ≠ 0 :=
    isUnitIn_coe_iff_residue_ne_zero R (algebraMap vk.integer R a)
  have e : toResidueConstants R a = 0 ↔ residue R (algebraMap vk.integer R a) = 0 := by
    rw [Subtype.ext_iff]; exact Iff.rfl
  rw [h, Ne, Ne, e]

theorem mem_of_isResidueTranscendenceBasis {d : ℕ} (W : Fin d → K) (hR : IsResidueTranscendenceBasis R W) (i : Fin d) : W i ∈ R := by
  have := (hR.1 (X i) (isPrimitive_X i)).1
  simpa using this

theorem isTranscendenceBasis_residue_of_isResidueTranscendenceBasis {d : ℕ} (W : Fin d → K) (hR : IsResidueTranscendenceBasis R W) (hW : ∀ i, W i ∈ R) :
    IsTranscendenceBasis (residueConstants R) (fun i => residue R ⟨W i, hW i⟩) := by
  set w : Fin d → R := fun i => ⟨W i, hW i⟩
  have hWw : W = fun i => ((w i : R) : K) := rfl
  set Wb : Fin d → ResidueField R := fun i => residue R (w i)
  have hind : AlgebraicIndependent (residueConstants R) Wb := by
    rw [algebraicIndependent_iff]
    intro P hP; by_contra hne
    obtain ⟨p, rfl⟩ := map_surjective (toResidueConstants R) (toResidueConstants_surjective R) P
    obtain ⟨n, hn⟩ := ne_zero_iff.1 hne
    rw [coeff_map, toResidueConstants_ne_zero_iff] at hn
    have hc : ∀ m, vk ((map (algebraMap vk.integer k) p).coeff m) ≤ 1 := fun m => by
      rw [coeff_map]; exact (p.coeff m).2
    obtain ⟨c, hc0, hc1, hc2⟩ := exists_isPrimitive_of_isUnitIn_coeff R (map (algebraMap vk.integer k) p) hc n
      (by rw [coeff_map]; exact hn)
    have hu := isUnitIn_mul R hc1 (hR.1 _ hc2)
    rw [algebraMap_mul_aeval_C_inv_mul W hc0, hWw, aeval_coe_eq_coe_aeval, isUnitIn_coe_iff_residue_ne_zero, residue_aeval] at hu
    rw [aeval_map_toResidueConstants] at hP
    exact hu hP
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (residueConstants R) (Set.range Wb)) (ResidueField R) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨g, rfl⟩ := residue_surjective x
    obtain ⟨q, hq0, hq⟩ := hR.2 g g.2
    obtain ⟨q₀, rfl⟩ := exists_map_eq_of_valuation_coeff_le_one q hq0.1
    rw [hWw, optionElim_coe, aeval_coe_eq_coe_aeval, mem_nonunitsIn_iff_residue_eq_zero, residue_aeval, residue_optionElim, ← aeval_map_toResidueConstants] at hq
    by_contra ht
    have := (AlgebraicIndependent.option_iff (a := residue R g)).2 ⟨hind, ht⟩
    have h0 := (algebraicIndependent_iff.1 this) _ hq
    obtain ⟨n, hn⟩ := hq0.2
    rw [coeff_map] at hn
    apply (toResidueConstants_ne_zero_iff R (q₀.coeff n)).2 (isUnitIn_algebraMap_of_valuation_eq_one R hn)
    rw [← coeff_map, h0, MvPolynomial.coeff_zero_apply]
  exact hind.isTranscendenceBasis_iff_isAlgebraic.2 halg

theorem trdeg_residueField_eq {d : ℕ} (W : Fin d → K) (hR : IsResidueTranscendenceBasis R W) :
    Algebra.trdeg (residueConstants R) (ResidueField R) = d := by
  have := (isTranscendenceBasis_residue_of_isResidueTranscendenceBasis R W hR (mem_of_isResidueTranscendenceBasis R W hR)).lift_cardinalMk_eq_trdeg
  simpa using this.symm

theorem card_eq_of_isResidueTranscendenceBasis {d d' : ℕ} (W : Fin d → K) (W' : Fin d' → K) (hR : IsResidueTranscendenceBasis R W) (hR' : IsResidueTranscendenceBasis R W') :
    d = d' := by
  have h := trdeg_residueField_eq R W hR
  rw [trdeg_residueField_eq R W' hR'] at h
  exact_mod_cast h.symm

theorem exists_isResidueTranscendenceBasis_of_perfectField [Algebra.EssFiniteType vk.integer R] (F : Type u) [Field F] [PerfectField F]
    [Algebra vk.integer F] [Algebra F (ResidueField R)] [IsScalarTower vk.integer F (ResidueField R)]
    (hL : ∀ (σ : Type) (q : MvPolynomial σ F), ∃ (a : F) (q₀ : MvPolynomial σ vk.integer), a ≠ 0 ∧
      map (algebraMap vk.integer F) q₀ = C a * q) :
    ∃ (d : ℕ) (W : Fin d → K), IsResidueTranscendenceBasis R W ∧
      ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
        aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
        IsUnitIn R (aeval (fun o => Option.elim o f W) (pderiv none q)) := by
  have : Algebra.EssFiniteType vk.integer (ResidueField R) := Algebra.EssFiniteType.of_surjective (residueAlgHom R) (by
    intro x; obtain ⟨g, rfl⟩ := residue_surjective x; exact ⟨g, residueAlgHom_apply R g⟩)
  have : Algebra.EssFiniteType F (ResidueField R) := Algebra.EssFiniteType.of_comp vk.integer F (ResidueField R)
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField F (ResidueField R)
  set d := s.card
  let eq : Fin d ≃ s := s.equivFin.symm
  set Wb : Fin d → ResidueField R := fun i => (eq i : ResidueField R)
  have hrange : Set.range Wb = (s : Set (ResidueField R)) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (eq i).2
    · intro hx; exact ⟨eq.symm ⟨x, hx⟩, by simp [Wb]⟩
  have hind : AlgebraicIndependent F Wb := hs.1.comp eq eq.injective
  have hsepx : ∀ x : ResidueField R, IsSeparable (IntermediateField.adjoin F (Set.range Wb)) x := by
    rw [hrange]; exact fun x => Algebra.IsSeparable.isSeparable _ x
  choose w hw using fun i => residue_surjective (Wb i)
  have hwb : (fun i => residue R (w i)) = Wb := funext hw
  have key : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, IsPrimitive vk q ∧
      aeval (fun o => Option.elim o f (fun i => (w i : K))) q ∈ nonunitsIn R ∧
      IsUnitIn R (aeval (fun o => Option.elim o f (fun i => (w i : K))) (pderiv none q)) := by
    intro f hf
    obtain ⟨q, hq0, hq1⟩ := exists_mvPolynomial_aeval_eq_zero_pderiv_ne_zero Wb (residue R ⟨f, hf⟩) (hsepx _)
    obtain ⟨a, q₀, ha, hq₀⟩ := hL _ q
    have e0 : aeval (fun o => Option.elim o (residue R ⟨f, hf⟩) Wb) q₀ = 0 := by
      rw [← aeval_map_algebraMap (B := F), hq₀, map_mul, hq0, mul_zero]
    have e1 : aeval (fun o => Option.elim o (residue R ⟨f, hf⟩) Wb) (pderiv none q₀) ≠ 0 := by
      rw [← aeval_map_algebraMap (B := F), ← pderiv_map, hq₀, pderiv_C_mul, map_mul, aeval_C]
      exact mul_ne_zero ((map_ne_zero _).2 ha) hq1
    have ec := optionElim_coe R ⟨f, hf⟩ w
    simp only at ec
    have u0 : aeval (fun o => Option.elim o f (fun i => (w i : K))) (map (algebraMap vk.integer k) q₀) ∈ nonunitsIn R := by
      rw [ec, aeval_coe_eq_coe_aeval, mem_nonunitsIn_iff_residue_eq_zero, residue_aeval, residue_optionElim, hwb]; exact e0
    have u1 : IsUnitIn R (aeval (fun o => Option.elim o f (fun i => (w i : K)))
        (pderiv none (map (algebraMap vk.integer k) q₀))) := by
      rw [pderiv_map, ec, aeval_coe_eq_coe_aeval, isUnitIn_coe_iff_residue_ne_zero, residue_aeval, residue_optionElim, hwb]; exact e1
    have hex : ∃ n, toResidueConstants R (q₀.coeff n) ≠ 0 := by
      by_contra hno
      have hz : map (toResidueConstants R) q₀ = 0 := by
        refine MvPolynomial.ext _ _ fun n => ?_
        rw [coeff_map, MvPolynomial.coeff_zero_apply]; by_contra h; exact hno ⟨n, h⟩
      apply e1; rw [← aeval_map_toResidueConstants, ← pderiv_map, hz, map_zero, map_zero]
    obtain ⟨n, hn⟩ := hex
    rw [toResidueConstants_ne_zero_iff] at hn
    have hc : ∀ m, vk ((map (algebraMap vk.integer k) q₀).coeff m) ≤ 1 := fun m => by
      rw [coeff_map]; exact (q₀.coeff m).2
    obtain ⟨c, hc0, hc1, hc2⟩ := exists_isPrimitive_of_isUnitIn_coeff R (map (algebraMap vk.integer k) q₀) hc n
      (by rw [coeff_map]; exact hn)
    refine ⟨_, hc2, ?_, ?_⟩
    · rw [map_mul, aeval_C, map_inv₀]; exact mul_mem_nonunitsIn R hc1.2.2 u0
    · rw [pderiv_C_mul, map_mul, aeval_C, map_inv₀]; exact isUnitIn_mul R (isUnitIn_inv R hc1) u1
  refine ⟨d, fun i => (w i : K), ⟨?_, ?_⟩, fun f hf => ?_⟩
  · intro p hp
    obtain ⟨p₀, rfl⟩ := exists_map_eq_of_valuation_coeff_le_one p hp.1
    rw [aeval_coe_eq_coe_aeval, isUnitIn_coe_iff_residue_ne_zero, residue_aeval, hwb, ← aeval_map_algebraMap (B := F)]
    intro h
    have h0 := algebraicIndependent_iff.1 hind _ h
    obtain ⟨n, hn⟩ := hp.2
    rw [coeff_map] at hn
    have h1 : algebraMap vk.integer F (p₀.coeff n) = 0 := by rw [← coeff_map, h0, MvPolynomial.coeff_zero_apply]
    have h2 : toResidueConstants R (p₀.coeff n) = 0 := by
      apply Subtype.ext
      show algebraMap vk.integer (ResidueField R) _ = 0
      rw [IsScalarTower.algebraMap_apply vk.integer F (ResidueField R), h1, map_zero]
    exact (toResidueConstants_ne_zero_iff R _).2 (isUnitIn_algebraMap_of_valuation_eq_one R hn) h2
  · intro f hf
    obtain ⟨q, h1, h2, -⟩ := key f hf
    exact ⟨q, h1, h2⟩
  · obtain ⟨q, h1, h2, h3⟩ := key f hf
    exact ⟨q, h1.1, h2, h3⟩

def constantsHom (hk : ∀ c : k, algebraMap k K c ∈ R) : k →+* R where
  toFun c := ⟨algebraMap k K c, hk c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem exists_isResidueTranscendenceBasis_of_forall_algebraMap_mem [PerfectField k] [Algebra.EssFiniteType vk.integer R] (hk : ∀ c : k, algebraMap k K c ∈ R) :
    ∃ (d : ℕ) (W : Fin d → K), IsResidueTranscendenceBasis R W ∧
      ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
        aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
        IsUnitIn R (aeval (fun o => Option.elim o f W) (pderiv none q)) := by
  letI : Algebra k (ResidueField R) := ((residue R).comp (constantsHom R hk)).toAlgebra
  haveI : IsScalarTower vk.integer k (ResidueField R) := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  refine exists_isResidueTranscendenceBasis_of_perfectField R k (fun σ q => ?_)
  by_cases hq : q = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hq]⟩
  · obtain ⟨c, hc, -, hP⟩ := exists_isPrimitive_C_inv_mul (vk := vk) q hq
    obtain ⟨q₀, h⟩ := exists_map_eq_of_valuation_coeff_le_one _ hP.1
    exact ⟨c⁻¹, q₀, inv_ne_zero hc, h⟩

theorem algebraMap_mem_nonunitsIn_of_valuation_lt_one (hk : ¬ ∀ c : k, algebraMap k K c ∈ R) {a : k} (ha : vk a < 1) : algebraMap k K a ∈ nonunitsIn R := by
  obtain ⟨c, hc⟩ := not_forall.1 hk
  have hc1 : 1 < vk c := by by_contra h; exact hc (algebraMap_mem_of_valuation_le_one R (not_lt.1 h))
  have hv0 : vk c ≠ 0 := ne_of_gt (zero_lt_one.trans hc1)
  refine ⟨algebraMap_mem_of_valuation_le_one R ha.le, fun hU => hc ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (zero_lt_one.trans hc1)) ha
  have h1 : algebraMap k K (a ^ n * c) ∈ R := algebraMap_mem_of_valuation_le_one R (by
    rw [map_mul, map_pow]
    calc vk a ^ n * vk c ≤ (vk c)⁻¹ * vk c := mul_le_mul' hn.le le_rfl
      _ = 1 := inv_mul_cancel₀ hv0)
  have h2 := R.mul_mem h1 (R.pow_mem hU.2.2 n)
  rwa [map_mul, map_pow, inv_pow, mul_comm (_ ^ n), mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hU.2.1), mul_one] at h2

def residueConstantsField (hk : ¬ ∀ c : k, algebraMap k K c ∈ R) : Subfield (ResidueField R) :=
  { residueConstants R with
    inv_mem' := fun x hx => by
      have hx' : x ∈ (algebraMap vk.integer (ResidueField R)).range := hx
      show x⁻¹ ∈ (algebraMap vk.integer (ResidueField R)).range
      by_cases h0 : x = 0
      · rw [h0, inv_zero]; exact Subring.zero_mem _
      · obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hx'
        have hU := (toResidueConstants_ne_zero_iff R a).1 (fun h => h0 (congrArg Subtype.val h))
        have h1 : vk (a : k) = 1 := le_antisymm a.2 (not_lt.1 fun h => (algebraMap_mem_nonunitsIn_of_valuation_lt_one R hk h).2 hU)
        have hi : vk ((a : k)⁻¹) ≤ 1 := by rw [map_inv₀, h1, inv_one]
        have ha0 : (a : k) ≠ 0 := by
          intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
        have hm : (⟨(a : k)⁻¹, hi⟩ : vk.integer) * a = 1 := Subtype.ext (inv_mul_cancel₀ ha0)
        exact RingHom.mem_range.2 ⟨⟨(a : k)⁻¹, hi⟩, eq_inv_of_mul_eq_one_left (by rw [← map_mul, hm, map_one])⟩ }

def toResidueConstantsField (hk : ¬ ∀ c : k, algebraMap k K c ∈ R) : vk.integer →+* residueConstantsField R hk :=
  (algebraMap vk.integer (ResidueField R)).codRestrict (residueConstantsField R hk)
    (fun a => (RingHom.mem_range.2 ⟨a, rfl⟩ : algebraMap vk.integer (ResidueField R) a ∈ (algebraMap vk.integer (ResidueField R)).range))

theorem toResidueConstantsField_surjective (hk : ¬ ∀ c : k, algebraMap k K c ∈ R) : Function.Surjective (toResidueConstantsField R hk) := fun x => by
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (x.2 : (x : ResidueField R) ∈ (algebraMap vk.integer (ResidueField R)).range)
  exact ⟨a, Subtype.ext ha⟩

theorem exists_isResidueTranscendenceBasis_of_isAlgClosed [IsAlgClosed k] [Algebra.EssFiniteType vk.integer R] :
    ∃ (d : ℕ) (W : Fin d → K), IsResidueTranscendenceBasis R W ∧
      ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
        aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
        IsUnitIn R (aeval (fun o => Option.elim o f W) (pderiv none q)) := by
  by_cases hk : ∀ c : k, algebraMap k K c ∈ R
  · exact exists_isResidueTranscendenceBasis_of_forall_algebraMap_mem R hk
  · letI : Algebra vk.integer (residueConstantsField R hk) := (toResidueConstantsField R hk).toAlgebra
    haveI : IsScalarTower vk.integer (residueConstantsField R hk) (ResidueField R) := IsScalarTower.of_algebraMap_eq (fun x => rfl)
    haveI : PerfectField (residueConstantsField R hk) := by
      obtain _ | ⟨p, hp, _⟩ := CharP.exists' (residueConstantsField R hk)
      · exact .ofCharZero
      · haveI := PerfectRing.ofSurjective (residueConstantsField R hk) p (fun x => by
          obtain ⟨a, rfl⟩ := toResidueConstantsField_surjective R hk x
          obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hp.out.pos
          have hb1 : vk b ≤ 1 := by
            by_contra h
            have h2 := one_lt_pow₀ (not_le.1 h) hp.out.ne_zero
            rw [← map_pow, hb] at h2
            exact absurd a.2 (not_le.2 h2)
          refine ⟨toResidueConstantsField R hk ⟨b, hb1⟩, ?_⟩
          rw [frobenius_def, ← map_pow]
          exact congrArg _ (Subtype.ext hb))
        exact PerfectRing.toPerfectField (residueConstantsField R hk) p
    exact exists_isResidueTranscendenceBasis_of_perfectField R (residueConstantsField R hk) (fun σ q => by
      obtain ⟨q₀, h⟩ := map_surjective (toResidueConstantsField R hk) (toResidueConstantsField_surjective R hk) q
      exact ⟨1, q₀, one_ne_zero, by rw [map_one, one_mul]; exact h⟩)

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts
