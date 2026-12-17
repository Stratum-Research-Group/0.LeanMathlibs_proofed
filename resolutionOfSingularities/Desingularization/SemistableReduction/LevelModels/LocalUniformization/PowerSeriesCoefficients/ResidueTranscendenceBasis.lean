import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_iff_isUnit (R : Subalgebra vk.integer K) (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : R)) (Subtype.ext (by simp [h0]))
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_iff_residue_ne_zero (R : Subalgebra vk.integer K) [IsLocalRing R] (x : R) :
    IsUnitIn R (x : K) ↔ residue R x ≠ 0 := by
  rw [isUnitIn_iff_isUnit, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem mem_nonunitsIn_iff_mem_maximalIdeal (R : Subalgebra vk.integer K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonunitsIn R ↔ x ∈ maximalIdeal R := by
  simp only [nonunitsIn, Set.mem_ofPred_eq, isUnitIn_iff_isUnit, SetLike.coe_mem, true_and, mem_maximalIdeal,
    mem_nonunits_iff]

theorem mem_nonunitsIn_iff_residue_eq_zero (R : Subalgebra vk.integer K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonunitsIn R ↔ residue R x = 0 := by
  rw [mem_nonunitsIn_iff_mem_maximalIdeal, residue_eq_zero_iff]

theorem nonunitsIn_eq_image_maximalIdeal (R : Subalgebra vk.integer K) [IsLocalRing R] :
    nonunitsIn R = ((↑) : R → K) '' (maximalIdeal R : Set R) := by
  ext f; constructor
  · rintro ⟨hf, h⟩; exact ⟨⟨f, hf⟩, (mem_nonunitsIn_iff_mem_maximalIdeal R ⟨f, hf⟩).1 ⟨hf, h⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (mem_nonunitsIn_iff_mem_maximalIdeal R x).2 hx

theorem span_image_coe (R : Subalgebra vk.integer K) (T : Set R) :
    span R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold span
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

theorem mem_span_singleton_iff (R : Subalgebra vk.integer K) (a x : K) :
    x ∈ span R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold span; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radical_singleton_subset_of_pow_mem_span (R : Subalgebra vk.integer K) {a b : K} (N : ℕ) (h : a ^ N ∈ span R {b}) :
    radical R {a} ⊆ radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  rw [mem_span_singleton_iff] at h hn
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨r, hr, hra⟩ := hn
  refine ⟨hf, n * N, (mem_span_singleton_iff R _ _).2 ⟨r ^ N * s, R.mul_mem (R.pow_mem hr N) hs, ?_⟩⟩
  rw [pow_mul, hra, mul_pow, hsb]; ring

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

theorem exists_mvPolynomial_eval_derivative_of_coeff_mem_adjoin {d : ℕ} (Wb : Fin d → κ) (x : κ) (P : Polynomial κ)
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

theorem exists_aeval_eq_zero_and_pderiv_ne_zero_of_isSeparable {d : ℕ} (Wb : Fin d → κ) (x : κ)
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
  obtain ⟨q, hq0, hq1⟩ := exists_mvPolynomial_eval_derivative_of_coeff_mem_adjoin Wb x P hPc
  refine ⟨q, ?_, ?_⟩
  · rw [hq0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, h0, mul_zero]
  · rw [hq1, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact mul_ne_zero hD h1

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (R : Subalgebra vk.integer K) [IsLocalRing R]

noncomputable def residueAlgHom : R →ₐ[vk.integer] ResidueField R := IsScalarTower.toAlgHom vk.integer R (ResidueField R)

theorem residueAlgHom_apply (x : R) : residueAlgHom R x = residue R x := by
  simp [residueAlgHom, ResidueField.algebraMap_eq]

theorem aeval_map_algebraMap_coe {σ : Type*} (g : σ → R) (p : MvPolynomial σ vk.integer) :
    aeval (fun i => (g i : K)) (map (algebraMap vk.integer k) p) = ((aeval g p : R) : K) :=
  CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.aeval_coe_eq_coe_aeval R g p

theorem residue_aeval {σ : Type*} (g : σ → R) (p : MvPolynomial σ vk.integer) :
    residue R (aeval g p) = aeval (fun i => residue R (g i)) p :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residue_aeval R g p

theorem optionElim_coe {d : ℕ} (f : R) (w : Fin d → R) :
    (fun o : Option (Fin d) => Option.elim o (f : K) (fun i => (w i : K))) =
      fun o => ((Option.elim o f w : R) : K) := by
  funext o; cases o <;> rfl

theorem residue_optionElim {d : ℕ} (f : R) (w : Fin d → R) :
    (fun o : Option (Fin d) => residue R (Option.elim o f w)) =
      fun o => Option.elim o (residue R f) (fun i => residue R (w i)) := by
  funext o; cases o <;> rfl

theorem isResidueTranscendenceBasis_of_algebraicIndependent_residue (F : Type u) [Field F]
    [Algebra vk.integer F] [Algebra F (ResidueField R)] [IsScalarTower vk.integer F (ResidueField R)]
    (hL : ∀ (σ : Type) (q : MvPolynomial σ F), ∃ (a : F) (q₀ : MvPolynomial σ vk.integer), a ≠ 0 ∧
      map (algebraMap vk.integer F) q₀ = C a * q) {d : ℕ} (w : Fin d → R)
    (hind : AlgebraicIndependent F (fun i => residue R (w i)))
    (hsepx : ∀ x : ResidueField R, IsSeparable (IntermediateField.adjoin F (Set.range fun i => residue R (w i))) x) :
    IsResidueTranscendenceBasis R (fun i => (w i : K)) ∧
      ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
        aeval (fun o => Option.elim o f (fun i => (w i : K))) q ∈ nonunitsIn R ∧
        IsUnitIn R (aeval (fun o => Option.elim o f (fun i => (w i : K))) (pderiv none q)) := by
  have key : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, IsPrimitive vk q ∧
      aeval (fun o => Option.elim o f (fun i => (w i : K))) q ∈ nonunitsIn R ∧
      IsUnitIn R (aeval (fun o => Option.elim o f (fun i => (w i : K))) (pderiv none q)) := by
    intro f hf
    obtain ⟨q, hq0, hq1⟩ := exists_aeval_eq_zero_and_pderiv_ne_zero_of_isSeparable (fun i => residue R (w i)) (residue R ⟨f, hf⟩) (hsepx _)
    obtain ⟨a, q₀, ha, hq₀⟩ := hL _ q
    have e0 : aeval (fun o => Option.elim o (residue R ⟨f, hf⟩) (fun i => residue R (w i))) q₀ = 0 := by
      rw [← CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.aeval_map_algebraMap (B := F), hq₀, map_mul, hq0, mul_zero]
    have e1 : aeval (fun o => Option.elim o (residue R ⟨f, hf⟩) (fun i => residue R (w i))) (pderiv none q₀) ≠ 0 := by
      rw [← CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.aeval_map_algebraMap (B := F), ← pderiv_map, hq₀, pderiv_C_mul, map_mul, aeval_C]
      exact mul_ne_zero ((map_ne_zero _).2 ha) hq1
    have ec := optionElim_coe R ⟨f, hf⟩ w
    simp only at ec
    have u0 : aeval (fun o => Option.elim o f (fun i => (w i : K))) (map (algebraMap vk.integer k) q₀) ∈ nonunitsIn R := by
      rw [ec, aeval_map_algebraMap_coe, mem_nonunitsIn_iff_residue_eq_zero, residue_aeval, residue_optionElim]; exact e0
    have u1 : IsUnitIn R (aeval (fun o => Option.elim o f (fun i => (w i : K)))
        (pderiv none (map (algebraMap vk.integer k) q₀))) := by
      rw [pderiv_map, ec, aeval_map_algebraMap_coe, isUnitIn_iff_residue_ne_zero, residue_aeval, residue_optionElim]; exact e1
    have hex : ∃ n, CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstants R (q₀.coeff n) ≠ 0 := by
      by_contra hno
      have hz : map (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstants R) q₀ = 0 := by
        refine MvPolynomial.ext _ _ fun n => ?_
        rw [coeff_map, MvPolynomial.coeff_zero_apply]; by_contra h; exact hno ⟨n, h⟩
      apply e1; rw [← CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.aeval_map_toResidueConstants, ← pderiv_map, hz, map_zero, map_zero]
    obtain ⟨n, hn⟩ := hex
    rw [CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstants_ne_zero_iff] at hn
    have hc : ∀ m, vk ((map (algebraMap vk.integer k) q₀).coeff m) ≤ 1 := fun m => by
      rw [coeff_map]; exact (q₀.coeff m).2
    obtain ⟨c, hc0, hc1, hc2⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_isPrimitive_of_isUnitIn_coeff R (map (algebraMap vk.integer k) q₀) hc n
      (by rw [coeff_map]; exact hn)
    refine ⟨_, hc2, ?_, ?_⟩
    · rw [map_mul, aeval_C, map_inv₀]; exact CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.mul_mem_nonunitsIn R hc1.2.2 u0
    · rw [pderiv_C_mul, map_mul, aeval_C, map_inv₀]; exact CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.isUnitIn_mul R (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.isUnitIn_inv R hc1) u1
  refine ⟨⟨?_, ?_⟩, fun f hf => ?_⟩
  · intro p hp
    obtain ⟨p₀, rfl⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_map_eq_of_valuation_coeff_le_one p hp.1
    rw [aeval_map_algebraMap_coe, isUnitIn_iff_residue_ne_zero, residue_aeval, ← CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.aeval_map_algebraMap (B := F)]
    intro h
    have h0 := algebraicIndependent_iff.1 hind _ h
    obtain ⟨n, hn⟩ := hp.2
    rw [coeff_map] at hn
    have h1 : algebraMap vk.integer F (p₀.coeff n) = 0 := by rw [← coeff_map, h0, MvPolynomial.coeff_zero_apply]
    have h2 : CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstants R (p₀.coeff n) = 0 := by
      apply Subtype.ext
      show algebraMap vk.integer (ResidueField R) _ = 0
      rw [IsScalarTower.algebraMap_apply vk.integer F (ResidueField R), h1, map_zero]
    exact (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstants_ne_zero_iff R _).2 (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.isUnitIn_algebraMap_of_valuation_eq_one R hn) h2
  · intro f hf
    obtain ⟨q, h1, h2, -⟩ := key f hf
    exact ⟨q, h1, h2⟩
  · obtain ⟨q, h1, h2, h3⟩ := key f hf
    exact ⟨q, h1.1, h2, h3⟩

theorem exists_isResidueTranscendenceBasis_subset_of_adjoin_eq_top (F : Type u) [Field F]
    [Algebra vk.integer F] [Algebra F (ResidueField R)] [IsScalarTower vk.integer F (ResidueField R)] [PerfectField F]
    (hL : ∀ (σ : Type) (q : MvPolynomial σ F), ∃ (a : F) (q₀ : MvPolynomial σ vk.integer), a ≠ 0 ∧
      map (algebraMap vk.integer F) q₀ = C a * q) (T : Finset K) (hTR : ∀ t ∈ T, t ∈ R)
    (hgen : IntermediateField.adjoin F (Set.range fun t : T => residue R ⟨(t : K), hTR t t.2⟩) = ⊤) :
    ∃ (d : ℕ) (W : Fin d → K), (∀ i, W i ∈ T) ∧ IsResidueTranscendenceBasis R W ∧
      ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
        aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
        IsUnitIn R (aeval (fun o => Option.elim o f W) (pderiv none q)) := by
  classical
  set Tb : Finset (ResidueField R) :=
    (Finset.univ : Finset {x // x ∈ T}).image fun t : {x // x ∈ T} => residue R ⟨t.1, hTR t.1 t.2⟩
  have hTb : IntermediateField.adjoin F (Tb : Set (ResidueField R)) = ⊤ := by
    rw [← hgen]; congr 1; ext x
    simp [Tb]
  obtain ⟨s, hsT, hs, hsep⟩ := exists_subset_isTranscendenceBasis_isSeparable Tb hTb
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
  have hlift : ∀ i, ∃ t : K, ∃ ht : t ∈ T, residue R ⟨t, hTR t ht⟩ = Wb i := by
    intro i
    have : Wb i ∈ Tb := hsT (eq i).2
    obtain ⟨⟨t, ht⟩, -, h⟩ := Finset.mem_image.1 this
    exact ⟨t, ht, h⟩
  choose t ht hres using hlift
  set w : Fin d → R := fun i => ⟨t i, hTR _ (ht i)⟩
  have hwb : (fun i => residue R (w i)) = Wb := funext hres
  have h := isResidueTranscendenceBasis_of_algebraicIndependent_residue R F hL w (by rw [hwb]; exact hind) (by rw [hwb]; exact hsepx)
  exact ⟨d, fun i => (w i : K), ht, h.1, h.2⟩

theorem adjoin_residue_generators_eq_top (F : Type u) [Field F]
    [Algebra vk.integer F] [Algebra F (ResidueField R)] [IsScalarTower vk.integer F (ResidueField R)]
    (T : Finset K) (hTA : Algebra.adjoin vk.integer (T : Set K) ≤ R)
    (hloc : ∀ x ∈ R, ∃ a ∈ Algebra.adjoin vk.integer (T : Set K), ∃ b ∈ Algebra.adjoin vk.integer (T : Set K), IsUnitIn R b ∧ x = a / b) :
    IntermediateField.adjoin F (Set.range fun t : {x // x ∈ T} =>
      residue R ⟨t.1, hTA (Algebra.subset_adjoin t.2)⟩) = ⊤ := by
  set L := IntermediateField.adjoin F (Set.range fun t : {x // x ∈ T} =>
      residue R ⟨t.1, hTA (Algebra.subset_adjoin t.2)⟩)
  have hA : ∀ y (hy : y ∈ Algebra.adjoin vk.integer (T : Set K)), residue R ⟨y, hTA hy⟩ ∈ L := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨⟨x, hx⟩, rfl⟩
    | algebraMap c =>
      have : (⟨algebraMap vk.integer K c, hTA (Subalgebra.algebraMap_mem _ c)⟩ : R) = algebraMap vk.integer R c := rfl
      rw [this, ← residueAlgHom_apply, AlgHom.commutes, IsScalarTower.algebraMap_apply vk.integer F (ResidueField R)]
      exact L.algebraMap_mem _
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hTA (add_mem hx hy)⟩ : R) = ⟨x, hTA hx⟩ + ⟨y, hTA hy⟩ := rfl
      rw [this, (residue R).map_add]; exact L.add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hTA (mul_mem hx hy)⟩ : R) = ⟨x, hTA hx⟩ * ⟨y, hTA hy⟩ := rfl
      rw [this, map_mul]; exact L.mul_mem ihx ihy
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := residue_surjective x
  obtain ⟨a, ha, b, hb, hbu, hg⟩ := hloc g g.2
  have hb0 : residue R ⟨b, hTA hb⟩ ≠ 0 := (isUnitIn_iff_residue_ne_zero R ⟨b, hTA hb⟩).1 hbu
  have hgb : g * ⟨b, hTA hb⟩ = ⟨a, hTA ha⟩ := by
    apply Subtype.ext
    change (g : K) * b = a
    rw [hg, div_mul_cancel₀ _ hbu.2.1]
  have : residue R g = residue R ⟨a, hTA ha⟩ / residue R ⟨b, hTA hb⟩ := by
    rw [← hgb, map_mul, mul_div_cancel_right₀ _ hb0]
  rw [this]
  exact L.div_mem (hA a ha) (hA b hb)

theorem perfectField_residueConstantsField [IsAlgClosed k] (hk : ¬ ∀ c : k, algebraMap k K c ∈ R) : PerfectField (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk) := by
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk)
  · exact .ofCharZero
  · haveI := PerfectRing.ofSurjective (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk) p (fun x => by
      obtain ⟨a, rfl⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstantsField_surjective R hk x
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hp.out.pos
      have hb1 : vk b ≤ 1 := by
        by_contra h
        have h2 := one_lt_pow₀ (not_le.1 h) hp.out.ne_zero
        rw [← map_pow, hb] at h2
        exact absurd a.2 (not_le.2 h2)
      refine ⟨CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstantsField R hk ⟨b, hb1⟩, ?_⟩
      rw [frobenius_def, ← map_pow]
      exact congrArg _ (Subtype.ext hb))
    exact PerfectRing.toPerfectField (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk) p

theorem exists_isResidueTranscendenceBasis_subset_generators [IsAlgClosed k] (T : Finset K) (hTA : Algebra.adjoin vk.integer (T : Set K) ≤ R)
    (hloc : ∀ x ∈ R, ∃ a ∈ Algebra.adjoin vk.integer (T : Set K), ∃ b ∈ Algebra.adjoin vk.integer (T : Set K), IsUnitIn R b ∧ x = a / b) :
    ∃ (d : ℕ) (W : Fin d → K), (∀ i, W i ∈ T) ∧ IsResidueTranscendenceBasis R W ∧
      ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
        aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
        IsUnitIn R (aeval (fun o => Option.elim o f W) (pderiv none q)) := by
  by_cases hk : ∀ c : k, algebraMap k K c ∈ R
  · letI : Algebra k (ResidueField R) := ((residue R).comp (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.constantsHom R hk)).toAlgebra
    haveI : IsScalarTower vk.integer k (ResidueField R) := IsScalarTower.of_algebraMap_eq (fun x => rfl)
    refine exists_isResidueTranscendenceBasis_subset_of_adjoin_eq_top R k (fun σ q => ?_) T (fun t ht => hTA (Algebra.subset_adjoin ht)) (adjoin_residue_generators_eq_top R k T hTA hloc)
    by_cases hq : q = 0
    · exact ⟨1, 0, one_ne_zero, by simp [hq]⟩
    · obtain ⟨c, hc, -, hP⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_isPrimitive_C_inv_mul (vk := vk) q hq
      obtain ⟨q₀, h⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_map_eq_of_valuation_coeff_le_one _ hP.1
      exact ⟨c⁻¹, q₀, inv_ne_zero hc, h⟩
  · letI : Algebra vk.integer (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk) := (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstantsField R hk).toAlgebra
    haveI : IsScalarTower vk.integer (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk) (ResidueField R) := IsScalarTower.of_algebraMap_eq (fun x => rfl)
    haveI : PerfectField (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk) := perfectField_residueConstantsField R hk
    exact exists_isResidueTranscendenceBasis_subset_of_adjoin_eq_top R (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk) (fun σ q => by
      obtain ⟨q₀, h⟩ := map_surjective (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstantsField R hk) (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstantsField_surjective R hk) q
      exact ⟨1, q₀, one_ne_zero, by rw [map_one, one_mul]; exact h⟩) T (fun t ht => hTA (Algebra.subset_adjoin ht))
      (adjoin_residue_generators_eq_top R (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField R hk) T hTA hloc)

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
