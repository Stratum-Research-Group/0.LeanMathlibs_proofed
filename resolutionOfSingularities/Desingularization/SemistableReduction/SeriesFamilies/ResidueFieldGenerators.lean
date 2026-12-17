import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.SeriesFamilies.SeparatingTranscendenceBasis
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogRegularModels IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff_isUnit (R : Subalgebra k K) (x : R) : Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : R)) (Subtype.ext (by simp [h0]))
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_coe_iff_residue_ne_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ residue R x ≠ 0 := by
  rw [isUnitIn_coe_iff_isUnit, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem mem_nonUnits_coe_iff_mem_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ x ∈ maximalIdeal R := by
  simp only [Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq, isUnitIn_coe_iff_isUnit, SetLike.coe_mem, true_and, mem_maximalIdeal,
    mem_nonunits_iff]

theorem mem_nonUnits_coe_iff_residue_eq_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ residue R x = 0 := by
  rw [mem_nonUnits_coe_iff_mem_maximalIdeal, residue_eq_zero_iff]

theorem nonUnits_eq_image_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] :
    Desingularization.LogRegularModels.nonUnits R = ((↑) : R → K) '' (maximalIdeal R : Set R) := by
  ext f; constructor
  · rintro ⟨hf, h⟩; exact ⟨⟨f, hf⟩, (mem_nonUnits_coe_iff_mem_maximalIdeal R ⟨f, hf⟩).1 ⟨hf, h⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (mem_nonUnits_coe_iff_mem_maximalIdeal R x).2 hx

theorem spanIn_image_eq_image_span (R : Subalgebra k K) (T : Set R) :
    Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold Desingularization.LogRegularModels.spanIn
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

theorem mem_spanIn_singleton (R : Subalgebra k K) (a x : K) :
    x ∈ Desingularization.LogRegularModels.spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold Desingularization.LogRegularModels.spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radical_subset_of_pow_mem_spanIn (R : Subalgebra k K) {a b : K} (N : ℕ) (h : a ^ N ∈ Desingularization.LogRegularModels.spanIn R {b}) :
    Desingularization.LogRegularModels.radical R {a} ⊆ Desingularization.LogRegularModels.radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  rw [mem_spanIn_singleton] at h hn
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨r, hr, hra⟩ := hn
  refine ⟨hf, n * N, (mem_spanIn_singleton R _ _).2 ⟨r ^ N * s, R.mul_mem (R.pow_mem hr N) hs, ?_⟩⟩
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

theorem exists_mvPolynomial_eval_eq_and_pderiv_eval_eq {d : ℕ} (Wb : Fin d → κ) (x : κ) (P : Polynomial κ)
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

theorem exists_mvPolynomial_eval_eq_zero_pderiv_ne_zero {d : ℕ} (Wb : Fin d → κ) (x : κ)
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
  obtain ⟨q, hq0, hq1⟩ := exists_mvPolynomial_eval_eq_and_pderiv_eval_eq Wb x P hPc
  refine ⟨q, ?_, ?_⟩
  · rw [hq0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, h0, mul_zero]
  · rw [hq1, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact mul_ne_zero hD h1

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R]

noncomputable def residueAlgHom : R →ₐ[k] ResidueField R := IsScalarTower.toAlgHom k R (ResidueField R)

theorem residueAlgHom_apply (x : R) : residueAlgHom R x = residue R x := by
  simp [residueAlgHom, ResidueField.algebraMap_eq]

theorem aeval_coe {σ : Type*} (g : σ → R) (p : MvPolynomial σ k) :
    aeval (fun i => (g i : K)) p = ((aeval g p : R) : K) :=
  (comp_aeval_apply (f := g) R.val p).symm

theorem residue_aeval {σ : Type*} (g : σ → R) (p : MvPolynomial σ k) :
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

theorem trdeg_residueField_eq_of_isResidueBasis {d : ℕ} (W : Fin d → K) (hR : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W) :
    Algebra.trdeg k (ResidueField R) = d := by
  have hW : ∀ i, W i ∈ R := fun i => by
    have := (hR.1 (X i) (X_ne_zero i)).1
    simpa using this
  set w : Fin d → R := fun i => ⟨W i, hW i⟩
  have hWw : W = fun i => ((w i : R) : K) := rfl
  set Wb : Fin d → ResidueField R := fun i => residue R (w i)
  have hind : AlgebraicIndependent k Wb := by
    rw [algebraicIndependent_iff]
    intro p hp; by_contra hne
    have hu := hR.1 p hne
    rw [hWw, aeval_coe, isUnitIn_coe_iff_residue_ne_zero, residue_aeval] at hu
    exact hu hp
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range Wb)) (ResidueField R) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨g, rfl⟩ := residue_surjective x
    obtain ⟨q, hq0, hq⟩ := hR.2 g g.2
    rw [hWw, optionElim_coe, aeval_coe, mem_nonUnits_coe_iff_residue_eq_zero, residue_aeval, residue_optionElim] at hq
    by_contra ht
    have := (AlgebraicIndependent.option_iff (a := residue R g)).2 ⟨hind, ht⟩
    exact hq0 ((algebraicIndependent_iff.1 this) q hq)
  have hb : IsTranscendenceBasis k Wb := hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

theorem exists_residueBasis_subset_of_adjoin_residue_eq_top [PerfectField k] (T : Finset K) (hTR : ∀ t ∈ T, t ∈ R)
    (hgen : IntermediateField.adjoin k (Set.range fun t : T => residue R ⟨(t : K), hTR t t.2⟩) = ⊤) :
    ∃ (d : ℕ) (W : Fin d → K), (∀ i, W i ∈ T) ∧ Algebra.trdeg k (ResidueField R) = d ∧ Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W ∧
      ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k,
        aeval (fun o => Option.elim o f W) q ∈ Desingularization.LogRegularModels.nonUnits R ∧
        Desingularization.LogRegularModels.IsUnitIn R (aeval (fun o => Option.elim o f W) (pderiv none q)) := by
  classical
  set Tb : Finset (ResidueField R) :=
    (Finset.univ : Finset {x // x ∈ T}).image fun t : {x // x ∈ T} => residue R ⟨t.1, hTR t.1 t.2⟩
  have hTb : IntermediateField.adjoin k (Tb : Set (ResidueField R)) = ⊤ := by
    rw [← hgen]; congr 1; ext x
    simp [Tb]
  obtain ⟨s, hsT, hs, hsep⟩ := exists_subset_isTranscendenceBasis_and_isSeparable Tb hTb
  set d := s.card
  let eq : Fin d ≃ s := s.equivFin.symm
  set Wb : Fin d → ResidueField R := fun i => (eq i : ResidueField R)
  have hrange : Set.range Wb = (s : Set (ResidueField R)) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (eq i).2
    · intro hx; exact ⟨eq.symm ⟨x, hx⟩, by simp [Wb]⟩
  have hind : AlgebraicIndependent k Wb := hs.1.comp eq eq.injective
  have hsepx : ∀ x : ResidueField R, IsSeparable (IntermediateField.adjoin k (Set.range Wb)) x := by
    rw [hrange]; exact fun x => Algebra.IsSeparable.isSeparable _ x
  have hlift : ∀ i, ∃ t : K, ∃ ht : t ∈ T, residue R ⟨t, hTR t ht⟩ = Wb i := by
    intro i
    have : Wb i ∈ Tb := hsT (eq i).2
    obtain ⟨⟨t, ht⟩, -, h⟩ := Finset.mem_image.1 this
    exact ⟨t, ht, h⟩
  choose t ht hres using hlift
  set w : Fin d → R := fun i => ⟨t i, hTR _ (ht i)⟩
  have hwb : (fun i => residue R (w i)) = Wb := funext hres
  have key : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k,
      aeval (fun o => Option.elim o f (fun i => (w i : K))) q ∈ Desingularization.LogRegularModels.nonUnits R ∧
      Desingularization.LogRegularModels.IsUnitIn R (aeval (fun o => Option.elim o f (fun i => (w i : K))) (pderiv none q)) := by
    intro f hf
    obtain ⟨q, hq0, hq1⟩ := exists_mvPolynomial_eval_eq_zero_pderiv_ne_zero Wb (residue R ⟨f, hf⟩) (hsepx _)
    refine ⟨q, ?_, ?_⟩
    · have e1 := optionElim_coe R ⟨f, hf⟩ w
      simp only at e1
      rw [e1, aeval_coe, mem_nonUnits_coe_iff_residue_eq_zero, residue_aeval, residue_optionElim, hwb]; exact hq0
    · have e1 := optionElim_coe R ⟨f, hf⟩ w
      simp only at e1
      rw [e1, aeval_coe, isUnitIn_coe_iff_residue_ne_zero, residue_aeval, residue_optionElim, hwb]; exact hq1
  refine ⟨d, fun i => (w i : K), ht, ?_, ⟨?_, ?_⟩, key⟩
  · rw [← hs.cardinalMk_eq_trdeg]; simp [d]
  · intro p hp
    rw [aeval_coe, isUnitIn_coe_iff_residue_ne_zero, residue_aeval, hwb]
    exact fun h => hp (algebraicIndependent_iff.1 hind p h)
  · intro f hf
    obtain ⟨q, hq0, hq1⟩ := key f hf
    refine ⟨q, ?_, hq0⟩
    rintro rfl
    simp only [map_zero] at hq1
    exact hq1.2.1 rfl

theorem adjoin_residue_generators_eq_top (T : Finset K) (hTA : Algebra.adjoin k (T : Set K) ≤ R)
    (hloc : ∀ x ∈ R, ∃ a ∈ Algebra.adjoin k (T : Set K), ∃ b ∈ Algebra.adjoin k (T : Set K), Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b) :
    IntermediateField.adjoin k (Set.range fun t : {x // x ∈ T} =>
      residue R ⟨t.1, hTA (Algebra.subset_adjoin t.2)⟩) = ⊤ := by
  set L := IntermediateField.adjoin k (Set.range fun t : {x // x ∈ T} =>
      residue R ⟨t.1, hTA (Algebra.subset_adjoin t.2)⟩)
  have hA : ∀ y (hy : y ∈ Algebra.adjoin k (T : Set K)), residue R ⟨y, hTA hy⟩ ∈ L := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨⟨x, hx⟩, rfl⟩
    | algebraMap c =>
      have : (⟨algebraMap k K c, hTA (Subalgebra.algebraMap_mem _ c)⟩ : R) = algebraMap k R c := rfl
      rw [this, ← residueAlgHom_apply, AlgHom.commutes]
      exact L.algebraMap_mem c
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hTA (add_mem hx hy)⟩ : R) = ⟨x, hTA hx⟩ + ⟨y, hTA hy⟩ := rfl
      rw [this, map_add]; exact L.add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hTA (mul_mem hx hy)⟩ : R) = ⟨x, hTA hx⟩ * ⟨y, hTA hy⟩ := rfl
      rw [this, map_mul]; exact L.mul_mem ihx ihy
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := residue_surjective x
  obtain ⟨a, ha, b, hb, hbu, hg⟩ := hloc g g.2
  have hb0 : residue R ⟨b, hTA hb⟩ ≠ 0 := (isUnitIn_coe_iff_residue_ne_zero R ⟨b, hTA hb⟩).1 hbu
  have hgb : g * ⟨b, hTA hb⟩ = ⟨a, hTA ha⟩ := by
    apply Subtype.ext
    change (g : K) * b = a
    rw [hg, div_mul_cancel₀ _ hbu.2.1]
  have : residue R g = residue R ⟨a, hTA ha⟩ / residue R ⟨b, hTA hb⟩ := by
    rw [← hgb, map_mul, mul_div_cancel_right₀ _ hb0]
  rw [this]
  exact L.div_mem (hA a ha) (hA b hb)

end
end Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
