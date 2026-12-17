import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.UnramifiedSubextension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction

theorem exists_unramified_lift (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    UnramifiedLift p w C := by
  classical
  intro hp hS F G θ hFiso hGc' hθ1 hG0 hG1
  obtain ⟨hθFint, hθint, hfd⟩ := exists_unramified_subextension p w C hp hS F G θ hFiso hGc' hθ1 hG0 hG1
  set θb := residueMap w θ with hθb
  set kF : Subfield (residueField w) := specialFiberResidueField (w := w) F.toSubfield with hkF
  have hkmem : ∀ a ∈ F, w a ≤ 1 → residueMap w a ∈ kF := fun a ha h1 => residue_mem_residueSubfield (w := w) ha h1
  have hind : ∀ b : Fin (minpoly F θ).natDegree → kF,
      ∑ j, (b j : residueField w) * θb ^ (j : ℕ) = 0 → ∀ j, b j = 0 := by
    intro b hb
    have hli := (linearIndependent_pow (K := kF) θb).comp (Fin.castLE hfd) (Fin.castLE_injective hfd)
    refine (Fintype.linearIndependent_iff.1 hli) b ?_
    rw [← hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Fin.val_castLE, Algebra.smul_def]
    rfl
  have horth : ∀ c : Fin (minpoly F θ).natDegree → Ω, (∀ j, c j ∈ F) →
      w (∑ j, c j * θ ^ (j : ℕ)) = Finset.univ.sup fun j => w (c j) := by
    intro c hc
    by_cases hall : ∀ j, c j = 0
    · simp only [hall, zero_mul, Finset.sum_const_zero, map_zero]
      exact (le_antisymm (Finset.sup_le fun j _ => by simp) zero_le).symm
    push Not at hall
    obtain ⟨j1, hj1⟩ := hall
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j1, Finset.mem_univ _⟩ fun j => w (c j)
    have hc0 : c j0 ≠ 0 := by
      intro h0
      have := Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ j1)
      rw [hj0, h0, map_zero] at this
      exact hj1 ((w.zero_iff).1 (le_antisymm this zero_le))
    have hwc0 : w (c j0) ≠ 0 := (w.ne_zero_iff).2 hc0
    obtain ⟨dd, hdd⟩ : ∃ dd : Fin (minpoly F θ).natDegree → Ω, dd = fun j => c j / c j0 := ⟨_, rfl⟩
    have hdF : ∀ j, dd j ∈ F := fun j => by rw [hdd]; exact div_mem (hc j) (hc j0)
    have hd1 : ∀ j, w (dd j) ≤ 1 := fun j => by
      rw [hdd, map_div₀, div_le_one (pos_iff_ne_zero.2 hwc0), ← hj0]
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ j)
    have hd0 : dd j0 = 1 := by rw [hdd]; exact div_self hc0
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (minpoly F θ).natDegree)),
        w (dd j * θ ^ (j : ℕ)) ≤ 1 := fun j _ => le_mul (hd1 j) (le_pow hθ1 _)
    have hS1 : w (∑ j, dd j * θ ^ (j : ℕ)) = 1 := by
      refine valuation_eq_one_of_residue_ne_zero (le_sum _ _ hterm) fun h0 => ?_
      rw [residue_sum _ _ hterm] at h0
      have := hind (fun j => ⟨residueMap w (dd j), hkmem _ (hdF j) (hd1 j)⟩) (by
        rw [← h0]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [residue_mul (hd1 j) (le_pow hθ1 _), residue_pow hθ1]) j0
      have h1 : residueMap w (dd j0) = 0 := congrArg Subtype.val this
      rw [hd0, residue_one] at h1
      exact one_ne_zero h1
    have hsplit : ∑ j, c j * θ ^ (j : ℕ) = c j0 * ∑ j, dd j * θ ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdd]; field_simp
    rw [hsplit, map_mul, hS1, mul_one, hj0]
  have hrep : ∀ b ∈ adjoin F ({θ} : Set Ω), ∃ c : Fin (minpoly F θ).natDegree → Ω,
      (∀ j, c j ∈ F) ∧ b = ∑ j, c j * θ ^ (j : ℕ) := by
    intro b hb
    obtain ⟨q, hq⟩ := exists_polynomial_eq hθFint.isAlgebraic hb
    set g := minpoly F θ
    have hgm : g.Monic := minpoly.monic hθFint
    set q0 := q %ₘ g
    have hq0 : aeval θ q = aeval θ q0 := by
      conv_lhs => rw [← modByMonic_add_div q g]
      rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
    have hdeg : q0.natDegree < g.natDegree :=
      natDegree_modByMonic_lt q hgm (minpoly.ne_one F θ)
    refine ⟨fun j => (q0.coeff j : Ω), fun j => (q0.coeff j).2, ?_⟩
    rw [hq, hq0, aeval_eq_sum_range' hdeg, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; rfl
  have hbar : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ F) → (∀ i, w (H.coeff i) ≤ 1) →
      ∃ Hb : Polynomial kF, Hb.map (algebraMap kF (residueField w)) = reduction w H ∧ Hb.degree ≤ H.natDegree := by
    intro H hHF hH1
    refine ⟨∑ i ∈ Finset.range (H.natDegree + 1), monomial i ⟨residueMap w (H.coeff i), hkmem _ (hHF i) (hH1 i)⟩,
      ?_, ?_⟩
    · rw [Polynomial.map_sum, reduction]
      exact Finset.sum_congr rfl fun i _ => by rw [map_monomial]; rfl
    · refine (degree_sum_le _ _).trans (Finset.sup_le fun i hi => (degree_monomial_le _ _).trans ?_)
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine ⟨hθFint, ?_, horth, ?_, ?_⟩
  · refine le_antisymm ?_ hfd
    have hgm : (minpoly F θ).Monic := minpoly.monic hθFint
    have hmin : θ ^ (minpoly F θ).natDegree = ∑ k : Fin (minpoly F θ).natDegree,
        (-(((minpoly F θ).coeff k : F) : Ω)) * θ ^ (k : ℕ) := by
      have h0 := minpoly.aeval F θ
      rw [aeval_eq_sum_range, Finset.sum_range_succ, hgm.coeff_natDegree, one_smul] at h0
      rw [← Finset.sum_range (fun k => (-(((minpoly F θ).coeff k : F) : Ω)) * θ ^ k)]
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h0]
      congr 1
    have hsup := horth (fun k => -(((minpoly F θ).coeff k : F) : Ω)) (fun k => F.neg_mem ((minpoly F θ).coeff k).2)
    rw [← hmin] at hsup
    have hgc1 : ∀ i, w (((minpoly F θ).map (algebraMap F Ω)).coeff i) ≤ 1 := by
      intro i
      rw [coeff_map]
      by_cases h1 : i < (minpoly F θ).natDegree
      · have := Finset.le_sup (f := fun k : Fin (minpoly F θ).natDegree => w (-(((minpoly F θ).coeff k : F) : Ω)))
          (Finset.mem_univ ⟨i, h1⟩)
        rw [← hsup, w.map_neg] at this
        exact this.trans (le_pow hθ1 _)
      · by_cases h2 : i = (minpoly F θ).natDegree
        · rw [h2, hgm.coeff_natDegree, map_one, map_one]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero]; exact zero_le
    have hgF : ∀ i, ((minpoly F θ).map (algebraMap F Ω)).coeff i ∈ F := fun i => by
      rw [coeff_map]; exact ((minpoly F θ).coeff i).2
    obtain ⟨Hb, hHb, hHbd⟩ := hbar _ hgF hgc1
    have hnd : ((minpoly F θ).map (algebraMap F Ω)).natDegree = (minpoly F θ).natDegree :=
      natDegree_map _
    have hredne : reduction w ((minpoly F θ).map (algebraMap F Ω)) ≠ 0 := by
      intro h0
      have := congrArg (fun q => q.coeff (minpoly F θ).natDegree) h0
      simp only [coeff_reduction, coeff_zero, coeff_map, hgm.coeff_natDegree, map_one, residue_one] at this
      exact one_ne_zero this
    have hHb0 : Hb ≠ 0 := fun h0 => hredne (by rw [← hHb, h0, Polynomial.map_zero])
    have hHbroot : aeval θb Hb = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hHb, ← residue_eval hgc1 hθ1, eval_map, ← aeval_def, minpoly.aeval,
        residue_zero]
    have := minpoly.degree_le_of_ne_zero kF θb hHb0 hHbroot
    rw [hnd] at hHbd
    exact natDegree_le_of_degree_le (this.trans hHbd)
  · intro b hb hb0
    obtain ⟨c, hcF, hbc⟩ := hrep b hb
    have hne : ∃ j, c j ≠ 0 := by
      by_contra h
      push Not at h
      exact hb0 (by rw [hbc]; simp [h])
    obtain ⟨j1, hj1⟩ := hne
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j1, Finset.mem_univ _⟩ fun j => w (c j)
    exact ⟨c j0, hcF j0, by rw [hbc, horth c hcF, hj0]⟩
  · intro b hb hb1
    obtain ⟨c, hcF, hbc⟩ := hrep b hb
    have hc1 : ∀ j, w (c j) ≤ 1 := fun j =>
      (Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ j)).trans (by rw [← horth c hcF, ← hbc]; exact hb1)
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (minpoly F θ).natDegree)),
        w (c j * θ ^ (j : ℕ)) ≤ 1 := fun j _ => le_mul (hc1 j) (le_pow hθ1 _)
    rw [hbc, residue_sum _ _ hterm]
    refine sum_mem fun j _ => ?_
    rw [residue_mul (hc1 j) (le_pow hθ1 _), residue_pow hθ1]
    exact mul_mem ((adjoin kF ({θb} : Set (residueField w))).algebraMap_mem ⟨_, hkmem _ (hcF j) (hc1 j)⟩)
      (pow_mem (mem_adjoin_simple_self kF θb) _)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
