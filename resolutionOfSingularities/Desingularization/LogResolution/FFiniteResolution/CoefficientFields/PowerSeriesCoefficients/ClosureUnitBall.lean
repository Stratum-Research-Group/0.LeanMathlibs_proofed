import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ResidueFieldLift
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ResidueSubfieldOfValuation
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.AbhyankarInequality.FrobeniusPowComap
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem ne_zero_of_valuation_eq_one {x : L} (h : v x = 1) : x ≠ 0 := by
  rintro rfl; simp at h

variable (v) in
def centerSubring (B : Subalgebra k L) : Subring L where
  carrier := Desingularization.LogResolution.LocalMonomialization.centerLocalization v B
  one_mem' := ⟨1, one_mem _, 1, one_mem _, map_one v, (div_one 1).symm⟩
  zero_mem' := ⟨0, zero_mem _, 1, one_mem _, map_one v, (zero_div 1).symm⟩
  add_mem' := by
    rintro _ _ ⟨g1, hg1, h1, hh1, hw1, rfl⟩ ⟨g2, hg2, h2, hh2, hw2, rfl⟩
    refine ⟨g1 * h2 + g2 * h1, add_mem (mul_mem hg1 hh2) (mul_mem hg2 hh1), h1 * h2, mul_mem hh1 hh2,
      by rw [map_mul, hw1, hw2, one_mul], ?_⟩
    have := ne_zero_of_valuation_eq_one hw1; have := ne_zero_of_valuation_eq_one hw2
    field_simp
  mul_mem' := by
    rintro _ _ ⟨g1, hg1, h1, hh1, hw1, rfl⟩ ⟨g2, hg2, h2, hh2, hw2, rfl⟩
    refine ⟨g1 * g2, mul_mem hg1 hg2, h1 * h2, mul_mem hh1 hh2, by rw [map_mul, hw1, hw2, one_mul], ?_⟩
    rw [div_mul_div_comm]
  neg_mem' := by
    rintro _ ⟨g1, hg1, h1, hh1, hw1, rfl⟩
    exact ⟨-g1, neg_mem hg1, h1, hh1, hw1, by rw [neg_div]⟩

theorem mem_centerLocalization_of_mem {B : Subalgebra k L} {y : L} (hy : y ∈ B) : y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization v B :=
  ⟨y, hy, 1, one_mem _, map_one v, (div_one y).symm⟩

theorem mem_centerLocalization_of_le {B B' : Subalgebra k L} (h : B ≤ B') {y : L} (hy : y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization v B) :
    y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization v B' := by
  obtain ⟨g, hg, h', hh, hw, rfl⟩ := hy
  exact ⟨g, h hg, h', h hh, hw, rfl⟩

theorem prod_valuation_pow_pos {r : ℕ} {x : Fin r → L} (hx : Desingularization.MultiplicativelyIndependentValues v x) (d : Fin r →₀ ℕ) :
    0 < ∏ i, v (x i) ^ d i :=
  Finset.prod_pos fun i _ => pow_pos (pos_iff_ne_zero.2 (by simpa using hx.1 i)) _

theorem exists_dominant_coeff_valuation_sub_lt {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W)
    (P : MvPolynomial (Fin r) (MvPolynomial (Fin s) k)) (hP : P ≠ 0) :
    ∃ d : Fin r →₀ ℕ, P.coeff d ≠ 0 ∧
      v (eval₂ (aeval W).toRingHom x P - aeval W (P.coeff d) * ∏ i, x i ^ d i) < ∏ i, v (x i) ^ d i := by
  classical
  let T : (Fin r →₀ ℕ) → L := fun d => aeval W (P.coeff d) * ∏ i, x i ^ d i
  have hT : ∀ d ∈ P.support, v (T d) = ∏ i, v (x i) ^ d i := fun d hd => by
    simp only [T, map_mul, map_prod, map_pow, hW _ (MvPolynomial.mem_support_iff.1 hd), one_mul]
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => v (T d)) hne
  have heq : eval₂ (aeval W).toRingHom x P = ∑ d ∈ P.support, T d := by
    rw [MvPolynomial.eval₂_eq']; rfl
  refine ⟨d, MvPolynomial.mem_support_iff.1 hd, ?_⟩
  have hTd : aeval W (P.coeff d) * ∏ i, x i ^ d i = T d := rfl
  rw [heq, ← Finset.sum_erase_add _ _ hd, hTd, add_sub_cancel_right]
  refine Valuation.map_sum_lt v (ne_of_gt (prod_valuation_pow_pos hx d)) ?_
  intro d' hd'
  rw [Finset.mem_erase] at hd'
  rw [← hT d hd]
  refine lt_of_le_of_ne (hmax d' hd'.2) fun e => hd'.1 ?_
  rw [hT _ hd'.2, hT _ hd] at e
  exact Desingularization.LogResolution.Henselization.AbhyankarIndependence.prod_pow_injective_of_multiplicativelyIndependentValues hx e

theorem aeval_mem_adjoin_range {s : ℕ} (W : Fin s → L) (Q : MvPolynomial (Fin s) k) :
    aeval W Q ∈ Algebra.adjoin k (Set.range W) := by
  rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩

theorem exists_close_mem_centerLocalization_of_mem_adjoin {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W) {a : L}
    (ha : a ∈ IntermediateField.adjoin k (Set.range (Sum.elim x W))) (ha1 : v a ≤ 1) :
    ∃ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization v (Algebra.adjoin k (Set.range W)), v (a - y) < 1 := by
  classical
  have h0 : (0 : L) ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization v (Algebra.adjoin k (Set.range W)) := (centerSubring v _).zero_mem
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨_, ⟨QA, rfl⟩, _, ⟨QB, rfl⟩, rfl⟩ := ha
  change v (aeval (Sum.elim x W) QA / aeval (Sum.elim x W) QB) ≤ 1 at ha1
  change ∃ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization v (Algebra.adjoin k (Set.range W)),
    v (aeval (Sum.elim x W) QA / aeval (Sum.elim x W) QB - y) < 1
  rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.aeval_sum_elim_eq_eval_sumAlgEquiv, Desingularization.LogResolution.Henselization.AbhyankarIndependence.aeval_sum_elim_eq_eval_sumAlgEquiv] at ha1 ⊢
  set PA := sumAlgEquiv k (Fin r) (Fin s) QA
  set PB := sumAlgEquiv k (Fin r) (Fin s) QB
  by_cases hA : PA = 0
  · refine ⟨0, h0, ?_⟩; simp [hA]
  by_cases hB : PB = 0
  · refine ⟨0, h0, ?_⟩; simp [hB]
  obtain ⟨dA, hdA0, hdA⟩ := exists_dominant_coeff_valuation_sub_lt hx hW PA hA
  obtain ⟨dB, hdB0, hdB⟩ := exists_dominant_coeff_valuation_sub_lt hx hW PB hB
  set EA := eval₂ (aeval W).toRingHom x PA
  set EB := eval₂ (aeval W).toRingHom x PB
  set cA := aeval W (PA.coeff dA)
  set cB := aeval W (PB.coeff dB)
  have hcA : v cA = 1 := hW _ hdA0
  have hcB : v cB = 1 := hW _ hdB0
  have hmA : v (cA * ∏ i, x i ^ dA i) = ∏ i, v (x i) ^ dA i := by
    rw [map_mul, hcA, one_mul, map_prod]; simp [map_pow]
  have hmB : v (cB * ∏ i, x i ^ dB i) = ∏ i, v (x i) ^ dB i := by
    rw [map_mul, hcB, one_mul, map_prod]; simp [map_pow]
  have hValEA : v EA = ∏ i, v (x i) ^ dA i := by
    rw [← hmA]; exact Valuation.map_eq_of_sub_lt v (by rw [hmA]; exact hdA)
  have hEB : v EB = ∏ i, v (x i) ^ dB i := by
    rw [← hmB]; exact Valuation.map_eq_of_sub_lt v (by rw [hmB]; exact hdB)
  have hEB0 : EB ≠ 0 := by
    intro h; have := prod_valuation_pow_pos hx dB; rw [← hEB, h, map_zero] at this; exact lt_irrefl _ this
  by_cases hd : dA = dB
  · subst hd
    refine ⟨cA / cB, ⟨cA, aeval_mem_adjoin_range W _, cB, aeval_mem_adjoin_range W _, hcB, rfl⟩, ?_⟩
    have hcB0 := ne_zero_of_valuation_eq_one hcB
    have e : EA / EB - cA / cB =
        ((EA - cA * ∏ i, x i ^ dA i) * cB - (EB - cB * ∏ i, x i ^ dA i) * cA) / (EB * cB) := by
      field_simp; ring
    rw [e, map_div₀, map_mul, hcB, mul_one, hEB]
    rw [div_lt_one (prod_valuation_pow_pos hx dA)]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, hcB, mul_one]; exact hdA
    · rw [map_mul, hcA, mul_one]; exact hdB
  · refine ⟨0, h0, ?_⟩
    rw [sub_zero]
    refine lt_of_le_of_ne ha1 fun e => hd ?_
    rw [map_div₀, div_eq_one_iff_eq (by rwa [Ne, map_eq_zero]), hValEA, hEB] at e
    exact Desingularization.LogResolution.Henselization.AbhyankarIndependence.prod_pow_injective_of_multiplicativelyIndependentValues hx e

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

open scoped NNReal
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

def ResiduallyIndependent (v : Valuation L ℝ≥0) (K0 : IntermediateField k L) {n : ℕ} (u : Fin n → L) : Prop :=
  (∀ j, v (u j) = 1) ∧ ∀ (c : Fin n → K0) (j : Fin n), v (c j : L) ≤ v (∑ i, (c i : L) * u i)

theorem ResiduallyIndependent.linearIndependent {K0 : IntermediateField k L} {n : ℕ} {u : Fin n → L} (h : ResiduallyIndependent v K0 u) :
    LinearIndependent K0 u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h1 := h.2 c j
  have : ∑ i, (c i : L) * u i = 0 := by
    rw [← hc]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Algebra.smul_def]; rfl
  rw [this, map_zero, le_zero_iff, map_eq_zero] at h1
  exact Subtype.ext h1

theorem exists_maximal_residuallyIndependent {K0 : IntermediateField k L} [FiniteDimensional K0 L] :
    ∃ (n : ℕ) (u : Fin n → L), ResiduallyIndependent v K0 u ∧ ∀ u' : Fin (n + 1) → L, ¬ ResiduallyIndependent v K0 u' := by
  classical
  let S : Set ℕ := {n | ∃ u : Fin n → L, ResiduallyIndependent v K0 u}
  have hne : S.Nonempty := ⟨0, Fin.elim0, fun j => j.elim0, fun _ j => j.elim0⟩
  have hbdd : BddAbove S := ⟨Module.finrank K0 L, fun n ⟨u, hu⟩ => by
    simpa using hu.linearIndependent.fintype_card_le_finrank⟩
  obtain ⟨u, hu⟩ := Nat.sSup_mem hne hbdd
  refine ⟨sSup S, u, hu, fun u' hu' => ?_⟩
  have := le_csSup hbdd ⟨u', hu'⟩
  omega

theorem exists_valuation_add_sum_lt_one_of_not_residuallyIndependent {K0 : IntermediateField k L} {n : ℕ} {u : Fin n → L} {b : L} (hu : ResiduallyIndependent v K0 u)
    (hmax : ¬ ResiduallyIndependent v K0 (Fin.snoc u b : Fin (n + 1) → L)) (hb : v b = 1) :
    ∃ a : Fin n → L, (∀ i, a i ∈ K0 ∧ v (a i) ≤ 1) ∧ v (b + ∑ i, a i * u i) < 1 := by
  have hsn : ∀ j, v ((Fin.snoc u b : Fin (n + 1) → L) j) = 1 := by
    intro j
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · simp [hu.1 i]
    · simp [hb]
  simp only [ResiduallyIndependent, not_and, not_forall, not_le] at hmax
  obtain ⟨c, j0, hj0⟩ := hmax hsn
  rw [Fin.sum_univ_castSucc] at hj0
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hj0
  set S := ∑ i : Fin n, (c i.castSucc : L) * u i with hSdef
  set cl : L := (c (Fin.last n) : L) with hcl
  have hT : v (cl * b) = v cl := by rw [map_mul, hb, mul_one]
  have hS : ∀ i : Fin n, v (c i.castSucc : L) ≤ v S := fun i => hu.2 (fun i : Fin n => c (Fin.castSucc i)) i
  have hSle : v S ≤ max (v (S + cl * b)) (v cl) := by
    have e : S = (S + cl * b) - cl * b := by ring
    calc v S = v ((S + cl * b) - cl * b) := congrArg v e
    _ ≤ _ := by rw [← hT]; exact Valuation.map_sub _ _ _
  have hlt : v (S + cl * b) < v cl := by
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j0
    · have h1 := lt_of_lt_of_le hj0 (hS i)
      have hValSLeCl : v S ≤ v cl := by
        by_contra hC
        push Not at hC
        exact absurd hSle (not_le.2 (max_lt h1 hC))
      exact lt_of_lt_of_le h1 hValSLeCl
    · exact hj0
  have hcpos : 0 < v cl := lt_of_le_of_lt zero_le hlt
  have hC0 : cl ≠ 0 := by intro h; rw [h, map_zero] at hcpos; exact lt_irrefl _ hcpos
  refine ⟨fun i => (c i.castSucc : L) / cl, fun i => ⟨div_mem (c _).2 (c _).2, ?_⟩, ?_⟩
  · rw [map_div₀, div_le_one hcpos]
    exact (hS i).trans (hSle.trans (max_le hlt.le le_rfl))
  · have e1 : ∑ i, (c i.castSucc : L) / cl * u i = S / cl := by
      rw [hSdef, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : b + S / cl = (S + cl * b) / cl := by field_simp; ring
    rw [e1, e2, map_div₀, div_lt_one hcpos]; exact hlt

theorem exists_finite_residue_generators [Algebra.EssFiniteType k L] {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W)
    (htr : Algebra.trdeg k L ≤ ((r + s : ℕ) : Cardinal.{u})) :
    ∃ (m : ℕ) (g : Fin m → L), (∀ i, v (g i) ≤ 1) ∧
      ∀ b : L, v b ≤ 1 → ∃ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization v (Algebra.adjoin k (Set.range g)), v (b - y) < 1 := by
  classical
  set K0 := IntermediateField.adjoin k (Set.range (Sum.elim x W))
  have : FiniteDimensional K0 L := MonomialValues.finiteDimensional_adjoin_of_trdeg_le (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependent_sum_elim hx hW) htr
  obtain ⟨n, u, hu, hmax⟩ := exists_maximal_residuallyIndependent (v := v) (K0 := K0)
  have hW1 : ∀ i, v (W i) = 1 := fun i => by simpa using hW (X i) (X_ne_zero i)
  refine ⟨s + n, Fin.append W u, fun i => ?_, fun b hb => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, hW1]
    · rw [Fin.append_right, hu.1]
  set B := Algebra.adjoin k (Set.range (Fin.append W u))
  have hAdjoinWLeB : Algebra.adjoin k (Set.range W) ≤ B :=
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd n i, Fin.append_left _ _ _⟩)
  have huB : ∀ j, u j ∈ B := fun j => Algebra.subset_adjoin ⟨Fin.natAdd s j, Fin.append_right _ _ _⟩
  rcases lt_or_eq_of_le hb with hb1 | hb1
  · exact ⟨0, (centerSubring v B).zero_mem, by rwa [sub_zero]⟩
  obtain ⟨a, ha, hab⟩ := exists_valuation_add_sum_lt_one_of_not_residuallyIndependent hu (hmax _) hb1
  choose y hy hay using fun i => exists_close_mem_centerLocalization_of_mem_adjoin hx hW (ha i).1 (ha i).2
  refine ⟨-∑ i, y i * u i, ?_, ?_⟩
  · exact (centerSubring v B).neg_mem ((centerSubring v B).sum_mem fun i _ =>
      (centerSubring v B).mul_mem (mem_centerLocalization_of_le hAdjoinWLeB (hy i)) (mem_centerLocalization_of_mem (huB i)))
  · have e : b - -∑ i, y i * u i = (b + ∑ i, a i * u i) - ∑ i, (a i - y i) * u i := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hab ?_)
    refine Valuation.map_sum_lt v one_ne_zero fun i _ => ?_
    rw [map_mul, hu.1, mul_one]; exact hay i

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem residueFieldFG : ResidueFieldFG.{u} p := by
  intro Ω _ _ _ w _ κ L _ hV hC
  obtain ⟨hEF, hk, -⟩ := hV
  have hTriv : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => hk c hc
  obtain ⟨x, hx⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_restrict hTriv L
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hTriv L
  have htr : Algebra.trdeg κ L ≤
      ((Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) : Cardinal.{u}) := by
    unfold Desingularization.LogResolution.LocalMonomialization.HasPosCorank at hC; exact not_lt.1 hC
  obtain ⟨m, g, hg1, hgen⟩ := ResidualIndependence.exists_finite_residue_generators hx hW htr
  have hmap : ∀ z ∈ Algebra.adjoin κ (Set.range g),
      (z : Ω) ∈ Algebra.adjoin κ (Set.range fun i => (g i : Ω)) := by
    intro z hz
    have := (Subalgebra.mem_map (f := IsScalarTower.toAlgHom κ L Ω)).2 ⟨z, hz, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at this
    exact this
  refine ⟨m, fun i => (g i : Ω), fun i => ⟨(g i).2, hg1 i⟩, fun b hb hb1 => ?_⟩
  obtain ⟨_, ⟨P, hP, Q, hQ, hQ1, rfl⟩, hby⟩ := hgen ⟨b, hb⟩ hb1
  refine ⟨(P : Ω) / Q, ⟨P, hmap P hP, Q, hmap Q hQ, hQ1, rfl⟩, ?_⟩
  exact hby

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

variable (p : ℕ) [Fact p.Prime]

theorem isPBasis_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {N : ℕ} {t : Fin N → R}
    (ht : ThickLocalUniformization.IsPBasis p t) : ThickLocalUniformization.IsPBasis p (fun j => e (t j)) := by
  intro f
  obtain ⟨a, ha, huniq⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun b hb => ?_⟩
  · have := congrArg e ha
    simp only [RingEquiv.apply_symm_apply, map_sum, map_mul, map_prod, map_pow] at this
    exact this
  · have h2 : e.symm f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (e.symm (b I)) ^ p := by
      rw [hb]; simp [map_sum, map_mul, map_prod, map_pow]
    have := huniq _ h2
    funext I; rw [← this]; simp

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_triviallyValued_subfield_lift_of_isAdicComplete [CharP Ω p] (κ : Subfield Ω) (A C : Subring Ω) (hAC : A ≤ C) (hC1 : ∀ c ∈ C, w c ≤ 1)
    (hκA : ∀ a : κ, (a : Ω) ∈ A)
    (hinv : ∀ y ∈ A, w y = 1 → y⁻¹ ∈ A)
    (π : C) (hπ1 : w (π : Ω) < 1) (hsmall : ∀ y ∈ A, w y < 1 → w y ≤ w (π : Ω))
    (hdiv : ∀ c : C, w (c : Ω) ≤ w (π : Ω) → ∃ d : C, c = π * d)
    (hadic : IsAdicComplete (Ideal.span {π}) C)
    {N : ℕ} (u : Fin N → Ω) (hu : ∀ j, u j ∈ A)
    (hind : ∀ b : (Fin N → Fin p) → Ω, (∀ J, b J ∈ A) →
      w (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, w (b J) < 1)
    (hspan : ∀ y ∈ A, ∃ c : (Fin N → Fin p) → Ω, (∀ J, c J ∈ A) ∧
      w (y - ∑ J, (∏ j, u j ^ (J j : ℕ)) * c J ^ p) < 1) :
    ∃ κ' : Subfield Ω, (∀ a ∈ κ', a ∈ C) ∧ IsTriviallyValued w κ' ∧ ThickLocalUniformization.IsFFinite κ' p ∧
      (∃ uκ : Fin N → κ', (∀ j, (uκ j : Ω) = u j) ∧ ThickLocalUniformization.IsPBasis p uκ) ∧
      (∀ y ∈ A, ∃ c ∈ κ', w (c - y) ≤ w (π : Ω)) ∧
      ∃ ι : κ →+* Ω, ∀ a : κ, ι a ∈ κ' ∧ w (ι a - a) ≤ w (π : Ω) := by
  classical
  have hA1 : ∀ y ∈ A, w y ≤ 1 := fun y hy => hC1 y (hAC hy)
  let nn : Ideal A := TriviallyValuedLift.ltOneIdeal A hA1
  have hmem : ∀ y : A, y ∈ nn ↔ w (y : Ω) < 1 := fun y => Iff.rfl
  have hmax : nn.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
    · have := (hmem 1).1 h; simp at this
    · have hx1 : w (x : Ω) = 1 := le_antisymm (hA1 _ x.2) (not_lt.1 ((hmem x).not.1 hx))
      have hxi : (x : Ω)⁻¹ ∈ A := hinv _ x.2 hx1
      have hx0 : (x : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hx1; exact zero_ne_one hx1
      have e : (⟨(x : Ω)⁻¹, hxi⟩ : A) * x = 1 := Subtype.ext (by simp [hx0])
      rw [← e]; exact J.mul_mem_left _ hxJ
  let _ : Field (A ⧸ nn) := Ideal.Quotient.field nn
  let κA : κ →+* A := κ.subtype.codRestrict A hκA
  let κR : κ →+* A ⧸ nn := (Ideal.Quotient.mk nn).comp κA
  have : CharP (A ⧸ nn) p := charP_of_injective_ringHom κR.injective p
  let t : Fin N → A ⧸ nn := fun j => Ideal.Quotient.mk nn ⟨u j, hu j⟩
  have hsurj := Ideal.Quotient.mk_surjective (I := nn)
  have ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t := by
    refine Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => ?_) (fun a ha I => ?_)
    · obtain ⟨y, rfl⟩ := hsurj f
      obtain ⟨c, hcA, hc⟩ := hspan y y.2
      refine ⟨fun J => Ideal.Quotient.mk nn ⟨c J, hcA J⟩, ?_⟩
      rw [← sub_eq_zero]
      have e : (Ideal.Quotient.mk nn y) - ∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * (Ideal.Quotient.mk nn ⟨c J, hcA J⟩) ^ p
          = Ideal.Quotient.mk nn (y - ∑ J, (∏ j, (⟨u j, hu j⟩ : A) ^ (J j : ℕ)) * ⟨c J, hcA J⟩ ^ p) := by
        simp only [t, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_sub, map_sum, map_prod, map_pow, map_mul]
      rw [e, Ideal.Quotient.eq_zero_iff_mem, hmem]
      push_cast
      exact hc
    · choose b hb using fun J => hsurj (a J)
      have hsum : Ideal.Quotient.mk nn (∑ J, (∏ j, (⟨u j, hu j⟩ : A) ^ (J j : ℕ)) * b J ^ p) = 0 := by
        rw [← ha]; simp only [t, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_sum, map_mul, map_prod, map_pow, hb]
      rw [Ideal.Quotient.eq_zero_iff_mem, hmem] at hsum
      push_cast at hsum
      have h := hind (fun J => (b J : Ω)) (fun J => (b J).2) hsum
      rw [← hb I, Ideal.Quotient.eq_zero_iff_mem, hmem]; exact h I
  let incl : A →+* C := Subring.inclusion hAC
  have hincl : ∀ y : A, ((incl y : C) : Ω) = y := fun y => rfl
  let φ₀ : A ⧸ nn →+* C ⧸ Ideal.span {π} :=
    Ideal.Quotient.lift nn ((Ideal.Quotient.mk _).comp incl) (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      obtain ⟨d, hd⟩ := hdiv (incl a) (hsmall _ a.2 ha)
      exact ⟨d, by rw [hd, mul_comm]⟩)
  have hφ₀ : ∀ y : A, φ₀ (Ideal.Quotient.mk nn y) = Ideal.Quotient.mk _ (incl y) := fun y => rfl
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pBasisLiftUniqueOfAdicComplete p (A ⧸ nn) C t ht (Ideal.span {π}) hadic φ₀
    (fun j => incl ⟨u j, hu j⟩) (fun j => (hφ₀ _).symm)
  have hclose : ∀ y : A, w ((φ (Ideal.Quotient.mk nn y) : Ω) - y) ≤ w (π : Ω) := by
    intro y
    have h1 : Ideal.Quotient.mk (Ideal.span {π}) (φ (Ideal.Quotient.mk nn y)) =
        Ideal.Quotient.mk (Ideal.span {π}) (incl y) := by
      rw [← hφ₀]; exact congrArg (fun f => f (Ideal.Quotient.mk nn y)) hφ1
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h1
    obtain ⟨c, hc⟩ := h1
    have e : (φ (Ideal.Quotient.mk nn y) : Ω) - y = (c : Ω) * π := by
      have h := congrArg Subtype.val hc
      simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub] at h
      rw [← hincl y]; exact h.symm
    rw [e, map_mul]
    exact mul_le_of_le_one_left zero_le (hC1 _ c.2)
  let φ' : A ⧸ nn →+* Ω := C.subtype.comp φ
  have hφ' : ∀ r, φ' r = (φ r : Ω) := fun r => rfl
  have hinj : Function.Injective φ'.rangeRestrictField := φ'.rangeRestrictField.injective
  have hsur : Function.Surjective φ'.rangeRestrictField := by
    rintro ⟨a, ha⟩
    obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.1 ha
    exact ⟨r, Subtype.ext hr⟩
  let e := RingEquiv.ofBijective φ'.rangeRestrictField ⟨hinj, hsur⟩
  have he : ∀ r, ((e r : φ'.fieldRange) : Ω) = φ' r := fun r => rfl
  have hpb : ThickLocalUniformization.IsPBasis p (fun j => e (t j)) := isPBasis_map_ringEquiv p e ht
  refine ⟨φ'.fieldRange, ?_, ?_, ?_, ⟨fun j => e (t j), fun j => ?_, hpb⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨r, rfl⟩ := RingHom.mem_fieldRange.1 ha
    exact (φ r).2
  · intro a ha0
    obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.1 a.2
    obtain ⟨y, rfl⟩ := hsurj r
    have hy : y ∉ nn := by
      intro hy
      apply ha0
      rw [← hr, (Ideal.Quotient.eq_zero_iff_mem).2 hy, map_zero]
    have hy1 : w (y : Ω) = 1 := le_antisymm (hA1 _ y.2) (not_lt.1 ((hmem y).not.1 hy))
    rw [← hr, hφ']
    rw [← hy1]
    refine Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt (hclose y) (by rw [hy1]; exact hπ1))
  · exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p φ'.fieldRange N ⟨_, hpb⟩
  · rw [he, hφ', hφ2]; rfl
  · intro y hy
    exact ⟨φ' (Ideal.Quotient.mk nn ⟨y, hy⟩), RingHom.mem_fieldRange.2 ⟨_, rfl⟩, hclose ⟨y, hy⟩⟩
  · refine ⟨φ'.comp κR, fun a => ⟨RingHom.mem_fieldRange.2 ⟨_, rfl⟩, hclose (κA a)⟩⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_le_one_of_mem_adjoin (κ : Subfield Ω) (hk : ∀ a : κ, (a : Ω) ≠ 0 → w a = 1) {m : ℕ} (g : Fin m → Ω)
    (hg : ∀ i, w (g i) ≤ 1) : ∀ y ∈ Algebra.adjoin κ (Set.range g), w y ≤ 1 := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
  | algebraMap a =>
    show w (a : Ω) ≤ 1
    by_cases h0 : (a : Ω) = 0
    · rw [h0, map_zero]; exact zero_le
    · exact le_of_eq (hk a h0)
  | add x y _ _ hx hy => exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

theorem exists_bound_lt_one_of_valuation_lt_one (κ : Subfield Ω) (hk : ∀ a : κ, (a : Ω) ≠ 0 → w a = 1) {m : ℕ} (g : Fin m → Ω)
    (hg : ∀ i, w (g i) ≤ 1) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ (ρ = 0 ∨ ∃ y ∈ Algebra.adjoin κ (Set.range g), w y = ρ) ∧
      ∀ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w (Algebra.adjoin κ (Set.range g)), w y < 1 → w y ≤ ρ := by
  classical
  have hle := valuation_le_one_of_mem_adjoin κ hk g hg
  have hmemD : ∀ P : MvPolynomial (Fin m) κ, MvPolynomial.aeval g P ∈ Algebra.adjoin κ (Set.range g) :=
    fun P => aeval_mem_adjoin_range g P
  let J : Ideal (MvPolynomial (Fin m) κ) :=
    { carrier := {P | w (MvPolynomial.aeval g P) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle _ (hmemD c))) hx }
  have hJ : ∀ P, P ∈ J ↔ w (MvPolynomial.aeval g P) < 1 := fun P => Iff.rfl
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  let ρ := s.sup fun P => w (MvPolynomial.aeval g P)
  have hsJ : ∀ P ∈ s, w (MvPolynomial.aeval g P) < 1 := fun P hP => by
    have : P ∈ J := hs ▸ Submodule.subset_span hP
    exact (hJ P).1 this
  have hρ : ρ < 1 := (Finset.sup_lt_iff (by simp)).2 hsJ
  have hbound : ∀ P ∈ J, w (MvPolynomial.aeval g P) ≤ ρ := by
    intro P hP
    rw [← hs] at hP
    induction hP using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup (f := fun P => w (MvPolynomial.aeval g P)) hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact le_trans (mul_le_of_le_one_left zero_le (hle _ (hmemD c))) hx
  refine ⟨ρ, hρ, ?_, ?_⟩
  · rcases s.eq_empty_or_nonempty with h | h
    · left; simp [ρ, h]
    · right
      obtain ⟨P, hP, hPe⟩ := Finset.exists_mem_eq_sup s h (fun P => w (MvPolynomial.aeval g P))
      exact ⟨_, hmemD P, hPe.symm⟩
  · rintro _ ⟨a, ha, b, hb, hb1, rfl⟩ hy
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    rw [map_div₀, hb1, div_one] at hy ⊢
    exact hbound P ((hJ P).2 hy)

def closureUnitBall (w : Valuation Ω ℝ≥0) (S : Subring Ω) : Subring Ω where
  carrier := {c | w c ≤ 1 ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ S, w (c - b) < ε}
  one_mem' := ⟨by simp, fun ε hε => ⟨1, S.one_mem, by simpa using hε⟩⟩
  zero_mem' := ⟨by simp, fun ε hε => ⟨0, S.zero_mem, by simpa using hε⟩⟩
  add_mem' := by
    rintro a c ⟨ha1, ha⟩ ⟨hc1, hc⟩
    refine ⟨le_trans (Valuation.map_add _ _ _) (max_le ha1 hc1), fun ε hε => ?_⟩
    obtain ⟨b1, hb1, h1⟩ := ha ε hε
    obtain ⟨b2, hb2, h2⟩ := hc ε hε
    refine ⟨b1 + b2, S.add_mem hb1 hb2, ?_⟩
    have e : a + c - (b1 + b2) = (a - b1) + (c - b2) := by ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)
  mul_mem' := by
    rintro a c ⟨ha1, ha⟩ ⟨hc1, hc⟩
    refine ⟨by rw [map_mul]; exact mul_le_one' ha1 hc1, fun ε hε => ?_⟩
    have hε' : 0 < min ε 1 := lt_min hε one_pos
    obtain ⟨b1, hb1, h1⟩ := ha _ hε'
    obtain ⟨b2, hb2, h2⟩ := hc _ hε'
    refine ⟨b1 * b2, S.mul_mem hb1 hb2, ?_⟩
    have hb2' : w b2 ≤ 1 := by
      have e : b2 = c - (c - b2) := by ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le hc1 (le_trans h2.le (min_le_right _ _)))
    have e : a * c - b1 * b2 = a * (c - b2) + b2 * (a - b1) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha1) (lt_of_lt_of_le h2 (min_le_left _ _))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hb2') (lt_of_lt_of_le h1 (min_le_left _ _))
  neg_mem' := by
    rintro a ⟨ha1, ha⟩
    refine ⟨by rwa [Valuation.map_neg], fun ε hε => ?_⟩
    obtain ⟨b, hb, h⟩ := ha ε hε
    refine ⟨-b, S.neg_mem hb, ?_⟩
    have e : -a - -b = -(a - b) := by ring
    rw [e, Valuation.map_neg]; exact h

theorem mem_closureUnitBall_of_forall_exists_lt {S : Subring Ω} (c : Ω) (hc1 : w c ≤ 1)
    (hc : ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ closureUnitBall w S, w (c - b) < ε) : c ∈ closureUnitBall w S := by
  refine ⟨hc1, fun ε hε => ?_⟩
  obtain ⟨b, hb, h1⟩ := hc ε hε
  obtain ⟨b', hb', h2⟩ := hb.2 ε hε
  refine ⟨b', hb', ?_⟩
  have e : c - b' = (c - b) + (b - b') := by ring
  rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem mem_closureUnitBall_of_mem {S : Subring Ω} {c : Ω} (hc : c ∈ S) (hc1 : w c ≤ 1) : c ∈ closureUnitBall w S :=
  ⟨hc1, fun ε hε => ⟨c, hc, by simpa using hε⟩⟩

theorem div_mem_closureUnitBall {S : Subfield Ω} {π c : Ω} (hπ : π ∈ S) (hπ0 : 0 < w π) (hc : c ∈ closureUnitBall w S.toSubring)
    (hcπ : w c ≤ w π) : c / π ∈ closureUnitBall w S.toSubring := by
  have hπ0' : π ≠ 0 := by intro h; rw [h, map_zero] at hπ0; exact lt_irrefl _ hπ0
  refine ⟨by rw [map_div₀]; exact div_le_one_of_le₀ hcπ zero_le, fun ε hε => ?_⟩
  obtain ⟨b, hb, h⟩ := hc.2 (ε * w π) (mul_pos hε hπ0)
  refine ⟨b / π, S.div_mem hb hπ, ?_⟩
  have e : c / π - b / π = (c - b) / π := by ring
  rw [e, map_div₀, div_lt_iff₀ hπ0]; exact h

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsLiftedResiduePBasis : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L → ∀ e : ℕ, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p κ e →
      ∃ u : Fin (e + Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → L, (∀ j, Desingularization.restrict w L (u j) = 1) ∧
        (∀ b : (Fin (e + Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → Fin p) → L, (∀ J, Desingularization.restrict w L (b J) ≤ 1) →
          Desingularization.restrict w L (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, Desingularization.restrict w L (b J) < 1) ∧
        ∀ b : L, Desingularization.restrict w L b ≤ 1 → ∃ c : (Fin (e + Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → Fin p) → L,
          (∀ J, Desingularization.restrict w L (c J) ≤ 1) ∧ Desingularization.restrict w L (b - ∑ J, (∏ j, u j ^ (J j : ℕ)) * c J ^ p) < 1

def IsAdicCompleteClosedBallSubring : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w → ∀ (C : Subring Ω),
    (∀ c ∈ C, w c ≤ 1) → (∀ c : Ω, w c ≤ 1 → (∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ C, w (c - b) < ε) → c ∈ C) →
    ∀ π : C, 0 < w (π : Ω) → w (π : Ω) < 1 → (∀ c : C, w (c : Ω) ≤ w (π : Ω) → ∃ d : C, c = π * d) →
    IsAdicComplete (Ideal.span {π}) C

def PBasisRationalFunctionField : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ' : Subfield Ω), IsTriviallyValued w κ' →
    ∀ (N r : ℕ) (u : Fin N → κ') (x' : Fin r → Ω), ThickLocalUniformization.IsPBasis p u → Desingularization.MultiplicativelyIndependentValues w x' →
      ∃ τ : Fin (N + r) → IntermediateField.adjoin κ' (Set.range x'),
        (∀ j, (τ (Fin.castAdd r j) : Ω) = u j) ∧ (∀ i, (τ (Fin.natAdd N i) : Ω) = x' i) ∧ ThickLocalUniformization.IsPBasis p τ

theorem pos_and_lt_one_of_multiplicativelyIndependentValues {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {r : ℕ} {x' : Fin r → Ω} (hr : 0 < r)
    (hxi : Desingularization.MultiplicativelyIndependentValues w x') (hx : ∀ i, w (x' i) ≤ 1) : 0 < w (x' ⟨0, hr⟩) ∧ w (x' ⟨0, hr⟩) < 1 := by
  classical
  set i0 : Fin r := ⟨0, hr⟩
  refine ⟨pos_iff_ne_zero.2 (by simpa using hxi.1 i0), lt_of_le_of_ne (hx i0) fun h1 => ?_⟩
  have h := hxi.2 (Pi.single i0 1) (by
    rw [Finset.prod_eq_single i0 (fun j _ hj => by simp [hj]) (by simp)]
    simp [h1])
  have := congrFun h i0
  simp at this

theorem existsResidueFieldLiftWithPBasis_of_existsLiftedResiduePBasis (hR : ExistsLiftedResiduePBasis.{u} p) (hB : IsAdicCompleteClosedBallSubring.{u}) (hQ : PBasisRationalFunctionField.{u} p) :
    ExistsResidueFieldLiftWithPBasis.{u} p := by
  intro Ω _ _ _ w hw κ L hF hV hC _hT r x' hr hxi hrk hx hval
  classical
  have hV0 := hV
  obtain ⟨hEF, hk, -⟩ := hV0
  have hkΩ : ∀ a : κ, (a : Ω) ≠ 0 → w a = 1 := fun a ha =>
    hk a (fun h => ha (by rw [h]; rfl))
  obtain ⟨e, he⟩ := ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p) κ hF).1
  obtain ⟨u, hu1, hind, hspan⟩ := hR Ω w hw κ L hF hV hC e he
  generalize hN : e + Desingularization.residueTrdeg κ (Desingularization.restrict w L) = N at u hu1 hind hspan
  let x'' : Fin r → L := fun i => ⟨x' i, (hx i).1⟩
  have hxi'' : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) x'' := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff x'').2 hxi
  have hgen'' : ∀ b : L, b ≠ 0 → ∃ f : Fin r → ℤ, Desingularization.restrict w L b = ∏ i, Desingularization.restrict w L (x'' i) ^ f i :=
    fun b hb => hval b b.2 (fun h => hb (Subtype.ext h))
  have hdeg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p L (N + r) := by
    have hTriv : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => hk c hc
    obtain ⟨x, hx0⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_restrict hTriv L
    obtain ⟨W, hW⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hTriv L
    have htr : Algebra.trdeg κ L ≤
        ((Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) : Cardinal.{u}) := by
      unfold Desingularization.LogResolution.LocalMonomialization.HasPosCorank at hC; exact not_lt.1 hC
    obtain ⟨n, hn⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat L
    have hle := Desingularization.LogResolution.Henselization.AbhyankarIndependence.add_le_trdeg hn hx0 hW
    have htr' : Algebra.trdeg κ L = ((Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) : Cardinal.{u}) :=
      le_antisymm htr (by rw [hn]; exact_mod_cast hle)
    have hL := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p κ L e _ he htr'
    rw [show N + r = e + (Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L)) by omega]
    exact hL
  have hpb1 : ThickLocalUniformization.IsPBasis p (Fin.append u x'') :=
    MonomialValues.isPBasis_of_isPIndependent_of_hasPDegree hdeg (MonomialValues.isPIndependent_append hu1 hind hxi'' hgen'')
  obtain ⟨m0, g0, hg0L, hgen0⟩ := residueFieldFG p Ω w hw κ L hF hV hC
  let g : Fin (m0 + N) → Ω := Fin.append g0 (fun j => (u j : Ω))
  have hgL : ∀ i, g i ∈ L ∧ w (g i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [g, Fin.append_left]; exact hg0L i
    · simp only [g, Fin.append_right]; exact ⟨(u j).2, le_of_eq (hu1 j)⟩
  set D := Algebra.adjoin κ (Set.range g) with hDdef
  have hD0 : Algebra.adjoin κ (Set.range g0) ≤ D :=
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd N i, Fin.append_left _ _ _⟩)
  have huD : ∀ j, (u j : Ω) ∈ D := fun j =>
    Algebra.subset_adjoin ⟨Fin.natAdd m0 j, Fin.append_right _ _ _⟩
  have hDL : D ≤ L.toSubalgebra := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (hgL i).1)
  have hDle := ResidualIndependence.valuation_le_one_of_mem_adjoin κ hkΩ g (fun i => (hgL i).2)
  let A : Subring Ω := TriviallyValuedLift.centerSubring (w := w) κ D
  have hAm : ∀ y, y ∈ A ↔ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w D := fun y => Iff.rfl
  have hgen : ∀ b ∈ L, w b ≤ 1 → ∃ y ∈ A, w (b - y) < 1 := fun b hb hb1 => by
    obtain ⟨y, hy, h⟩ := hgen0 b hb hb1
    exact ⟨y, ResidualIndependence.mem_centerLocalization_of_le hD0 hy, h⟩
  have hA1 : ∀ y ∈ A, w y ≤ 1 := by
    rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
    rw [map_div₀, hb1, div_one]; exact hDle a ha
  have hAL : ∀ y ∈ A, y ∈ L := by
    rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
    exact div_mem (hDL ha) (hDL hb)
  have huA : ∀ j, (u j : Ω) ∈ A := fun j => ResidualIndependence.mem_centerLocalization_of_mem (huD j)
  have hκA : ∀ a : κ, (a : Ω) ∈ A := fun a => ResidualIndependence.mem_centerLocalization_of_mem (Subalgebra.algebraMap_mem D a)
  have hinv : ∀ y ∈ A, w y = 1 → y⁻¹ ∈ A := by
    rintro _ ⟨a, ha, b, hb, hb1, rfl⟩ hy
    have ha1 : w a = 1 := by rw [map_div₀, hb1, div_one] at hy; exact hy
    exact ⟨b, hb, a, ha, ha1, by rw [inv_div]⟩
  obtain ⟨ρ, hρ1, hρ0, hρb⟩ := ResidualIndependence.exists_bound_lt_one_of_valuation_lt_one κ hkΩ g (fun i => (hgL i).2)
  obtain ⟨π₀, hπL, hπ0, hπ1, hρπ⟩ : ∃ π₀ ∈ L, 0 < w π₀ ∧ w π₀ < 1 ∧ ρ ≤ w π₀ := by
    by_cases hz : ρ = 0
    · obtain ⟨h0, h1⟩ := pos_and_lt_one_of_multiplicativelyIndependentValues hr hxi (fun i => (hx i).2)
      exact ⟨_, (hx _).1, h0, h1, by rw [hz]; exact zero_le⟩
    · obtain ⟨y, hyD, hy⟩ := hρ0.resolve_left hz
      exact ⟨y, hDL hyD, by rw [hy]; exact pos_iff_ne_zero.2 hz, by rw [hy]; exact hρ1, le_of_eq hy.symm⟩
  let C : Subring Ω := ResidualIndependence.closureUnitBall w L.toSubfield.toSubring
  have hC1 : ∀ c ∈ C, w c ≤ 1 := fun c hc => hc.1
  have hLC : ∀ y ∈ L, w y ≤ 1 → y ∈ C := fun y hy hy1 => ResidualIndependence.mem_closureUnitBall_of_mem hy hy1
  have hAC : A ≤ C := fun y hy => hLC y (hAL y hy) (hA1 y hy)
  let π : C := ⟨π₀, hLC _ hπL hπ1.le⟩
  have hdiv : ∀ c : C, w (c : Ω) ≤ w (π : Ω) → ∃ d : C, c = π * d := by
    intro c hc
    have hπ0' : π₀ ≠ 0 := by intro h; rw [h, map_zero] at hπ0; exact lt_irrefl _ hπ0
    refine ⟨⟨(c : Ω) / π₀, ResidualIndependence.div_mem_closureUnitBall (S := L.toSubfield) hπL hπ0 c.2 hc⟩, Subtype.ext ?_⟩
    show (c : Ω) = π₀ * ((c : Ω) / π₀)
    field_simp
  have hadic := hB Ω w hw C hC1 (fun c hc1 hc => ResidualIndependence.mem_closureUnitBall_of_forall_exists_lt c hc1 hc) π hπ0 hπ1 hdiv
  have hsmall : ∀ y ∈ A, w y < 1 → w y ≤ w (π : Ω) := fun y hy h => le_trans (hρb y hy h) hρπ
  have hind' : ∀ b : (Fin N → Fin p) → Ω, (∀ J, b J ∈ A) →
      w (∑ J, (∏ j, (u j : Ω) ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, w (b J) < 1 := by
    intro b hb hsum J
    have := hind (fun J => ⟨b J, hAL _ (hb J)⟩) (fun J => hA1 _ (hb J)) (by
      show w ((∑ J, (∏ j, u j ^ (J j : ℕ)) * (⟨b J, hAL _ (hb J)⟩ : L) ^ p : L) : Ω) < 1
      push_cast; exact hsum) J
    exact this
  have hspan' : ∀ y ∈ A, ∃ c : (Fin N → Fin p) → Ω, (∀ J, c J ∈ A) ∧
      w (y - ∑ J, (∏ j, (u j : Ω) ^ (J j : ℕ)) * c J ^ p) < 1 := by
    intro y hy
    obtain ⟨c, hc1, hc⟩ := hspan ⟨y, hAL y hy⟩ (hA1 y hy)
    choose z hzA hz using fun J => hgen (c J : Ω) (c J).2 (hc1 J)
    refine ⟨z, hzA, ?_⟩
    have hc' : w (y - ∑ J, (∏ j, (u j : Ω) ^ (J j : ℕ)) * (c J : Ω) ^ p) < 1 := by
      have := hc
      rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.restrict_apply] at this
      push_cast at this; exact this
    have e : y - ∑ J, (∏ j, (u j : Ω) ^ (J j : ℕ)) * z J ^ p =
        (y - ∑ J, (∏ j, (u j : Ω) ^ (J j : ℕ)) * (c J : Ω) ^ p) +
          ∑ J, (∏ j, (u j : Ω) ^ (J j : ℕ)) * ((c J : Ω) - z J) ^ p := by
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hc' ?_)
    refine Valuation.map_sum_lt w one_ne_zero fun J _ => ?_
    rw [map_mul, map_pow]
    have hu' : w (∏ j, (u j : Ω) ^ (J j : ℕ)) = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one fun j _ => by rw [map_pow]; simp [show w (u j : Ω) = 1 from hu1 j]
    rw [hu', one_mul]
    exact pow_lt_one₀ zero_le (hz J) (Fact.out : p.Prime).ne_zero
  obtain ⟨κ', hκ'C, htriv, hFF, ⟨uκ, huκ, hpbκ⟩, hres', ι, hι⟩ :=
    ResidualIndependence.exists_triviallyValued_subfield_lift_of_isAdicComplete p κ A C hAC hC1 hκA hinv π hπ1 hsmall hdiv hadic (fun j => (u j : Ω)) huA hind' hspan'
  obtain ⟨τ₂, hτa, hτb, hpb2⟩ := hQ Ω w κ' htriv N r uκ x' hpbκ hxi
  refine ⟨κ', htriv, hFF, fun a ha => hC1 _ (hκ'C a ha), fun a ha ε hε => (hκ'C a ha).2 ε hε,
    fun b hb hb1 => ?_, ⟨ι, w (π : Ω), hπ1, hι⟩, ⟨N + r, Fin.append u x'', τ₂, fun i => ?_, hpb1, hpb2⟩⟩
  · obtain ⟨y, hyA, hy⟩ := hgen b hb hb1.le
    obtain ⟨c, hcκ, hc⟩ := hres' y hyA
    refine ⟨c, hcκ, ?_⟩
    have e : b - c = (b - y) - (c - y) := by ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hy (lt_of_le_of_lt hc hπ1))
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) i
    · rw [Fin.append_left, hτa, huκ]; exact ⟨rfl, le_of_eq (hu1 j)⟩
    · rw [Fin.append_right, hτb]; exact ⟨rfl, (hx i).2⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem mem_span_pow_smul_top_iff_valuation_le {C : Subring Ω} (hC1 : ∀ c ∈ C, w c ≤ 1) (π : C) (hπ0 : 0 < w (π : Ω))
    (hdiv : ∀ c : C, w (c : Ω) ≤ w (π : Ω) → ∃ d : C, c = π * d) (n : ℕ) (c : C) :
    c ∈ ((Ideal.span {π}) ^ n • ⊤ : Submodule C C) ↔ w (c : Ω) ≤ w (π : Ω) ^ n := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [MulMemClass.coe_mul, map_mul, SubmonoidClass.coe_pow, map_pow]
    exact mul_le_of_le_one_left zero_le (hC1 _ a.2)
  · induction n generalizing c with
    | zero => intro _; exact ⟨c, by simp⟩
    | succ n ih =>
      intro hc
      have hπ1 : w (π : Ω) ^ (n + 1) ≤ w (π : Ω) := by
        rw [pow_succ]; exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (hC1 _ π.2))
      obtain ⟨d, rfl⟩ := hdiv c (le_trans hc hπ1)
      have hd : w (d : Ω) ≤ w (π : Ω) ^ n := by
        rw [MulMemClass.coe_mul, map_mul, pow_succ, mul_comm (w (π : Ω) ^ n)] at hc
        exact le_of_mul_le_mul_left hc hπ0
      obtain ⟨a, rfl⟩ := ih d hd
      exact ⟨a, by ring⟩

theorem isAdicCompleteClosedBallSubring : IsAdicCompleteClosedBallSubring.{u} := by
  intro Ω _ w hw C hC1 hclosed π hπ0 hπ1 hdiv
  have hmem := fun n c => mem_span_pow_smul_top_iff_valuation_le (w := w) hC1 π hπ0 hdiv n c
  have hsm : ∀ n (x y : C), x ≡ y [SMOD ((Ideal.span {π}) ^ n • ⊤ : Submodule C C)] ↔
      w ((x : Ω) - y) ≤ w (π : Ω) ^ n := by
    intro n x y
    rw [SModEq.sub_mem, hmem]
    simp
  have hmono : ∀ {a b : ℕ}, a ≤ b → w (π : Ω) ^ b ≤ w (π : Ω) ^ a := fun h =>
    pow_le_pow_of_le_one zero_le hπ1.le h
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have hx' : ∀ n, w (x : Ω) ≤ w (π : Ω) ^ n := fun n => by simpa using (hsm n x 0).1 (hx n)
    by_contra h0
    have hpos : 0 < w (x : Ω) := by
      refine pos_iff_ne_zero.2 fun h => h0 (Subtype.ext ?_)
      simpa using h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hπ1
    exact absurd (hx' n) (not_le.2 hn)
  · have hf' : ∀ m n, m ≤ n → w ((f m : Ω) - f n) ≤ w (π : Ω) ^ m := fun m n h => (hsm m _ _).1 (hf h)
    obtain ⟨y, hy⟩ := hw (fun n => (f n : Ω)) (by
      intro ε hε
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hπ1
      refine ⟨M, fun m hm n hn => ?_⟩
      rcases le_total m n with h | h
      · exact lt_of_le_of_lt ((hf' m n h).trans (hmono hm)) hM
      · rw [Valuation.map_sub_swap]; exact lt_of_le_of_lt ((hf' n m h).trans (hmono hn)) hM)
    have hyC : y ∈ C := by
      refine hclosed y ?_ fun ε hε => ?_
      · obtain ⟨N, hN⟩ := hy 1 one_pos
        have e : y = f N - ((f N : Ω) - y) := by ring
        rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hC1 _ (f N).2) (hN N le_rfl).le)
      · obtain ⟨N, hN⟩ := hy ε hε
        refine ⟨f N, (f N).2, ?_⟩
        rw [Valuation.map_sub_swap]; exact hN N le_rfl
    refine ⟨⟨y, hyC⟩, fun n => (hsm n _ _).2 ?_⟩
    show w ((f n : Ω) - y) ≤ w (π : Ω) ^ n
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := hy _ (lt_of_le_of_lt zero_le hlt)
    have e : (f n : Ω) - y = ((f n : Ω) - f (max n N)) + ((f (max n N) : Ω) - y) := by ring
    have := lt_of_le_of_lt (e ▸ Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (hf' n _ (le_max_left _ _)) hlt) (hN _ (le_max_right _ _)))
    exact lt_irrefl _ this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

variable (p : ℕ) [Fact p.Prime]

theorem ne_zero_of_isPBasis {R : Type u} [CommRing R] [Nontrivial R] {N : ℕ} {u : Fin N → R} (hpb : ThickLocalUniformization.IsPBasis p u)
    (j : Fin N) : u j ≠ 0 := by
  classical
  intro hj
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let I0 : Fin N → Fin p := fun i => if i = j then ⟨1, hp1⟩ else 0
  let a' : (Fin N → Fin p) → R := fun I => if I = I0 then 1 else 0
  obtain ⟨a0, -, huniq⟩ := hpb 0
  have h1 : (0 : R) = ∑ I, (∏ i, u i ^ (I i : ℕ)) * a' I ^ p := by
    rw [Finset.sum_eq_single I0 (fun I _ hI => by simp [a', hI, zero_pow (Fact.out : p.Prime).ne_zero])
      (by simp)]
    simp only [a', if_pos rfl, one_pow, mul_one]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [I0, hj])]
  have h2 : (0 : R) = ∑ I, (∏ i, u i ^ (I i : ℕ)) * (0 : (Fin N → Fin p) → R) I ^ p := by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  have e := (huniq _ h1).trans (huniq _ h2).symm
  have := congrFun e I0
  simp [a'] at this

theorem eq_zero_of_isPBasis_sum_eq_zero {R : Type u} [CommRing R] {N : ℕ} {u : Fin N → R} (hpb : ThickLocalUniformization.IsPBasis p u)
    (a : (Fin N → Fin p) → R) (ha : ∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p = 0) : a = 0 := by
  obtain ⟨a0, -, huniq⟩ := hpb 0
  have h2 : (0 : R) = ∑ I, (∏ i, u i ^ (I i : ℕ)) * (0 : (Fin N → Fin p) → R) I ^ p := by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  exact (huniq _ ha.symm).trans (huniq _ h2).symm

theorem pBasisRationalFunctionField : PBasisRationalFunctionField.{u} p := by
  intro Ω _ _ w κ' htriv N r u x' hpb hxi
  classical
  set K := IntermediateField.adjoin κ' (Set.range x') with hKdef
  let x'' : Fin r → K := fun i => ⟨x' i, IntermediateField.subset_adjoin κ' _ ⟨i, rfl⟩⟩
  let u'' : Fin N → K := fun j => algebraMap κ' K (u j)
  have hk : ∀ c : κ', c ≠ 0 → Desingularization.restrict w K (algebraMap κ' K c) = 1 := fun c hc =>
    htriv c (fun h => hc (Subtype.ext h))
  have hkΩ : ∀ c : κ', c ≠ 0 → w (algebraMap κ' Ω c) = 1 := fun c hc =>
    htriv c (fun h => hc (Subtype.ext h))
  have hxi'' : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x'' := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff x'').2 hxi
  let W0 : Fin 0 → K := Fin.elim0
  have hW : Desingularization.AlgebraicIndependentResidues κ' (Desingularization.restrict w K) W0 := Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_of_fin_zero hk W0
  have htop0 : IntermediateField.adjoin κ' (Set.range x'') = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl
  have hrange : Set.range (Sum.elim x'' W0) = Set.range x'' := by
    rw [Set.Sum.elim_range]; simp [W0]
  have hmemtop : ∀ a : K, a ∈ IntermediateField.adjoin κ' (Set.range (Sum.elim x'' W0)) := by
    intro a; rw [hrange, htop0]; trivial
  have hgen : ∀ b : K, b ≠ 0 → ∃ e : Fin r → ℤ, Desingularization.restrict w K b = ∏ i, Desingularization.restrict w K (x'' i) ^ e i :=
    fun b hb => MonomialValues.isMonomialValue_of_mem_adjoin hk hxi'' hW (hmemtop b) hb
  have hu0 : ∀ j, (u j : Ω) ≠ 0 := fun j h => ne_zero_of_isPBasis p hpb j (Subtype.ext h)
  have hu1 : ∀ j, Desingularization.restrict w K (u'' j) = 1 := fun j => htriv (u j) (hu0 j)
  have hres : ∀ b : (Fin N → Fin p) → K, (∀ J, Desingularization.restrict w K (b J) ≤ 1) →
      Desingularization.restrict w K (∑ J, (∏ j, u'' j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, Desingularization.restrict w K (b J) < 1 := by
    intro b hb hsum
    have hz : ∀ J, ∃ z : κ', Desingularization.restrict w K (b J - algebraMap κ' K z) < 1 := by
      intro J
      obtain ⟨y, hy, hby⟩ := exists_close_mem_centerLocalization_of_mem_adjoin hxi'' hW (hmemtop (b J)) (hb J)
      obtain ⟨a, ha, c, hc, -, rfl⟩ := hy
      have hbot : Algebra.adjoin κ' (Set.range W0) = ⊥ := by
        rw [show Set.range W0 = ∅ from Set.range_eq_empty _, Algebra.adjoin_empty]
      rw [hbot, Algebra.mem_bot] at ha hc
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨c', rfl⟩ := hc
      exact ⟨a' / c', by rw [map_div₀]; exact hby⟩
    choose z hz using hz
    let S : κ' := ∑ J, (∏ j, u j ^ (J j : ℕ)) * z J ^ p
    have hS : Desingularization.restrict w K (algebraMap κ' K S) < 1 := by
      have e : algebraMap κ' K S = (∑ J, (∏ j, u'' j ^ (J j : ℕ)) * b J ^ p) -
          ∑ J, (∏ j, u'' j ^ (J j : ℕ)) * (b J - algebraMap κ' K (z J)) ^ p := by
        simp only [S, map_sum, map_mul, map_prod, map_pow, u'', sub_pow_char, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hsum ?_)
      refine Valuation.map_sum_lt _ one_ne_zero fun J _ => ?_
      rw [map_mul, map_pow]
      have : Desingularization.restrict w K (∏ j, u'' j ^ (J j : ℕ)) = 1 := by
        rw [map_prod]; exact Finset.prod_eq_one fun j _ => by rw [map_pow, hu1, one_pow]
      rw [this, one_mul]
      exact pow_lt_one₀ zero_le (hz J) (Fact.out : p.Prime).ne_zero
    have hS0 : S = 0 := by
      by_contra h
      have := hk S h
      rw [this] at hS; exact lt_irrefl _ hS
    have hz0 := eq_zero_of_isPBasis_sum_eq_zero p hpb z hS0
    intro J
    have := hz J
    rwa [show z J = 0 from congrFun hz0 J, map_zero, sub_zero] at this
  have halg : AlgebraicIndependent κ' x' := by
    have h := Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependent_sum_elim (k := κ') (v := w) hxi (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_of_fin_zero hkΩ (Fin.elim0 : Fin 0 → Ω))
    exact h.comp Sum.inl Sum.inl_injective
  have htr : Algebra.trdeg κ' K = r := Desingularization.LogResolution.Henselization.FrobeniusPowerComap.trdeg_adjoin_range_of_algebraicIndependent x' halg
  have : Algebra.EssFiniteType κ' K :=
    IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image x', by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have hdeg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (N + r) :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p κ' K N r ⟨u, hpb⟩ htr
  have hpbK := MonomialValues.isPBasis_of_isPIndependent_of_hasPDegree hdeg (MonomialValues.isPIndependent_append hu1 hres hxi'' hgen)
  refine ⟨Fin.append u'' x'', fun j => ?_, fun i => ?_, hpbK⟩
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidualIndependence

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem existsResidueFieldLiftWithPBasis_corank_zero (hR : ExistsLiftedResiduePBasis.{u} p) : ExistsResidueFieldLiftWithPBasis.{u} p :=
  existsResidueFieldLiftWithPBasis_of_existsLiftedResiduePBasis p hR ResidualIndependence.isAdicCompleteClosedBallSubring (ResidualIndependence.pBasisRationalFunctionField p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem existsLiftedResiduePBasis : ExistsLiftedResiduePBasis.{u} p := by
  intro Ω _ _ _ w hw κ L hF hV hC e he
  classical
  have hV0 := hV
  obtain ⟨hEF, hk, -⟩ := hV0
  have hkΩ : ∀ a : κ, (a : Ω) ≠ 0 → w a = 1 := fun a ha => hk a (fun h => ha (by rw [h]; rfl))
  have hTriv : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => hk c hc
  set d := Desingularization.residueTrdeg κ (Desingularization.restrict w L) with hd
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hTriv L
  have hW' : Desingularization.AlgebraicIndependentResidues κ w (fun i => (W i : Ω)) := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff W).1 hW
  have hbdd := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hTriv L).2
  obtain ⟨m0, g0, hg0L, hgen0⟩ := residueFieldFG p Ω w hw κ L hF hV hC
  let g : Fin (m0 + d) → Ω := Fin.append g0 (fun i => (W i : Ω))
  have hW1 : ∀ i, w (W i : Ω) = 1 := fun i => by simpa using hW' (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  have hgL : ∀ i, g i ∈ L ∧ w (g i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [g, Fin.append_left]; exact hg0L i
    · simp only [g, Fin.append_right]; exact ⟨(W j).2, le_of_eq (hW1 j)⟩
  set D := Algebra.adjoin κ (Set.range g) with hDdef
  have hD0 : Algebra.adjoin κ (Set.range g0) ≤ D :=
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd d i, Fin.append_left _ _ _⟩)
  have hDL : D ≤ L.toSubalgebra := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (hgL i).1)
  have hDle := ResidualIndependence.valuation_le_one_of_mem_adjoin κ hkΩ g (fun i => (hgL i).2)
  let A : Subring Ω := TriviallyValuedLift.centerSubring (w := w) κ D
  have hgen : ∀ b ∈ L, w b ≤ 1 → ∃ y ∈ A, w (b - y) < 1 := fun b hb hb1 => by
    obtain ⟨y, hy, h⟩ := hgen0 b hb hb1
    exact ⟨y, ResidualIndependence.mem_centerLocalization_of_le hD0 hy, h⟩
  have hA1 : ∀ y ∈ A, w y ≤ 1 := by
    rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
    rw [map_div₀, hb1, div_one]; exact hDle a ha
  have hAL : ∀ y ∈ A, y ∈ L := by
    rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
    exact div_mem (hDL ha) (hDL hb)
  have hDA : ∀ y ∈ D, y ∈ A := fun y hy => ResidualIndependence.mem_centerLocalization_of_mem hy
  have hκA : ∀ a : κ, (a : Ω) ∈ A := fun a => hDA _ (Subalgebra.algebraMap_mem D a)
  have hgA : ∀ i, g i ∈ A := fun i => hDA _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  let nn : Ideal A := TriviallyValuedLift.ltOneIdeal A hA1
  have hmem : ∀ y : A, y ∈ nn ↔ w (y : Ω) < 1 := fun y => Iff.rfl
  have hmax : nn.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
    · have := (hmem 1).1 h; simp at this
    · have hx1 : w (x : Ω) = 1 := le_antisymm (hA1 _ x.2) (not_lt.1 ((hmem x).not.1 hx))
      obtain ⟨a, ha, b, hb, hb1, hab⟩ := x.2
      have ha1 : w a = 1 := by rw [hab, map_div₀, hb1, div_one] at hx1; exact hx1
      have hxi : (x : Ω)⁻¹ ∈ A := ⟨b, hb, a, ha, ha1, by rw [hab, inv_div]⟩
      have hx0 : (x : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hx1; exact zero_ne_one hx1
      have e : (⟨(x : Ω)⁻¹, hxi⟩ : A) * x = 1 := Subtype.ext (by simp [hx0])
      rw [← e]; exact J.mul_mem_left _ hxJ
  let _ : Field (A ⧸ nn) := Ideal.Quotient.field nn
  let κA : κ →+* A := κ.subtype.codRestrict A hκA
  let κR : κ →+* A ⧸ nn := (Ideal.Quotient.mk nn).comp κA
  let _ : Algebra κ (A ⧸ nn) := κR.toAlgebra
  have : CharP (A ⧸ nn) p := charP_of_injective_ringHom κR.injective p
  have hsurj := Ideal.Quotient.mk_surjective (I := nn)
  have hev : ∀ {n : ℕ} (z : Fin n → A) (P : MvPolynomial (Fin n) κ),
      Ideal.Quotient.mk nn (MvPolynomial.eval₂Hom κA z P) =
        MvPolynomial.aeval (fun i => Ideal.Quotient.mk nn (z i)) P := by
    intro n z P
    rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]; rfl
  have hevΩ : ∀ {n : ℕ} (z : Fin n → A) (P : MvPolynomial (Fin n) κ),
      ((MvPolynomial.eval₂Hom κA z P : A) : Ω) = MvPolynomial.aeval (fun i => (z i : Ω)) P := by
    intro n z P
    rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    exact MvPolynomial.eval₂_comp_left A.subtype κA z P
  let g' : Fin (m0 + d) → A := fun i => ⟨g i, hgA i⟩
  have hEssFiniteType : Algebra.EssFiniteType κ (A ⧸ nn) := by
    refine IntermediateField.fg_top_iff.1 ⟨Finset.univ.image (fun i => Ideal.Quotient.mk nn (g' i)), ?_⟩
    rw [eq_top_iff]
    intro r _
    obtain ⟨⟨_, a, ha, b, hb, hb1, rfl⟩, rfl⟩ := hsurj r
    set S := IntermediateField.adjoin κ ((Finset.univ.image (fun i => Ideal.Quotient.mk nn (g' i)) : Finset _) : Set (A ⧸ nn))
    have hD : ∀ c ∈ D, ∀ hc : c ∈ A, Ideal.Quotient.mk nn ⟨c, hc⟩ ∈ S := by
      intro c hc hcA
      rw [hDdef, Algebra.adjoin_range_eq_range_aeval] at hc
      obtain ⟨P, rfl⟩ := hc
      have e1 : (⟨MvPolynomial.aeval g P, hcA⟩ : A) = MvPolynomial.eval₂Hom κA g' P :=
        Subtype.ext (by rw [hevΩ])
      show Ideal.Quotient.mk nn (⟨MvPolynomial.aeval g P, hcA⟩ : A) ∈ S
      rw [e1, hev]
      refine IntermediateField.algebra_adjoin_le_adjoin κ _ ?_
      have := ResidualIndependence.aeval_mem_adjoin_range (fun i => Ideal.Quotient.mk nn (g' i)) P
      refine Algebra.adjoin_mono ?_ this
      rintro _ ⟨i, rfl⟩; simp
    have hbA : b ∈ A := hDA b hb
    have haA : a ∈ A := hDA a ha
    have hb0 : b ≠ 0 := by intro h; rw [h, map_zero] at hb1; exact zero_ne_one hb1
    have e2 : (⟨a / b, ⟨a, ha, b, hb, hb1, rfl⟩⟩ : A) * ⟨b, hbA⟩ = ⟨a, haA⟩ :=
      Subtype.ext (by simp [hb0])
    have hbR : Ideal.Quotient.mk nn ⟨b, hbA⟩ ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, hmem]; simp [hb1]
    have e3 : Ideal.Quotient.mk nn (⟨a / b, ⟨a, ha, b, hb, hb1, rfl⟩⟩ : A) =
        Ideal.Quotient.mk nn ⟨a, haA⟩ / Ideal.Quotient.mk nn ⟨b, hbA⟩ := by
      rw [eq_div_iff hbR, ← map_mul, e2]
    rw [e3]
    exact div_mem (hD a ha haA) (hD b hb hbA)
  let Wb : Fin d → A ⧸ nn := fun i => Ideal.Quotient.mk nn (g' (Fin.natAdd m0 i))
  have hgW : ∀ i, (g' (Fin.natAdd m0 i) : Ω) = W i := fun i => by simp [g', g]
  have hlift : ∀ {n : ℕ} (z : Fin n → A), AlgebraicIndependent κ (fun i => Ideal.Quotient.mk nn (z i)) →
      Desingularization.AlgebraicIndependentResidues κ w (fun i => (z i : Ω)) := by
    intro n z hz P hP
    have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk nn (z i)) P ≠ 0 := by
      intro h; exact hP ((algebraicIndependent_iff.1 hz) P h)
    rw [← hev, Ne, Ideal.Quotient.eq_zero_iff_mem, hmem, hevΩ] at h1
    exact le_antisymm (by rw [← hevΩ]; exact hA1 _ (MvPolynomial.eval₂Hom κA z P).2) (not_lt.1 h1)
  have hWind : AlgebraicIndependent κ Wb := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    have h := hW' P hP0
    rw [← hev, Ideal.Quotient.eq_zero_iff_mem, hmem, hevΩ] at hP
    have e : (fun i => ((g' (Fin.natAdd m0 i) : A) : Ω)) = fun i => (W i : Ω) := funext hgW
    rw [e, h] at hP
    exact lt_irrefl _ hP
  have hbasis : IsTranscendenceBasis κ Wb := by
    rw [hWind.isTranscendenceBasis_iff_isAlgebraic]
    refine ⟨fun r => ?_⟩
    by_contra hr
    have ht : AlgebraicIndependent κ (fun o : Option (Fin d) => o.elim r Wb) :=
      AlgebraicIndependent.option_iff.2 ⟨hWind, hr⟩
    obtain ⟨y, rfl⟩ := hsurj r
    let z : Fin (d + 1) → A := fun i => (finSuccEquiv d i).elim y (fun j => g' (Fin.natAdd m0 j))
    have hz : AlgebraicIndependent κ (fun i => Ideal.Quotient.mk nn (z i)) := by
      have := ht.comp (finSuccEquiv d) (finSuccEquiv d).injective
      convert this using 1
      funext i
      simp only [Function.comp_apply, z]
      cases (finSuccEquiv d i) <;> rfl
    have hR := hlift z hz
    have hRL : Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) (fun i => (⟨z i, hAL _ (z i).2⟩ : L)) :=
      (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff _).2 hR
    have := le_csSup hbdd ⟨_, hRL⟩
    have hdd : Desingularization.residueTrdeg κ (Desingularization.restrict w L) = sSup {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W} := rfl
    omega
  have htrR : Algebra.trdeg κ (A ⧸ nn) = d := by
    have := hbasis.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  obtain ⟨t, ht⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p κ (A ⧸ nn) e d he htrR
  choose y hy using fun j => hsurj (t j)
  have ht0 : ∀ j, t j ≠ 0 := ResidualIndependence.ne_zero_of_isPBasis p ht
  have hy1 : ∀ j, w ((y j : A) : Ω) = 1 := fun j => by
    have h := ht0 j
    rw [← hy j, Ne, Ideal.Quotient.eq_zero_iff_mem, hmem] at h
    exact le_antisymm (hA1 _ (y j).2) (not_lt.1 h)
  refine ⟨fun j => ⟨y j, hAL _ (y j).2⟩, fun j => hy1 j, fun b hb1 hsum J => ?_, fun b hb1 => ?_⟩
  · choose z hzA hz using fun J => hgen (b J : Ω) (b J).2 (hb1 J)
    have hS : w (∑ J, (∏ j, ((y j : A) : Ω) ^ (J j : ℕ)) * z J ^ p) < 1 := by
      have e : ∑ J, (∏ j, ((y j : A) : Ω) ^ (J j : ℕ)) * z J ^ p =
          ((∑ J, (∏ j, (⟨y j, hAL _ (y j).2⟩ : L) ^ (J j : ℕ)) * b J ^ p : L) : Ω) -
            ∑ J, (∏ j, ((y j : A) : Ω) ^ (J j : ℕ)) * ((b J : Ω) - z J) ^ p := by
        push_cast
        simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hsum ?_)
      refine Valuation.map_sum_lt w one_ne_zero fun J _ => ?_
      rw [map_mul, map_pow, map_prod]
      rw [Finset.prod_eq_one fun j _ => by rw [map_pow, hy1, one_pow], one_mul]
      exact pow_lt_one₀ zero_le (hz J) (Fact.out : p.Prime).ne_zero
    have hS' : ∑ J, (∏ j, t j ^ (J j : ℕ)) * (Ideal.Quotient.mk nn ⟨z J, hzA J⟩) ^ p = 0 := by
      have h0 : Ideal.Quotient.mk nn (∑ J, (∏ j, y j ^ (J j : ℕ)) * ⟨z J, hzA J⟩ ^ p) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, hmem]; push_cast; exact hS
      rw [← h0]
      simp only [map_sum, map_mul, map_prod, map_pow, hy]
    have hz0 := congrFun (ResidualIndependence.eq_zero_of_isPBasis_sum_eq_zero p ht _ hS') J
    rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, hmem] at hz0
    have e : (b J : Ω) = ((b J : Ω) - z J) + z J := by ring
    show w (b J : Ω) < 1
    rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hz J) hz0)
  · obtain ⟨y0, hy0A, hby0⟩ := hgen (b : Ω) b.2 hb1
    obtain ⟨c, hc, -⟩ := ht (Ideal.Quotient.mk nn ⟨y0, hy0A⟩)
    choose z hz using fun J => hsurj (c J)
    refine ⟨fun J => ⟨z J, hAL _ (z J).2⟩, fun J => hA1 _ (z J).2, ?_⟩
    have h1 : Ideal.Quotient.mk nn (⟨y0, hy0A⟩ - ∑ J, (∏ j, y j ^ (J j : ℕ)) * z J ^ p) = 0 := by
      rw [map_sub, hc]
      simp only [map_sum, map_mul, map_prod, map_pow, hy, hz, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, hmem] at h1
    push_cast at h1
    rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.restrict_apply]
    push_cast
    have e : (b : Ω) - ∑ J, (∏ j, ((y j : A) : Ω) ^ (J j : ℕ)) * ((z J : A) : Ω) ^ p =
        ((b : Ω) - y0) + (y0 - ∑ J, (∏ j, ((y j : A) : Ω) ^ (J j : ℕ)) * ((z J : A) : Ω) ^ p) := by ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hby0 h1)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem existsResidueFieldLiftWithPBasis : ExistsResidueFieldLiftWithPBasis.{u} p :=
  existsResidueFieldLiftWithPBasis_corank_zero p (existsLiftedResiduePBasis p)

theorem existsCoefficientFieldOfCorankZero : ExistsCoefficientFieldOfCorankZero.{u} p :=
  existsCoefficientFieldOfCorankZero_of_residueFieldFG p (existsResidueFieldLiftWithPBasis p) (residueFieldFG p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
