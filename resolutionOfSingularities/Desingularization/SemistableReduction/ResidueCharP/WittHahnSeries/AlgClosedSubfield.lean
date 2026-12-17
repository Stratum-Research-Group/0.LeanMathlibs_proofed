import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TruncationNorm

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace SeriesNorm

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]

theorem coeff_zero_pow_of_norm_le_one (hR : ∀ x y : TeichmullerSeries p e κ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (x + y).coeff 0 = x.coeff 0 + y.coeff 0 ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0)
    (h1 : (1 : TeichmullerSeries p e κ).coeff 0 = 1) {y : TeichmullerSeries p e κ} (hy : ‖y‖ ≤ 1) (i : ℕ) : (y ^ i).coeff 0 = y.coeff 0 ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, h1]
  | succ i ih =>
    rw [pow_succ, pow_succ, (hR _ _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy) hy).2, ih]

theorem norm_sum_le_one_and_coeff_zero_sum [IsUltrametricDist (TeichmullerSeries p e κ)] (hR : ∀ x y : TeichmullerSeries p e κ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (x + y).coeff 0 = x.coeff 0 + y.coeff 0 ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0)
    (s : Finset ℕ) (t : ℕ → TeichmullerSeries p e κ) (ht : ∀ i, ‖t i‖ ≤ 1) :
    ‖∑ i ∈ s, t i‖ ≤ 1 ∧ (∑ i ∈ s, t i).coeff 0 = ∑ i ∈ s, (t i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero]
    exact ⟨zero_le_one, by rw [zero_eq_zeroSeries_of_normedFieldModel]; rfl⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ht a) ih.1), by rw [(hR _ _ (ht a) ih.1).1, ih.2]⟩

end

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.subfieldIsAlgClosed_of_isAlgClosedOfDivisible (h3 : IsAlgClosedOfSphericallyCompleteDivisible.{u}) (hsph : SubfieldSphericallyComplete.{u}) (hU : IsUltrametricDistOfField.{u}) (hR : ResidueCoeffZeroRingHom.{u}) : SubfieldIsAlgClosed.{u} := by
  intro p _ e he κ _ _ _ _ G A S heG hdiv hA hS
  have := hU p e he κ
  have : IsUltrametricDist S := ⟨fun x y z => dist_triangle_max (x : TeichmullerSeries p e κ) y z⟩
  have hmem : ∀ y : TeichmullerSeries p e κ, y ∈ S ↔ y ∈ coeffSupportSet G A.toSubring := fun y => by rw [← hS]; rfl
  obtain ⟨hR1, hR2, hMapOne, hCoeffZeroEqResidue⟩ := hR p e he κ
  refine h3 S (hsph p e he κ G A S hS).1 ?_ ?_
  · intro x hx n hn
    have hx0 : (x : TeichmullerSeries p e κ) ≠ 0 := fun h => hx (Subtype.ext h)
    have hx' : (x : TeichmullerSeries p e κ) ≠ zeroSeries := by rwa [← Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.zero_eq_zeroSeries_of_normedFieldModel]
    obtain ⟨h, hhG, hh⟩ := hdiv _ (((hmem _).1 x.2 _).2 (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_order_ne_zero hx')) n hn
    have hs : (single h 1 : TeichmullerSeries p e κ) ∈ S := (hmem _).2 ((singleMemAndOrderLeadingCoeffMem p e κ G A.toSubring).1 h hhG 1 A.one_mem)
    refine ⟨⟨_, hs⟩, ?_⟩
    change ‖(single h 1 : TeichmullerSeries p e κ)‖ ^ n = ‖(x : TeichmullerSeries p e κ)‖
    have hs0 : (single h 1 : TeichmullerSeries p e κ) ≠ 0 := by
      rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.zero_eq_zeroSeries_of_normedFieldModel]; exact Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.ne_zeroSeries_of_coeff_ne_zero (g := h) (by rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_same]; exact one_ne_zero)
    have ho : (single h 1 : TeichmullerSeries p e κ).order = h := HahnSeries.order_single one_ne_zero
    rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_eq_exp_neg_order hs0, Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_eq_exp_neg_order hx0, ← Real.exp_nat_mul, ho, ← hh]
    congr 1; ring
  · intro f hf hdeg hcoef
    have hrA : ∀ i, ((f.coeff i : S) : TeichmullerSeries p e κ).coeff 0 ∈ A := fun i => ((hmem _).1 (f.coeff i).2 0).1
    let g : Polynomial A := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (⟨_, hrA i⟩ : A)
    have hgc : g.coeff f.natDegree = 1 := by
      have h1 : (⟨_, hrA f.natDegree⟩ : A) = 1 := Subtype.ext (by
        change ((f.coeff f.natDegree : S) : TeichmullerSeries p e κ).coeff 0 = 1
        rw [hf.coeff_natDegree]; exact hMapOne)
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      rw [Finset.sum_ite_eq', if_pos (Finset.self_mem_range_succ _), h1]
    have hgd : g.degree ≠ 0 := by
      intro h0
      have h1 : (f.natDegree : WithBot ℕ) ≤ g.degree := Polynomial.le_degree_of_ne_zero (by rw [hgc]; exact one_ne_zero)
      rw [h0] at h1
      have h2 : f.natDegree ≤ 0 := by exact_mod_cast h1
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g hgd
    have hx1 : ‖(teichmuller (a : κ) : TeichmullerSeries p e κ)‖ ≤ 1 := by
      have := (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_le_exp_neg_iff (teichmuller (a : κ) : TeichmullerSeries p e κ) 0).2 (fun g hg => Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_of_ne _ hg.ne)
      simpa using this
    have hCS : (teichmuller (a : κ) : TeichmullerSeries p e κ) ∈ S :=
      (hmem _).2 ((singleMemAndOrderLeadingCoeffMem p e κ G A.toSubring).1 0 G.zero_mem a a.2)
    refine ⟨⟨_, hCS⟩, hx1, ?_⟩
    have hev : ((f.eval ⟨_, hCS⟩ : S) : TeichmullerSeries p e κ) =
        ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i : S) : TeichmullerSeries p e κ) * (teichmuller (a : κ)) ^ i := by
      rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
    have hpw : ∀ i : ℕ, ‖(teichmuller (a : κ) : TeichmullerSeries p e κ) ^ i‖ ≤ 1 := fun i => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
    have ht : ∀ i, ‖((f.coeff i : S) : TeichmullerSeries p e κ) * (teichmuller (a : κ)) ^ i‖ ≤ 1 := fun i => by
      rw [norm_mul]; exact mul_le_one₀ (hcoef i) (norm_nonneg _) (hpw i)
    obtain ⟨hs1, hs2⟩ := Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sum_le_one_and_coeff_zero_sum hR1 (Finset.range (f.natDegree + 1)) _ ht
    change ‖((f.eval ⟨_, hCS⟩ : S) : TeichmullerSeries p e κ)‖ < 1
    rw [hev, ← hR2 _ hs1, hs2]
    have h0 : ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i : S) : TeichmullerSeries p e κ).coeff 0 * (a : κ) ^ i = 0 := by
      have h := congrArg Subtype.val ha.eq_zero
      simpa [g, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using h
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => by rw [(hR1 ((f.coeff i : S) : TeichmullerSeries p e κ) _ (hcoef i) (hpw i)).2, Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_zero_pow_of_norm_le_one hR1 hMapOne hx1, hCoeffZeroEqResidue]

end SeriesNorm
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
