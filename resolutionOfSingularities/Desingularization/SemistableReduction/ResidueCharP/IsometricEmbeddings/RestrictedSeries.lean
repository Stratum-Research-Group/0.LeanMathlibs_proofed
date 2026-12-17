import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldSphericallyComplete
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AlgClosedOfDivisible
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericallyCompleteOpenBall
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {κ : Type u} [Field κ]

noncomputable def inclusion (G : AddSubgroup ℝ) (A : Subfield κ) : HahnSeries G A →+* RealHahnSeriesField κ :=
  (RealHahnSeriesField.map A.subtype).comp (HahnSeries.embDomainRingHom G.subtype Subtype.val_injective (fun _ _ => Iff.rfl))

open Classical in
theorem inclusion_coeff (G : AddSubgroup ℝ) (A : Subfield κ) (y : HahnSeries G A) (γ : ℝ) :
    (inclusion G A y).coeff γ = if h : γ ∈ G then ((y.coeff ⟨γ, h⟩ : A) : κ) else 0 := by
  change A.subtype ((HahnSeries.embDomain _ y).coeff γ) = _
  split_ifs with h
  · have := HahnSeries.embDomain_coeff (f := ⟨⟨G.subtype, Subtype.val_injective⟩, Iff.rfl⟩) (x := y) (a := ⟨γ, h⟩)
    exact congrArg A.subtype this
  · rw [HahnSeries.embDomain_notin_image_support]
    · rfl
    · rintro ⟨a, -, ha⟩
      exact h (ha ▸ a.2)

open Classical in
noncomputable def restrictedProjection (G : AddSubgroup ℝ) (A : Subfield κ) (z : RealHahnSeriesField κ) : RealHahnSeriesField κ :=
  RealHahnSeriesField.mk (fun γ => if γ ∈ G ∧ z.coeff γ ∈ A then z.coeff γ else 0) (z.isWF_support.subset fun γ hγ h => hγ (by simp [h]))

open Classical in
theorem restrictedProjection_coeff (G : AddSubgroup ℝ) (A : Subfield κ) (z : RealHahnSeriesField κ) (γ : ℝ) :
    (restrictedProjection G A z).coeff γ = if γ ∈ G ∧ z.coeff γ ∈ A then z.coeff γ else 0 := rfl

theorem restrictedProjection_mem (G : AddSubgroup ℝ) (A : Subfield κ) (z : RealHahnSeriesField κ) : restrictedProjection G A z ∈ restrictedSeries G A.toSubring := fun γ => by
  rw [restrictedProjection_coeff]
  split_ifs with h
  · exact ⟨h.2, fun _ => h.1⟩
  · exact ⟨A.zero_mem, fun h' => absurd rfl h'⟩

theorem norm_restrictedProjection_sub_le (G : AddSubgroup ℝ) (A : Subfield κ) (z a : RealHahnSeriesField κ) (ha : a ∈ restrictedSeries G A.toSubring) : ‖restrictedProjection G A z - a‖ ≤ ‖z - a‖ := by
  refine RealHahnSeriesField.norm_le_norm_of_support_subset fun γ h => ?_
  rw [RealHahnSeriesField.coeff_sub] at h ⊢
  have hz : z.coeff γ = a.coeff γ := sub_eq_zero.1 h
  rw [restrictedProjection_coeff]
  by_cases ha0 : a.coeff γ = 0
  · rw [ha0, sub_zero]; split_ifs <;> simp [hz, ha0]
  · rw [if_pos ⟨(ha γ).2 ha0, by rw [hz]; exact (ha γ).1⟩, hz, sub_self]
end

theorem restrictedSeriesIsSubfield : RestrictedSeriesIsSubfield.{u} := by
  intro κ _ G A
  refine ⟨(inclusion G A).fieldRange, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩ γ
    rw [inclusion_coeff]
    split_ifs with h
    · exact ⟨(y.coeff ⟨γ, h⟩).2, fun _ => h⟩
    · exact ⟨A.zero_mem, fun h' => absurd rfl h'⟩
  · intro hx
    let f : G → A := fun g => ⟨x.coeff g, (hx g).1⟩
    have hf : (Function.support f).IsPWO := by
      intro s
      obtain ⟨m, n, hmn, h⟩ := x.isPWO_support (fun n => ⟨((s n).1 : ℝ), fun hn => (s n).2 (Subtype.ext hn)⟩)
      exact ⟨m, n, hmn, h⟩
    refine ⟨⟨f, hf⟩, RealHahnSeriesField.ext fun γ => ?_⟩
    rw [inclusion_coeff]
    split_ifs with h
    · rfl
    · by_contra hne; exact h ((hx γ).2 (Ne.symm hne))

namespace UnitBallCoefficients
section
variable {κ : Type u} [Field κ]

theorem coeff_zero_pow_of_norm_le_one (hR : ∀ x y : RealHahnSeriesField κ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (x + y).coeff 0 = x.coeff 0 + y.coeff 0 ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0)
    (h1 : (1 : RealHahnSeriesField κ).coeff 0 = 1) {y : RealHahnSeriesField κ} (hy : ‖y‖ ≤ 1) (i : ℕ) : (y ^ i).coeff 0 = y.coeff 0 ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, h1]
  | succ i ih =>
    rw [pow_succ, pow_succ, (hR _ _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy) hy).2, ih]

theorem norm_sum_le_one_and_coeff_zero_sum (hR : ∀ x y : RealHahnSeriesField κ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (x + y).coeff 0 = x.coeff 0 + y.coeff 0 ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0)
    (s : Finset ℕ) (t : ℕ → RealHahnSeriesField κ) (ht : ∀ i, ‖t i‖ ≤ 1) :
    ‖∑ i ∈ s, t i‖ ≤ 1 ∧ (∑ i ∈ s, t i).coeff 0 = ∑ i ∈ s, (t i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero]
    exact ⟨zero_le_one, rfl⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ht a) ih.1), by rw [(hR _ _ (ht a) ih.1).1, ih.2]⟩
end
end UnitBallCoefficients

theorem sphericallyCompleteAndAlgClosed : SphericallyCompleteAndAlgClosed.{u} := by
  intro κ _ G A S hdiv hA hS
  have : IsUltrametricDist S := ⟨fun x y z => dist_triangle_max (x : RealHahnSeriesField κ) y z⟩
  have hmem : ∀ y : RealHahnSeriesField κ, y ∈ S ↔ y ∈ restrictedSeries G A.toSubring := fun y => by rw [← hS]; rfl
  have hc : TeichmullerExpansion.TeichmullerSeries.SphericallyComplete S := by
    intro T hT hpair
    obtain ⟨w, hw⟩ := hahnField_sphericallyComplete κ ((fun a : S × ℝ => ((a.1 : RealHahnSeriesField κ), a.2)) '' T) (hT.image _) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨z, hz1, hz2⟩ := hpair a ha b hb
      exact ⟨z, hz1, hz2⟩)
    have hw' : ∀ a ∈ T, ‖w - a.1‖ ≤ a.2 := fun a ha => by
      have := Set.mem_iInter₂.1 hw _ ⟨a, ha, rfl⟩
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    refine ⟨⟨restrictedProjection G A w, (hmem _).2 (restrictedProjection_mem G A w)⟩, Set.mem_iInter₂.2 fun a ha => ?_⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
    exact (norm_restrictedProjection_sub_le G A w a.1 ((hmem _).1 a.1.2)).trans (hw' a ha)
  obtain ⟨hR1, hR2, hMapOne, hCoeffZeroEqResidue⟩ := coeffZeroIsResidueHom κ
  refine ⟨hc, TeichmullerExpansion.TeichmullerSeries.sphericallyCompleteOpenOfClosed S hc, TeichmullerExpansion.TeichmullerSeries.isAlgClosedOfSphericallyCompleteDivisible S hc ?_ ?_⟩
  · intro x hx n hn
    have hx0 : (x : RealHahnSeriesField κ) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨h, hhG, hh⟩ := hdiv _ (((hmem _).1 x.2 _).2 (RealHahnSeriesField.coeff_order_ne_zero hx0)) n hn
    have hs : (single h 1 : RealHahnSeriesField κ) ∈ S := (hmem _).2 fun γ => by
      by_cases hγ : γ = h
      · subst hγ; rw [coeff_single_same]; exact ⟨A.one_mem, fun _ => hhG⟩
      · rw [coeff_single_of_ne hγ]; exact ⟨A.zero_mem, fun h' => absurd rfl h'⟩
    refine ⟨⟨_, hs⟩, ?_⟩
    change ‖(single h 1 : RealHahnSeriesField κ)‖ ^ n = ‖(x : RealHahnSeriesField κ)‖
    rw [RealHahnSeriesField.norm_single _ one_ne_zero, RealHahnSeriesField.norm_of_ne_zero hx0, ← Real.exp_nat_mul, ← hh]
    congr 1; ring
  · intro f hf hdeg hcoef
    have hrA : ∀ i, ((f.coeff i : S) : RealHahnSeriesField κ).coeff 0 ∈ A := fun i => ((hmem _).1 (f.coeff i).2 0).1
    let g : Polynomial A := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (⟨_, hrA i⟩ : A)
    have hgc : g.coeff f.natDegree = 1 := by
      have h1 : (⟨_, hrA f.natDegree⟩ : A) = 1 := Subtype.ext (by
        change ((f.coeff f.natDegree : S) : RealHahnSeriesField κ).coeff 0 = 1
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
    have hx1 : ‖(C (a : κ) : RealHahnSeriesField κ)‖ ≤ 1 := RealHahnSeriesField.norm_C_le_one _
    have hCS : (C (a : κ) : RealHahnSeriesField κ) ∈ S := (hmem _).2 fun γ => by
      by_cases hγ : γ = 0
      · subst hγ; rw [coeff_C_zero]; exact ⟨a.2, fun _ => G.zero_mem⟩
      · rw [coeff_C_of_ne hγ]; exact ⟨A.zero_mem, fun h' => absurd rfl h'⟩
    refine ⟨⟨_, hCS⟩, hx1, ?_⟩
    have hev : ((f.eval ⟨_, hCS⟩ : S) : RealHahnSeriesField κ) =
        ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i : S) : RealHahnSeriesField κ) * (C (a : κ)) ^ i := by
      rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
    have hpw : ∀ i : ℕ, ‖(C (a : κ) : RealHahnSeriesField κ) ^ i‖ ≤ 1 := fun i => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
    have ht : ∀ i, ‖((f.coeff i : S) : RealHahnSeriesField κ) * (C (a : κ)) ^ i‖ ≤ 1 := fun i => by
      rw [norm_mul]; exact mul_le_one₀ (hcoef i) (norm_nonneg _) (hpw i)
    obtain ⟨hs1, hs2⟩ := UnitBallCoefficients.norm_sum_le_one_and_coeff_zero_sum hR1 (Finset.range (f.natDegree + 1)) _ ht
    change ‖((f.eval ⟨_, hCS⟩ : S) : RealHahnSeriesField κ)‖ < 1
    rw [hev, ← hR2 _ hs1, hs2]
    have h0 : ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i : S) : RealHahnSeriesField κ).coeff 0 * (a : κ) ^ i = 0 := by
      have h := congrArg Subtype.val ha.eq_zero
      simpa [g, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using h
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => by rw [(hR1 ((f.coeff i : S) : RealHahnSeriesField κ) _ (hcoef i) (hpw i)).2, UnitBallCoefficients.coeff_zero_pow_of_norm_le_one hR1 hMapOne hx1, hCoeffZeroEqResidue]

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
