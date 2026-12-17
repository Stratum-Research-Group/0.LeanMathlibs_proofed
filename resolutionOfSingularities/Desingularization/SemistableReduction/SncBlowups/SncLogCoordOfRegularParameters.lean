import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace ExistsSncLogCoordOfResidue

def nonnegOrthant (r : ℕ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)
  zero_mem' := fun _ => le_refl 0

theorem closure_range_single_eq_nonnegOrthant (r : ℕ) :
    AddSubmonoid.closure (Set.range (fun i : Fin r => (Pi.single i 1 : Fin r → ℤ))) = nonnegOrthant r := by
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    rintro _ ⟨i, rfl⟩ j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · intro a ha
    have : a = ∑ i, (a i).toNat • (Pi.single i 1 : Fin r → ℤ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Int.toNat_of_nonneg (ha j)]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [this]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

theorem nonnegOrthant_fg (r : ℕ) : (nonnegOrthant r).FG := by
  rw [← closure_range_single_eq_nonnegOrthant]
  exact (AddSubmonoid.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩

theorem mem_nonnegOrthant_of_nsmul_mem (r : ℕ) : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ nonnegOrthant r → a ∈ nonnegOrthant r := by
  intro a n hn h i
  have := h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  by_contra hc
  push Not at hc
  have : (n : ℤ) * a i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) hc
  omega

theorem closure_nonnegOrthant_eq_top (r : ℕ) : AddSubgroup.closure (nonnegOrthant r : Set (Fin r → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have h1 : (fun i => max (a i) 0) ∈ nonnegOrthant r := fun i => le_max_right _ _
  have h2 : (fun i => max (-a i) 0) ∈ nonnegOrthant r := fun i => le_max_right _ _
  have : a = (fun i => max (a i) 0) - (fun i => max (-a i) 0) := by
    ext i; simp only [Pi.sub_apply]; rcases le_total (a i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by omega)]; ring
    · rw [max_eq_left h, max_eq_right (by omega)]; ring
  rw [this]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure h1) (AddSubgroup.subset_closure h2)

theorem prod_zpow_single_eq {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) :
    ((∏ j, e j ^ (Pi.single i 1 : Fin r → ℤ) j : Kˣ) : K) = e i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp
end ExistsSncLogCoordOfResidue
open Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isSncLogCoord_of_regularParameters {R : Subalgebra k K} {πR : Set K} {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (hmax : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (e i : K)) ∪ Set.range y))
    (hres : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W)
    (hsep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ Desingularization.LogRegularModels.nonUnits R ∧
      Desingularization.LogRegularModels.IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q)))
    (hdim : Algebra.trdeg k K = (r + c + d : ℕ))
    (hrad : Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {∏ i, (e i : K)}) :
    ∃ C : Desingularization.LogRegularModels.LogCoordinates R πR, IsSncLogCoord C ∧ ∃ (h1 : C.r = r) (h2 : C.c = c),
      (∀ i, (C.e i : K) = e (Fin.cast h1 i)) ∧ ∀ l, C.y l = y (Fin.cast h2 l) := by
  have heR : ∀ i, (e i : K) ∈ R := by
    intro i
    have : (e i : K) ∈ Desingularization.LogRegularModels.nonUnits R := by rw [hmax]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    exact this.1
  have hmono : ∀ a ∈ nonnegOrthant r, ((∏ i, e i ^ a i : Kˣ) : K) ∈ R := fun a ha =>
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem_of_closure_eq e R (closure_range_single_eq_nonnegOrthant r)
      (by rintro _ ⟨i, rfl⟩; show ((∏ j, e j ^ _ : Kˣ) : K) ∈ R; rw [prod_zpow_single_eq]; exact heR i) a ha
  refine ⟨{ r := r, c := c, d := d, e := e, Q := nonnegOrthant r, y := y, W := W, fg := nonnegOrthant_fg r,
             sat := mem_nonnegOrthant_of_nsmul_mem r, gen := closure_nonnegOrthant_eq_top r, maxl := ?_, res := hres, sep := hsep,
             dim := hdim, bdry := ?_ }, fun a => Iff.rfl, rfl, rfl, fun i => rfl, fun l => rfl⟩
  · rw [hmax]; unfold Desingularization.LogRegularModels.spanIn; congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · apply Submodule.subset_span; left
        refine ⟨Pi.single i 1, fun j => ?_, fun h => ?_, (prod_zpow_single_eq e i).symm⟩
        · by_cases h : j = i
          · subst h; simp
          · simp [h]
        · have := congr_fun h i; simp at this
      · exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ (⟨a, ha, h0, rfl⟩ | ⟨l, rfl⟩)
      · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra h; push Not at h; exact h0 (funext h)
        have hpos : 1 ≤ a i := by have := ha i; omega
        have hb : a - Pi.single i 1 ∈ nonnegOrthant r := by
          intro j; by_cases hj : j = i
          · subst hj; simp; omega
          · simp [hj]; exact ha j
        have : ((∏ j, e j ^ a j : Kˣ) : K) =
            ((∏ j, e j ^ (a - Pi.single i 1 : Fin r → ℤ) j : Kˣ) : K) * (e i : K) := by
          rw [← prod_zpow_single_eq e i, ← Units.val_mul, ← Finset.prod_mul_distrib]
          congr 1; apply Finset.prod_congr rfl; intro j _; rw [← zpow_add]; congr 1; simp
        rw [this]
        have := Submodule.smul_mem (Submodule.span R (Set.range (fun i => (e i : K)) ∪ Set.range y))
          (⟨_, hmono _ hb⟩ : R) (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
        rw [Subalgebra.smul_def] at this; exact this
      · exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
  · refine ⟨fun _ => 1, fun _ => zero_le_one, fun a ha => ⟨(∑ i, a i).toNat, fun j => ?_⟩, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, mul_one]
      have h1 := Finset.single_le_sum (f := a) (fun i _ => ha i) (Finset.mem_univ j)
      have h2 := Int.self_le_toNat (∑ i, a i)
      omega
    · rw [hrad]; congr; simp
end Desingularization.SemistableReduction.SingularLocusIdeals
