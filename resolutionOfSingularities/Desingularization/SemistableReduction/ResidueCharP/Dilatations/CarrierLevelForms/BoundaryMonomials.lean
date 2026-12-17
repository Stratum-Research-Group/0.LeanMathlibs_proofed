import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DominatingGeneratorMonomials
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartLocalRingLift
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

private theorem add_div_add_sub_mul_inv {F : Type u} [Field F] (oa na ob nb : F) (h1 : ob + nb ≠ 0) (h2 : ob ≠ 0) :
    (oa + na) / (ob + nb) - oa * ob⁻¹ = (ob + nb)⁻¹ * na - (ob + nb)⁻¹ * ob⁻¹ * oa * nb := by
  field_simp; ring

theorem exists_sub_mem_span_of_mem_center_adjoin {R' B : Subalgebra vk.integer K} {S : Set K} (hR' : IsLocalSubalgebra R') (hB : B ≤ R') (hsat : ∀ b ∈ B, IsUnitIn R' b → IsUnitIn B b) (hS : S ⊆ nonunitsIn R')
    {f : K} (hf : f ∈ centerOn R' (adjoinSet B S)) : ∃ c ∈ B, f - c ∈ Submodule.span (centerOn R' (adjoinSet B S)) S := by
  have hle : adjoinSet B S ≤ R' := adjoin_le hB fun x hx => (hS hx).1
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (mem_centerOn_iff hR' hle).1 hf
  obtain ⟨oa, hoa, hna⟩ := exists_sub_mem_span_of_mem_adjoinSet ha
  obtain ⟨ob, hob, hnb⟩ := exists_sub_mem_span_of_mem_adjoinSet hb
  have hnbn : b - ob ∈ nonunitsIn R' := mem_nonunitsIn_of_mem_span hR' hle hS hnb
  have hobu' : IsUnitIn R' ob := by
    have := isUnitIn_sub_of_mem_nonunitsIn hR' hbu hnbn
    rwa [sub_sub_cancel] at this
  have hobu := hsat ob hob hobu'
  refine ⟨oa * ob⁻¹, mul_mem hoa hobu.2.2, ?_⟩
  have hbi : b⁻¹ ∈ centerOn R' (adjoinSet B S) := ((isUnitIn_centerOn_iff hR' hle (le_centerOn _ _ hb)).2 hbu).2.2
  have hBs : B ≤ centerOn R' (adjoinSet B S) := (le_adjoin _ _).trans (le_centerOn _ _)
  have e := add_div_add_sub_mul_inv oa (a - oa) ob (b - ob) (by rw [add_sub_cancel]; exact hbu.2.1) hobu.2.1
  rw [add_sub_cancel, add_sub_cancel] at e
  rw [e]
  exact Submodule.sub_mem _ (mul_mem_span hbi (mem_span_of_le (le_centerOn _ _) hna))
    (mul_mem_span (mul_mem (mul_mem hbi (hBs hobu.2.2)) (hBs hoa)) (mem_span_of_le (le_centerOn _ _) hnb))

theorem nonUnits_center_adjoin_eq_span {R' B ξ : Subalgebra vk.integer K} {S : Set K} (hR' : IsLocalSubalgebra R') (hξ : IsLocalSubalgebra ξ) (hR'ξ : R' ≤ ξ) (hB : B ≤ R') (hsat : ∀ b ∈ B, IsUnitIn R' b → IsUnitIn B b)
    (hSR : S ⊆ R') (hS : S ⊆ nonunitsIn ξ) :
    {f | f ∈ centerOn R' (adjoinSet B S) ∧ f ∈ nonunitsIn ξ} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (centerOn R' (adjoinSet B S)) ({f | f ∈ B ∧ f ∈ nonunitsIn ξ} ∪ S) := by
  have hS' : S ⊆ nonunitsIn R' := fun x hx => mem_nonunitsIn_of_le hR'ξ (hSR hx) (hS hx)
  have hle : adjoinSet B S ≤ R' := adjoin_le hB hSR
  have hBs : B ≤ centerOn R' (adjoinSet B S) := (le_adjoin _ _).trans (le_centerOn _ _)
  have hSs : S ⊆ centerOn R' (adjoinSet B S) := fun x hx => le_centerOn _ _ (subset_adjoin _ _ hx)
  apply Set.Subset.antisymm
  · rintro f ⟨hf, hfn⟩
    obtain ⟨c, hc, hd⟩ := exists_sub_mem_span_of_mem_center_adjoin hR' hB hsat hS' hf
    have hdn : f - c ∈ nonunitsIn ξ := mem_nonunitsIn_of_mem_span hξ ((centerOn_le hle).trans hR'ξ) hS hd
    have hcn : c ∈ nonunitsIn ξ := by
      have := sub_mem_nonunitsIn hξ hfn hdn
      rwa [sub_sub_cancel] at this
    have e : f = c + (f - c) := by ring
    show f ∈ Submodule.span _ _
    rw [e]
    exact Submodule.add_mem _ (subset_span (Or.inl ⟨hc, hcn⟩)) (span_mono Set.subset_union_right hd)
  · intro f hf
    have h1 : ({f | f ∈ B ∧ f ∈ nonunitsIn ξ} ∪ S) ⊆ centerOn R' (adjoinSet B S) := Set.union_subset (fun x hx => hBs hx.1) hSs
    have h2 : ({f | f ∈ B ∧ f ∈ nonunitsIn ξ} ∪ S) ⊆ nonunitsIn ξ := Set.union_subset (fun x hx => hx.2) hS
    exact ⟨mem_subalgebra_of_mem_span_of_subset h1 hf, mem_nonunitsIn_of_mem_span hξ ((centerOn_le hle).trans hR'ξ) h2 hf⟩

theorem isUnitIn_zpow {ξ : Subalgebra vk.integer K} {u : K} (hu : IsUnitIn ξ u) (n : ℤ) : IsUnitIn ξ (u ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact isUnitIn_pow hu m
  · rw [zpow_neg, zpow_natCast]; exact IsUnitIn.inv (isUnitIn_pow hu m)

theorem isUnitIn_prod {ξ : Subalgebra vk.integer K} {ι : Type} (s : Finset ι) {u : ι → K} (hu : ∀ i ∈ s, IsUnitIn ξ (u i)) : IsUnitIn ξ (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact IsUnitIn.mul (hu i (Finset.mem_insert_self _ _)) (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))
end

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g} {P : LocalData X}

theorem LogCoordChoice.boundaryMonomial_add (co : LogCoordChoice P) (he : ∀ i, co.e i ≠ 0) (a b : Fin co.C.r → ℤ) : co.monomial (fun i => a i + b i) = co.monomial a * co.monomial b := by
  unfold LogCoordChoice.monomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (he i) _ _

theorem LogCoordChoice.boundaryMonomial_neg (co : LogCoordChoice P) (a : Fin co.C.r → ℤ) : co.monomial (fun i => -a i) = (co.monomial a)⁻¹ := by
  unfold LogCoordChoice.monomial
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_neg _ _

theorem LogCoordChoice.boundaryMonomial_sub (co : LogCoordChoice P) (he : ∀ i, co.e i ≠ 0) (a b : Fin co.C.r → ℤ) : co.monomial (fun i => a i - b i) = co.monomial a * (co.monomial b)⁻¹ := by
  rw [← co.boundaryMonomial_neg, ← co.boundaryMonomial_add he]
  congr 1

theorem LogCoordChoice.boundaryMonomial_const_mul (co : LogCoordChoice P) (n : ℤ) (a : Fin co.C.r → ℤ) : co.monomial (fun i => n * a i) = co.monomial a ^ n := by
  unfold LogCoordChoice.monomial
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ => by show co.e i ^ (n * a i) = _; rw [mul_comm, zpow_mul]

theorem LogCoordChoice.boundaryMonomial_ne_zero (co : LogCoordChoice P) (he : ∀ i, co.e i ≠ 0) (a : Fin co.C.r → ℤ) : co.monomial a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (he i)

theorem LogCoordChoice.boundaryMonomial_mem (co : LogCoordChoice P) {B : Subalgebra X.L.valuation.integer X.L.FormField} (he : ∀ i, co.e i ∈ B) {a : Fin co.C.r → ℤ} (ha : ∀ i, 0 ≤ a i) : co.monomial a ∈ B := by
  refine prod_mem fun i _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (ha i)
  rw [hn, zpow_natCast]; exact pow_mem (he i) n

theorem LogCoordChoice.boundaryMonomial_isUnitIn (co : LogCoordChoice P) {B : Subalgebra X.L.valuation.integer X.L.FormField} (he : ∀ i, IsUnitIn B (co.e i)) (a : Fin co.C.r → ℤ) : IsUnitIn B (co.monomial a) :=
  isUnitIn_prod _ fun i _ => isUnitIn_zpow (he i) _

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
