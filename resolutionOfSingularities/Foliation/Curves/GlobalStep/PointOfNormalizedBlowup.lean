import Foliation.Curves.GlobalStep.ExponentBound
import Foliation.Compat.Algebra.NormalizedBlowupChart

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem normal_of_isIntegrallyClosed_of_fraction {S : Subalgebra k L} (hS : IsIntegrallyClosed S)
    (hfrac : ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) : IsNormal S := by
  have : IsFractionRing S L := Localizations.isFractionRing_of_spansFractionField hfrac
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := S) (K := L)).1 hx
  exact y.2

theorem isUnitIn_of_dominates_of_mem {S R' : Subalgebra k L} (hd : Dominates S R') {b : L} (hb : b ∈ R') (hu : IsUnitIn S b) :
    IsUnitIn R' b := by
  by_contra h
  exact (hd.2 ⟨hb, h⟩).2 hu

theorem mem_of_monic_root_of_normal {R' : Subalgebra k L} (hN : IsNormal R') {x : L} (p : Polynomial L) (hp : p.Monic)
    (hc : ∀ j, p.coeff j ∈ R') (he : p.eval x = 0) : x ∈ R' := by
  have hl : p ∈ Polynomial.lifts (algebraMap R' L) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  exact hN x ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact he⟩

theorem exists_dominated_mem_normalizedBlowup [Desingularization.PerfectBaseField k] (At S : Subalgebra k L) (hSloc : IsLocalRing S)
    (hSfrac : ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) (hSint : IsIntegrallyClosed S) (hAtS : At ≤ S)
    (Co : Finset L)
    (h2 : let C : Set L := (Algebra.adjoin k (Co : Set L) : Set L)
      let P : Set L := {z | ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ b ∉ nonUnits S ∧ z = a / b}
      let Pint : Set L := {x | ∃ p : Polynomial L, p.Monic ∧ (∀ j, p.coeff j ∈ P) ∧ p.eval x = 0}
      (S : Set L) = {z | ∃ a ∈ Pint, ∃ b ∈ Pint, b ≠ 0 ∧ b ∉ nonUnits S ∧ z = a / b})
    (G : Set L) (j : L) (hjG : j ∈ G) (hj0 : j ≠ 0) (hdiv : ∀ x ∈ G, x / j ∈ S)
    (hco : ∀ c ∈ Co, ∃ j' ∈ G, j' / j = c) :
    ∃ R ∈ spec At, Dominates S R ∧
      S ∈ spec (normalization (Algebra.adjoin k ((R : Set L) ∪ (fun f => f / j) '' spanIn R G))) ∧
      S ∈ normalizedBlowup (spec At) (fun R => spanIn R G) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hSL : IsLocalSubalgebra S := Localizations.isLocalSubalgebra_iff_isLocalRing.2 hSloc
  have hSN : IsNormal S := normal_of_isIntegrallyClosed_of_fraction hSint hSfrac
  obtain ⟨R, ⟨hR, hd⟩, -⟩ := Localizations.existsUnique_mem_spec_dominates hSL hAtS
  set T0 := Algebra.adjoin k ((R : Set L) ∪ (fun f => f / j) '' spanIn R G) with hT0
  have hspan : ∀ y ∈ spanIn R G, y / j ∈ S := by
    intro y hy
    unfold spanIn at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hdiv x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_div]; exact S.add_mem hx hy
    | smul a x _ hx => rw [Algebra.smul_def, mul_div_assoc]; exact S.mul_mem (hd.1 a.2) hx
  have hT0S : T0 ≤ S := by
    rw [hT0, Algebra.adjoin_le_iff]
    rintro y (hy | ⟨y', hy', rfl⟩)
    · exact hd.1 hy
    · exact hspan y' hy'
  have hTS : normalization T0 ≤ S := NormalizedBlowupChartDescription.normalize_le hb hT0S hSN
  have hSL' := hSL
  obtain ⟨R', ⟨hR', hd'⟩, -⟩ := Localizations.existsUnique_mem_spec_dominates hSL hTS
  have hR'N : IsNormal R' := NormalizedBlowupChartDescription.isNormal_of_mem_spec (NormalizedBlowupChartDescription.isNormal_normalize hb T0) hR'
  have hTR' : normalization T0 ≤ R' := Localizations.le_of_mem_spec hR'
  have hCR' : Algebra.adjoin k (Co : Set L) ≤ R' := by
    rw [Algebra.adjoin_le_iff]
    intro c hc
    obtain ⟨j', hj', rfl⟩ := hco c hc
    exact hTR' (NormalizedBlowupChartDescription.le_normalize T0
      (Algebra.subset_adjoin (Or.inr ⟨j', Submodule.subset_span hj', rfl⟩)))
  have hinv : ∀ b ∈ R', b ∈ S → b ∉ nonUnits S → b⁻¹ ∈ R' := by
    intro b hbR hbS hbn
    have hu : IsUnitIn S b := by
      by_contra h; exact hbn ⟨hbS, h⟩
    exact (isUnitIn_of_dominates_of_mem hd' hbR hu).2.2
  have hP : ∀ z, (∃ a ∈ (Algebra.adjoin k (Co : Set L) : Set L), ∃ b ∈ (Algebra.adjoin k (Co : Set L) : Set L),
      b ≠ 0 ∧ b ∉ nonUnits S ∧ z = a / b) → z ∈ R' := by
    rintro z ⟨a, ha, b, hbC, -, hbn, rfl⟩
    rw [div_eq_mul_inv]
    exact R'.mul_mem (hCR' ha) (hinv b (hCR' hbC) (hd'.1 (hCR' hbC)) hbn)
  have hPint : ∀ x, (∃ p : Polynomial L, p.Monic ∧ (∀ j, p.coeff j ∈
      {z | ∃ a ∈ (Algebra.adjoin k (Co : Set L) : Set L), ∃ b ∈ (Algebra.adjoin k (Co : Set L) : Set L),
        b ≠ 0 ∧ b ∉ nonUnits S ∧ z = a / b}) ∧ p.eval x = 0) → x ∈ R' := by
    rintro x ⟨p, hp, hc, he⟩
    exact mem_of_monic_root_of_normal hR'N p hp (fun j => hP _ (hc j)) he
  have hSR' : S ≤ R' := by
    intro z hz
    have hz' : z ∈ (S : Set L) := hz
    rw [h2] at hz'
    obtain ⟨a, ha, b, hb', -, hbn, rfl⟩ := hz'
    have haR := hPint a ha
    have hbR := hPint b hb'
    rw [div_eq_mul_inv]
    exact R'.mul_mem haR (hinv b hbR (hd'.1 hbR) hbn)
  have hSeq : S = R' := le_antisymm hSR' hd'.1
  rw [← hSeq] at hR'
  exact ⟨R, hR, hd, hR', R, hR, j, Submodule.subset_span hjG, hj0, _, rfl, hR', hd⟩

end

end Foliation.Curves.GlobalStep
