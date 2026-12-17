import Desingularization.SemistableReduction.SncBlowups.ResidueFieldEquiv
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem trdeg_residueField_eq_trdeg_fractionRing_quotient (A R : Subalgebra k K) (h : A ≤ R) [IsLocalRing R] (p : Ideal A) [p.IsPrime]
    (hl : @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _) :
    Algebra.trdeg k (IsLocalRing.ResidueField R) = Algebra.trdeg k (FractionRing (A ⧸ p)) := by
  let _ : Algebra A R := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e1 : R ≃ₐ[k] Localization.AtPrime p :=
    (IsLocalization.algEquiv p.primeCompl R (Localization.AtPrime p)).restrictScalars k
  let e2 := IsLocalRing.ResidueField.mapAlgEquiv e1
  let e3 : FractionRing (A ⧸ p) ≃ₐ[k] p.ResidueField :=
    (FractionRing.algEquiv (A ⧸ p) p.ResidueField).restrictScalars k
  rw [e2.trdeg_eq, ← e3.trdeg_eq]

theorem isFractionRing_of_spansFractionField (A : Subalgebra k K) (hA : SpansFractionField A) : IsFractionRing A K := by
  refine IsFractionRing.of_field A K fun z => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hA z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem exists_isPrime_height_add_trdeg_residueField_eq (hB : SubalgebraSpectrumProperties k) (hD : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k) {A ξ : Subalgebra k K} (hA : A.FG)
    (hAf : SpansFractionField A) (hξ : ξ ∈ Desingularization.LogRegularModels.spec A) (n : ℕ) (hn : Algebra.trdeg k K = n)
    {K₁ : Type u} [Field K₁] [Algebra k K₁] (ρ : ξ →ₐ[k] K₁) (hρ : IsResidueMap ξ ρ) :
    ∃ (q : Ideal A) (_ : q.IsPrime), (∀ a : A, a ∈ q ↔ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a) ∧ ξ = Desingularization.LogRegularModels.localizationAt A q ∧
      ∃ h d : ℕ, q.height = h ∧ Algebra.trdeg k K₁ = d ∧ h + d = n := by
  have hl := hB.spec_iff.mp hξ
  have hle : A ≤ ξ := hl.2.1
  have : IsLocalRing ξ := hB.loc_iff.mp hl.1
  obtain ⟨q, hq, hqm, hξq, hloc⟩ := hB.atPrime hle hξ
  have : IsFractionRing A K := isFractionRing_of_spansFractionField A hAf
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA
  have htrA : Algebra.trdeg k (FractionRing A) = n := by
    rw [((FractionRing.algEquiv A K).restrictScalars k).trdeg_eq]; exact hn
  obtain ⟨h, d, hh, hd, hs⟩ := hD A n htrA q hq
  refine ⟨q, hq, hqm, hξq, h, d, hh, ?_, hs⟩
  rw [← (residueFieldEquiv hB hρ).trdeg_eq, trdeg_residueField_eq_trdeg_fractionRing_quotient A ξ hle q hloc, hd]

theorem eq_of_closureIdeal_subset_of_trdeg_eq (hB : SubalgebraSpectrumProperties k) (hD : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k) {K₁ K₂ : Type u} [Field K₁] [Algebra k K₁]
    [Field K₂] [Algebra k K₂] {A R ξ ξ' : Subalgebra k K} (hA : A.FG) (hAf : SpansFractionField A) (hRA : R ∈ Desingularization.LogRegularModels.spec A)
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (hξ' : ξ' ∈ Desingularization.LogRegularModels.spec R) (n : ℕ) (hn : Algebra.trdeg k K = n)
    (ρ : ξ →ₐ[k] K₁) (hρ : IsResidueMap ξ ρ) (ρ' : ξ' →ₐ[k] K₂) (hρ' : IsResidueMap ξ' ρ') (c : ℕ)
    (htr : (c : Cardinal) + Algebra.trdeg k K₁ = c + Algebra.trdeg k K₂)
    (hcl : closureIdeal ξ' R ⊆ closureIdeal ξ R) : ξ = ξ' := by
  have hAR : A ≤ R := (hB.spec_iff.mp hRA).2.1
  have hRξ : R ≤ ξ := (hB.spec_iff.mp hξ).2.1
  have hRξ' : R ≤ ξ' := (hB.spec_iff.mp hξ').2.1
  obtain ⟨q, hq, hqm, hξq, h, d, hh, hd, hs⟩ := exists_isPrime_height_add_trdeg_residueField_eq hB hD hA hAf (hB.trans hRA hξ) n hn ρ hρ
  obtain ⟨q', hq', hqm', hξq', h', d', hh', hd', hs'⟩ :=
    exists_isPrime_height_add_trdeg_residueField_eq hB hD hA hAf (hB.trans hRA hξ') n hn ρ' hρ'
  have hle : q' ≤ q := by
    intro a ha
    rw [hqm]; rw [hqm'] at ha
    have h1 : (a : K) ∈ closureIdeal ξ' R := ⟨hAR a.2, fun _ => ⟨hRξ' (hAR a.2), ha⟩⟩
    exact ((hcl h1).2 hRξ).2
  rw [hd, hd'] at htr
  have hdd : d = d' := by
    have : c + d = c + d' := by exact_mod_cast htr
    omega
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have heq : q' = q := Ideal.eq_of_le_of_height_le (I := q') (h := hle)
    (h_height := by rw [hh, hh']; exact_mod_cast (by omega : h ≤ h'))
  rw [hξq, hξq', heq]

end Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
