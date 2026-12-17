import Desingularization.SemistableReduction.LogChartAlgebra.SncOfRegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LeadingMonomialPresentation
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity IsLocalRing MvPolynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem nonUnits_eq_span_of_generators (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (R : Subalgebra k K) (hLoc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {r c : ℕ} (e : Fin r → Kˣ) (y : Fin c → K)
    (he : ∀ i, (e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hy : ∀ j, y j ∈ _root_.Desingularization.LogRegularModels.nonUnits R)
    (hspan : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (e i : K)) ∪ Set.range y)) :
    _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.nonnegOrthant r, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y) := by
  have heR : ∀ i, (e i : K) ∈ R := fun i => (he i).1
  rw [hspan]
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · show _ ∈ ((Submodule.span R _ : Submodule R K) : Set K)
      apply Submodule.subset_span
      left
      refine ⟨Pi.single i 1, ?_, ?_, (laurentMonomial_single e i).symm⟩
      · intro l
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
      · intro h
        simpa using congrFun h i
    · show _ ∈ ((Submodule.span R _ : Submodule R K) : Set K)
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  · apply spanIn_subset_of_subset_spanIn
    rintro x (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
    · have ha' : ∀ i, 0 ≤ a i := ha
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra h
        exact ha0 (funext fun i => by
          by_contra hi
          exact h ⟨i, hi⟩)
      set b : Fin r → ℤ := a - Pi.single j 1 with hbdef
      have hbnn : ∀ i, 0 ≤ b i := by
        intro i
        by_cases hi : i = j
        · subst hi
          have := ha' i
          simp only [hbdef, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [hbdef, hi, ha' i]
      have hab : a = b + Pi.single j 1 := by simp [hbdef]
      have hbR : laurentMonomial e b ∈ R := laurentMonomial_mem_of_nonneg R e heR b hbnn
      have hmon : ((∏ i, e i ^ a i : Kˣ) : K) = laurentMonomial e b * (e j : K) := by
        change laurentMonomial e a = _
        rw [hab, laurentMonomial_add, laurentMonomial_single]
      rw [hmon]
      show _ ∈ ((Submodule.span R _ : Submodule R K) : Set K)
      have hmem : ((e j : Kˣ) : K) ∈ Submodule.span R (Set.range (fun i => (e i : K)) ∪ Set.range y) :=
        Submodule.subset_span (Or.inl ⟨j, rfl⟩)
      exact Submodule.smul_mem _ (⟨_, hbR⟩ : R) hmem
    · show _ ∈ ((Submodule.span R _ : Submodule R K) : Set K)
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

theorem exists_residue_basis_presentation [PerfectField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hP : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormulaAtPoint k) (R : Subalgebra k K) (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (m : ℕ)
    (hdim : ringKrullDim R = m) :
    ∃ (d : ℕ) (W : Fin d → K), _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W ∧
      (∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k,
        MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ _root_.Desingularization.LogRegularModels.nonUnits R ∧
        _root_.Desingularization.LogRegularModels.IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))) ∧
      Algebra.trdeg k K = ((m + d : ℕ) : Cardinal) := by
  obtain ⟨hLoc, -, -, -, -, -, hEss⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint hR
  haveI : IsLocalRing R := hB.loc_iff.1 hLoc
  haveI : Algebra.EssFiniteType k R := hEss
  obtain ⟨d, W, hd, hW, hsep⟩ := exists_residue_transcendenceBasis_lift R
  have hfin : Algebra.trdeg k K < Cardinal.aleph0 := by
    obtain ⟨A, ⟨hAfg, hAfrac, -⟩, -⟩ := hR
    obtain ⟨t, rfl⟩ := hAfg
    haveI : IsFractionRing (Algebra.adjoin k (t : Set K)) K :=
      IsFractionRing.of_field _ K (fun z => by
        obtain ⟨a, ha, b, hb, -, rfl⟩ := hAfrac z
        exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
    haveI : Algebra.IsAlgebraic (Algebra.adjoin k (t : Set K)) K :=
      IsLocalization.isAlgebraic K (nonZeroDivisors (Algebra.adjoin k (t : Set K)))
    exact lt_of_le_of_lt (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (t : Set K))
      (Cardinal.lt_aleph0_of_finite _)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hfin
  obtain ⟨h, d', hh, hd', hsum⟩ := hP K R n hR hn
  have hhm : h = m := by
    have : (h : WithBot ℕ∞) = m := hh.symm.trans hdim
    exact_mod_cast this
  have hdd : d' = d := by
    have : (d' : Cardinal) = d := hd'.symm.trans hd
    exact_mod_cast this
  refine ⟨d, W, hW, hsep, ?_⟩
  rw [hn]
  congr 1
  omega

end Desingularization.WeakFactorization.LeadingMonomialPresentation
