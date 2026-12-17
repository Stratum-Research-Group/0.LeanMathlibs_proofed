import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalChart
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleOfRangeEq
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def toConstantsSubalgebra (R : Subalgebra g.vE.integer K) (h : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R) : Subalgebra g.Eb K :=
  { R.toSubsemiring with algebraMap_mem' := h }

theorem nonUnits_toConstantsSubalgebra {R : Subalgebra g.vE.integer K} {h : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R} :
    Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R h) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := rfl

theorem spanIn_toConstantsSubalgebra {R : Subalgebra g.vE.integer K} {h : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R} (S : Set K) :
    Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R h) S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R h) S := hx
    clear hx
    show x ∈ Submodule.span R S
    induction hx' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, r.2⟩ : R) hx
  · intro x hx
    have hx' : x ∈ Submodule.span R S := hx
    clear hx
    show x ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R h) S
    induction hx' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, r.2⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R h) hx

theorem toConstantsSubalgebra_mem_spec {A R : Subalgebra g.vE.integer K} {hA : ∀ c : g.Eb, algebraMap g.Eb K c ∈ A} {hR : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R}
    (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R hR ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra A hA) := by
  obtain ⟨h1, h2, h3⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).spec_iff.1 h
  exact (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties g.Eb).spec_iff.2 ⟨h1, h2, h3⟩

theorem isIntegral_of_subset_carrier {R₁ R₂ F : Type*} [CommRing R₁] [CommRing R₂] [CommRing F] [Algebra R₁ F] [Algebra R₂ F]
    (S₁ : Subalgebra R₁ F) (S₂ : Subalgebra R₂ F) (h : ∀ x, x ∈ S₁ → x ∈ S₂) {x : F} (hx : IsIntegral S₁ x) : IsIntegral S₂ x := by
  let f : S₁ →+* S₂ :=
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem isAffineChart_toConstantsSubalgebra {A : Subalgebra g.vE.integer K} {hA : ∀ c : g.Eb, algebraMap g.Eb K c ∈ A} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) :
    Desingularization.LogRegularModels.IsAffineChart (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra A hA) := by
  obtain ⟨⟨T, hT⟩, hfr, hn⟩ := h
  refine ⟨⟨T, ?_⟩, hfr, fun x hx => hn x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_of_subset_carrier _ _ (fun _ h => h) hx)⟩
  apply le_antisymm
  · refine Algebra.adjoin_le fun x hx => ?_
    show x ∈ A
    rw [← hT]; exact Algebra.subset_adjoin hx
  · intro x hx
    have hx' : x ∈ Algebra.adjoin g.vE.integer (T : Set K) := by rw [hT]; exact hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r => exact Subalgebra.algebraMap_mem _ (r : g.Eb)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
