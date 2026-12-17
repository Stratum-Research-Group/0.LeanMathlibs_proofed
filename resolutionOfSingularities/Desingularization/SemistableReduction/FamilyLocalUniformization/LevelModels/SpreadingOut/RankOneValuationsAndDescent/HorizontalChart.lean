import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GradedModelChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def coordinateSubalgebra (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] {c d : ℕ} (y : Fin c → K) (W : Fin d → K) : Subalgebra g.vE.integer K :=
  Algebra.adjoin g.vE.integer (Set.range (algebraMap g.Eb K) ∪ Set.range y ∪ Set.range W)

structure IsHorizontalChart (B : Subalgebra g.vE.integer K) (c d : ℕ) (y : Fin c → K) (W : Fin d → K) : Prop where
  ch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart B
  le : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g y W ≤ B
  et : (Subalgebra.inclusion le).toRingHom.Etale
  ind : LinearIndependent g.Eb (fun μ : (Fin c ⊕ Fin d) →₀ ℕ => μ.prod fun i n => Sum.elim y W i ^ n)

theorem numVertices_eq_zero_of_isUnitIn_uniformizer {R : Subalgebra g.vE.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR)
    (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) : C.m = 0 := by
  by_contra hm
  have hpos : 0 < C.m := Nat.pos_of_ne_zero hm
  have hmem : algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
    rw [C.maxl]
    refine Submodule.subset_span (Or.inl ⟨(g.π, 0), ?_, g.π_ne, ?_, ?_⟩)
    · intro s
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one]
      exact g.π_lt.le
    · intro h
      have h1 := h ⟨0, hpos⟩
      simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at h1
      have h2 : 1 < (g.vE g.π)⁻¹ := (one_lt_inv₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff g.vE).2 g.π_ne))).2 g.π_lt
      exact absurd h1 (not_le.2 h2)
    · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
  exact hmem.2 hU

theorem isHorizontalChart_of_isLogChart {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {B R : Subalgebra g.vE.integer K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (π R)) (hm : C.m = 0)
    {a₀ : g.Eb × (Fin C.r → ℤ)} (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π B C.e C.monoid C.y C.W a₀) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart B C.c C.d C.y C.W := by
  have hr : C.r = 0 := (C.hor hm).1
  haveI : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
  haveI : IsEmpty (Fin C.m) := by rw [hm]; infer_instance
  obtain ⟨hch, -, ⟨hle, het⟩, hind, -⟩ := h
  have hterm : ∀ q : g.Eb × (Fin C.r → ℤ), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q = algebraMap g.Eb K q.1 := by
    intro q; simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
  have hP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := g.vE) C.e C.monoid C.y C.W = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g C.y C.W := by
    unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra
    congr 3
    ext f
    constructor
    · rintro ⟨q, -, rfl⟩
      exact ⟨q.1, (hterm q).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a, 0), fun s => isEmptyElim s, (hterm (a, 0)).symm⟩
  have key : ∀ (P P' : Subalgebra g.vE.integer K) (_ : P = P') (h : P ≤ B), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion P B h →
      ∃ h' : P' ≤ B, (Subalgebra.inclusion h').toRingHom.Etale := by
    rintro P _ rfl h he
    exact ⟨h, he⟩
  obtain ⟨hle', het'⟩ := key _ _ hP hle het
  refine ⟨hch, hle', het', ?_⟩
  have hinj : Function.Injective (fun μ : (Fin C.c ⊕ Fin C.d) →₀ ℕ => ((0 : Fin C.r → ℤ), μ)) :=
    fun a b hab => (Prod.mk.inj hab).2
  have h2 := hind.comp _ hinj
  convert h2 using 1
  funext μ
  simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]

theorem exists_isHorizontalChart_away_of_isUnitIn_uniformizer (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE) {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {A R : Subalgebra g.vE.integer K}
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (hπ : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, π R' = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R')
    (hgood : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates π R) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) :
    ∃ s ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R s ∧ ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s) c d y W := by
  obtain ⟨C⟩ := hgood
  obtain ⟨s, hs, hUs, a₀, hlc⟩ := hGC K π A R hA hR
    ⟨{algebraMap g.Eb K g.π}, Set.finite_singleton _,
      Set.singleton_subset_iff.2 (A.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)), fun R' hR' => hπ R' hR'⟩ C
  exact ⟨s, hs, hUs, C.c, C.d, C.y, C.W, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isHorizontalChart_of_isLogChart C (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.numVertices_eq_zero_of_isUnitIn_uniformizer C hU) hlc⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
