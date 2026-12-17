import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_chart_pullback_eq_spanIn_piece_zero {j} (F : EquivariantBoundaryVariety k K j) (hb : ChartAxioms k) (hg : GradingProperties k) (hi : IdealSheafProperties k) {W V : PointSpace k K}
    (hov : LiesOver W F.X) (hVW : V ⊆ W) (hinv : F.G.IsCoveredByHomogeneousCharts V) {R} (hR : R ∈ V) :
    ∃ A, IsNormalAffineChart A ∧ F.G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ ∃ S : Set K, S ⊆ A ∧
      (∀ f ∈ S, f ∈ F.G.pc 0) ∧ ∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' S := by
  obtain ⟨R0, hR0X, hdom⟩ := hov R (hVW hR)
  obtain ⟨degZeroChart, hA0c, hA0i, hR0A0, hA0X, S0, hS0A0, hS0deg, hS0gen⟩ := F.πdeg0 R0 hR0X
  obtain ⟨B, hBc, hBi, hRB, hBV⟩ := hinv R hR
  have hA0R0 : degZeroChart ≤ R0 := ((hb.spec_iff).1 hR0A0).2.1
  have hA0R : degZeroChart ≤ R := hA0R0.trans hdom.1
  obtain ⟨f, hfB, hfh, hfU, hA0f⟩ := hg.spread hBi hA0i hA0c.1 hRB hA0R
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hBfc, hBfs⟩ := hb.away_chart hBc hfB hf0
  have hfih : IsHomogeneous F.G f⁻¹ := by
    obtain ⟨l, hl⟩ := hfh; exact ⟨-l, F.G.inv l f hl⟩
  have hBfi : F.G.IsHomogeneous (away B f) := by
    have := hg.adjoin (G := F.G) (S := {f⁻¹}) hBi (by intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hfih)
    simpa [away] using this
  refine ⟨away B f, hBfc, hBfi, ?_, ?_, S0, hS0A0.trans hA0f, hS0deg, ?_⟩
  · rw [hBfs]; exact ⟨hRB, hfU⟩
  · rw [hBfs]; intro R' hR'; exact hBV hR'.1
  · intro R' hR'
    obtain ⟨hR'loc, hR'of⟩ := (hb.spec_iff).1 hR'
    have hA0R' : degZeroChart ≤ R' := hA0f.trans hR'of.1
    obtain ⟨R'', ⟨hR''A0, hdom''⟩, -⟩ := hb.centre hR'loc hA0R'
    rw [hi.pull_at F.var (hA0X hR''A0) hR'loc hdom'', hS0gen R'' hR''A0]
    exact spanIn_spanIn_of_le hdom''.1 S0

theorem frameOfHomogeneousOpen_of_gradingProperties (hb : ChartAxioms k) (hv : VarietyProperties k) (hg : GradingProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k) : FrameOfHomogeneousOpen k := by
  intro K _ _ _ j F W V hW hVW hne hinv
  obtain ⟨hWv, -, hmod, hQ, -, hunit⟩ := hm.var hW
  refine ⟨{ X := V, G := F.G, π := pullback F.X F.π
            var := hv.openVar K V W hWv hVW hne
            inv := hinv
            idl := isCoherentIdeal_mono hQ.1 hVW.1
            πinv := isHomogeneousIdeal_mono hQ.2.1 hVW.1
            reg := fun R hR h1 => by
              obtain ⟨hRX, h1'⟩ := (hunit R).1 ⟨hVW.1 hR, h1⟩
              exact isLogRegular_pullback_of_one_mem F hi hRX h1'
            p := F.p
            p_prime := F.p_prime
            p_nonunit := F.p_nonunit
            pπ := fun R hR => residueChar_mem_pullback F hmod.1 (hVW.1 hR)
            πdeg0 := fun R hR => exists_chart_pullback_eq_spanIn_piece_zero F hb hg hi hmod.1 hVW.1 hinv hR }, rfl, rfl, rfl, rfl⟩

def trivialGrading (k K : Type u) [CommRing k] [Field K] [Algebra k K] : TorusGrading k K 0 where
  pc _ := ⊤
  one := Submodule.mem_top
  mul _ _ _ _ _ _ := Submodule.mem_top
  inv _ _ _ := Submodule.mem_top
  indep := by
    intro i
    have h : ∀ l : Fin 0 → ℤ, l = i := fun l => Subsingleton.elim _ _
    simp [h]
  frac x := ⟨x, Submodule.mem_iSup_of_mem 0 Submodule.mem_top, 1, Submodule.mem_iSup_of_mem 0 Submodule.mem_top,
    one_ne_zero, (div_one x).symm⟩

theorem trivialGrading_isHomogeneous (A : Subalgebra k K) : (trivialGrading k K).IsHomogeneous A := by
  intro x hx
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨Submodule.mem_top, hx⟩)

theorem frameOfOpenTrivialGrading_of_modelProperties (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k) : FrameOfOpenTrivialGrading k := by
  intro K _ _ _ j F W V hW hVW hne
  obtain ⟨hWv, -, hmod, hQ, -, hunit⟩ := hm.var hW
  have hidl : IsCoherentIdeal V (pullback F.X F.π) := isCoherentIdeal_mono hQ.1 hVW.1
  refine ⟨{ X := V, G := trivialGrading k K, π := pullback F.X F.π
            var := hv.openVar K V W hWv hVW hne
            inv := fun R hR => by
              obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
              exact ⟨A, hA, trivialGrading_isHomogeneous A, hRA, hAV⟩
            idl := hidl
            πinv := fun A hA _ hAV => by
              obtain ⟨S, -, hSA, -, hgen⟩ := hidl A hA hAV
              exact ⟨S, hSA, fun f _ => ⟨0, Submodule.mem_top⟩, hgen⟩
            reg := fun R hR h1 => by
              obtain ⟨hRX, h1'⟩ := (hunit R).1 ⟨hVW.1 hR, h1⟩
              exact isLogRegular_pullback_of_one_mem F hi hRX h1'
            p := F.p
            p_prime := F.p_prime
            p_nonunit := F.p_nonunit
            pπ := fun R hR => residueChar_mem_pullback F hmod.1 (hVW.1 hR)
            πdeg0 := fun R hR => by
              obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
              obtain ⟨S, -, hSA, -, hgen⟩ := hidl A hA hAV
              exact ⟨A, hA, trivialGrading_isHomogeneous A, hRA, hAV, S, hSA, fun f _ => Submodule.mem_top, hgen⟩ },
    rfl, rfl, rfl, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame
