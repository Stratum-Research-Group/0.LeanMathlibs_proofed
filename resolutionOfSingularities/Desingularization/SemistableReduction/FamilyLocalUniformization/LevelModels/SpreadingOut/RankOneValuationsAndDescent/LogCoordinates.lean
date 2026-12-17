import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TaylorStableIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelFormGood
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def logCoordWithUniformizer {R : Subalgebra g.vE.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R) :=
  { C with
    bdry := ⟨g.π, g.π_ne, g.π_lt, by
      ext f
      constructor
      · rintro ⟨hf, n, hn⟩
        refine ⟨hf, n, ?_⟩
        have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K g.π} := by
          show ((Submodule.span R ((Submodule.span R {algebraMap g.Eb K g.π} : Submodule R K) : Set K) : Submodule R K) : Set K) = _
          rw [Submodule.span_eq]; rfl
        rw [← h1]; exact hn
      · rintro ⟨hf, n, hn⟩
        exact ⟨hf, n, Submodule.subset_span hn⟩⟩ }

noncomputable def verticalLevelLogCoord (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (ys : Fin C.c → L.formField) (hys : ∀ i, L.incl (ys i) = C.y i)
    (Ws : Fin C.d → L.formField) (hWs : ∀ i, L.incl (Ws i) = C.W i) (tt : Fin C.m → Fin C.r → ℤ)
    (htt : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ tt s i) : Desingularization.LogRegularModels.LogCoordinates (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) where
  r := C.r + 1
  c := C.c
  d := C.d
  e := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he
  Q := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid tt
  y := ys
  W := Ws
  fg := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoidFG _ _ tt
  sat := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_of_nsmul_mem tt
  gen := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closure_levelMonoid_eq_top tt
  maxl := Set.Subset.antisymm
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.maximalIdealLevelGenerated_of_levelSpanDescends Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSpanDescends p kk g K L R C he ys hys (fun i => ⟨Ws i, hWs i⟩) tt htt hF hV hP)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_subset_nonUnits L R ⟨_, C.maxl.symm⟩ _ (by
      rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_levelCoordinates_zpow_mem_nonUnits L R hV C he tt htt a ha ha0
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.freeParameters_lift_mem_nonUnits L R C ys hys i))
  res := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isResidueTranscendenceBasis_comapSubalgebra L R hV ⟨_, C.maxl.symm⟩ C.W Ws hWs C.res
  sep := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_aeval_mem_nonUnits_isUnitIn_pderiv L R hV ⟨_, C.maxl.symm⟩ C.W Ws hWs (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_isResidueTranscendenceBasis R C.W C.res) C.sep
  dim := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdegLevelEqSucc p kk g K L hF, C.dim]; push_cast; ring
  bdry := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_radical_uniformizerIdeal_eq_radical_monomial L R C.e he tt
end

def LevelTaylorMapRestrictsTaylorMap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (ys : Fin C.c → L.formField) (hys : ∀ i, L.incl (ys i) = C.y i)
    (Ws : Fin C.d → L.formField) (hWs : ∀ i, L.incl (Ws i) = C.W i) (tt : Fin C.m → Fin C.r → ℤ)
    (htt : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ tt s i),
    Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra R) →
    ∀ (τ : K →ₐ[g.Eb] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K)
      (τf : L.formField →ₐ[kk] MvPowerSeries (Fin (C.r + 1) ⊕ Fin C.c ⊕ Fin C.d) L.formField),
      (∀ f, MvPowerSeries.constantCoeff (τ f) = f) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsLogTranslation C 1 τ →
      (∀ f, MvPowerSeries.constantCoeff (τf f) = f) →
      Desingularization.SemistableReduction.BallPresentations.IsLogTranslation (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelLogCoord p L R C hF hV hP he ys hys Ws hWs tt htt) 1 τf →
      ∀ (x : L.formField) (N : (Fin (C.r + 1) ⊕ Fin C.c ⊕ Fin C.d) →₀ ℕ), N (Sum.inl (Fin.last C.r)) = 0 →
        ∃ N' : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) →₀ ℕ,
          L.incl (MvPowerSeries.coeff N (τf x)) = MvPowerSeries.coeff N' (τ (L.incl x))

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
