import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.ResidueReduction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelMonoidFG
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelFormCondition
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem numVertices_ne_zero_of_isVertical (R : Subalgebra g.vE.integer K) {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : C.m ≠ 0 := by
  intro h
  obtain ⟨_, hk⟩ := C.hor h
  apply hV.2
  refine ⟨hV.1, fun h0 => g.π_ne ((algebraMap g.Eb K).injective (by rw [h0, map_zero])), ?_⟩
  rw [← map_inv₀]; exact hk _

theorem embedding_prod_levelCoordinates_zpow (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl)
    (a : Fin (r + 1) → ℤ) :
    L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ a i : L.formFieldˣ) : L.formField) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (L.ϖ ^ a (Fin.last r), fun i => a (Fin.castSucc i)) := by
  rw [Units.coe_prod, map_prod, Fin.prod_univ_castSucc]
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_castSucc, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_last, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_algebraMap_carrier_uniformizer]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
  rw [Units.coe_prod]
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
  ring

theorem prod_levelCoordinates_zpow_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ : Fin C.m → Fin C.r → ℤ)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin (C.r + 1) → ℤ) (ha : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) (ha0 : a ≠ 0) :
    ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField) ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_of_embedding_mem_nonunitsIn
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow, C.maxl]
  refine Submodule.subset_span (Or.inl ⟨_, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_polytopeMonoid_iff_mem_levelMonoid L.toDiscretelyValuedSubfield C.t τ hτ a).mpr ha, zpow_ne_zero _ L.ne, ?_, rfl⟩)
  intro hin
  apply ha0
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_zero_of_mem_levelMonoid_of_neg_mem L.toDiscretelyValuedSubfield C.t τ hτ C.sharp ⟨0, Nat.pos_of_ne_zero (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.numVertices_ne_zero_of_isVertical R C hV)⟩ a ha ?_
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_polytopeMonoid_iff_mem_levelMonoid L.toDiscretelyValuedSubfield C.t τ hτ]
  have e : ((L.ϖ ^ a (Fin.last C.r))⁻¹, -(fun i => a (Fin.castSucc i))) =
      (L.ϖ ^ (-a) (Fin.last C.r), fun i : Fin C.r => (-a) (Fin.castSucc i)) := by
    simp only [Pi.neg_apply, zpow_neg]; rfl
  rw [← e]; exact hin

theorem freeParameters_lift_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (ys : Fin C.c → L.formField) (hys : ∀ i, L.incl (ys i) = C.y i) (i : Fin C.c) :
    ys i ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_of_embedding_mem_nonunitsIn
  rw [hys, C.maxl]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

theorem spanIn_subset_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (S : Set L.formField) (hS : S ⊆ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R)) :
    Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) S ⊆ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  obtain ⟨M, hM⟩ := hI
  have mem : ∀ x, x ∈ M ↔ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := fun x => by rw [← hM]; rfl
  let N : Submodule (L.comapSubalgebra R) L.formField :=
    { carrier := {y | L.incl y ∈ M}
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_add] at *; exact M.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact M.zero_mem
      smul_mem' := fun c y hy => by
        simp only [Set.mem_ofPred_eq] at *
        have := M.smul_mem (⟨L.incl c, c.2⟩ : R) hy
        rw [Subalgebra.smul_def, smul_eq_mul] at this
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
        simpa using this }
  have hSN : S ⊆ N := fun y hy => (mem _).mpr ⟨(hS hy).1, fun hu => (hS hy).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding L R hu)⟩
  intro x hx
  have hxN : x ∈ N := (Submodule.span_le.mpr hSN) hx
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_of_embedding_mem_nonunitsIn L R ((mem _).mp hxN)

end

def LevelMonoidFG : Prop := ∀ (r m : ℕ) (τ : Fin m → Fin r → ℤ), (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ).FG

def TrdegLevelEqSucc : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K),
    Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → Algebra.trdeg kk L.formField = Algebra.trdeg g.Eb K + 1

def MaximalIdealLevelGenerated : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl)
    (ys : Fin C.c → L.formField) (_ : ∀ i, L.incl (ys i) = C.y i) (_ : ∀ i, C.W i ∈ Set.range L.incl)
    (τ : Fin C.m → Fin C.r → ℤ) (_ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i),
    Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R →
    Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) ⊆ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R)
      ({f | ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, a ≠ 0 ∧ f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)} ∪ Set.range ys)

theorem levelFormGood_of_levelMonoidFG (hG : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelMonoidFG) (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegLevelEqSucc.{u}) (hM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MaximalIdealLevelGenerated.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormGood.{u} := by
  intro p _ kk _ _ _ g K _ _ L R hF hV hP hGL
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L.toDiscretelyValuedSubfield C.t ht
  choose ys hys using hy
  choose Ws hWs using hW
  have hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨_, C.maxl.symm⟩
  exact ⟨{
    r := C.r + 1, c := C.c, d := C.d
    e := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he
    Q := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ
    y := ys
    W := Ws
    fg := hG _ _ τ
    sat := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_of_nsmul_mem τ
    gen := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closure_levelMonoid_eq_top τ
    maxl := Set.Subset.antisymm (hM p kk g K L R C he ys hys (fun i => ⟨Ws i, hWs i⟩) τ hτ hF hV hP)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_subset_nonUnits L R hI _ (by
        rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
        · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_levelCoordinates_zpow_mem_nonUnits L R hV C he τ hτ a ha ha0
        · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.freeParameters_lift_mem_nonUnits L R C ys hys i))
    res := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isResidueTranscendenceBasis_comapSubalgebra L R hV hI C.W Ws hWs C.res
    sep := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_aeval_mem_nonUnits_isUnitIn_pderiv L R hV hI C.W Ws hWs (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_isResidueTranscendenceBasis R C.W C.res) C.sep
    dim := by rw [hT p kk g K L hF, C.dim]; push_cast; ring
    bdry := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_radical_uniformizerIdeal_eq_radical_monomial L R C.e he τ }⟩

section

theorem levelFormGood_of_maximalIdealLevelGenerated (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegLevelEqSucc.{u}) (hM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MaximalIdealLevelGenerated.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormGood.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormGood_of_levelMonoidFG Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoidFG hT hM

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
