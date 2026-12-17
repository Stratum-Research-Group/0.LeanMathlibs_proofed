import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ClosedSubfieldHenselianFunction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppend
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem embedding_mem_of_isClosed (hT : HenselianIsRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) (E : Subfield Ω) (hE : IsClosed (E : Set Ω)) (hKE : ∀ f ∈ K, f ∈ E)
    (huE : Y.u ∈ E) (hsE : ∀ i, Y.s' i / Y.u ∈ E) (f : adjoinParams K ![Y.u]) : Y.Q f ∈ E := by
  classical
  let L := adjoinParams K ![Y.u]
  let S : Subfield L := E.comap (Y.Q : L →+* Ω)
  let T : Subfield Ω := S.map (L.val : L →+* Ω)
  have hk : ∀ x : k, algebraMap k Ω x ∈ T := fun x => by
    refine ⟨algebraMap k L x, ?_, rfl⟩
    show Y.Q (algebraMap k L x) ∈ E
    rw [AlgHom.commutes]
    exact hKE _ (K.algebraMap_mem x)
  let T' : IntermediateField k Ω :=
    { carrier := T, mul_mem' := fun ha hb => T.mul_mem ha hb, one_mem' := T.one_mem,
      add_mem' := fun ha hb => T.add_mem ha hb, zero_mem' := T.zero_mem,
      algebraMap_mem' := hk, inv_mem' := fun _ hx => T.inv_mem hx }
  have hBaseLeImage : K ≤ T' := by
    intro z hz
    obtain ⟨B, hB, hR⟩ := X.C₃.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 z).1 hz
    have hBK : ∀ y ∈ B, y ∈ K := fun y hy => (hB.2.2 y).2 ⟨y, hy, 1, B.one_mem, by simp⟩
    have hBR : ∀ y ∈ B, y ∈ X.C₃.R := fun y hy => by
      have : y ∈ localizationAtCenter (normValuation Ω) B := ⟨y, hy, 1, B.one_mem, by simp, by simp⟩
      rw [← hR] at this; exact this
    have hQ : ∀ y (hy : y ∈ B), Y.Q (IntermediateField.inclusion le_sup_left ⟨y, hBK y hy⟩) ∈ E := by
      intro y hy
      exact embedding_mem_of_mem_thirdChart_of_isClosed hT Y E hE hKE hsE ⟨⟨y, hBK y hy⟩, hBR y hy⟩ _ rfl
    have hzL : g / h ∈ L := (le_sup_left : K ≤ L) hz
    refine ⟨⟨g / h, hzL⟩, ?_, rfl⟩
    show Y.Q ⟨g / h, hzL⟩ ∈ E
    have e : (⟨g / h, hzL⟩ : L) = IntermediateField.inclusion le_sup_left ⟨g, hBK g hg⟩ /
        IntermediateField.inclusion le_sup_left ⟨h, hBK h hh⟩ := Subtype.ext (by simp)
    rw [e, map_div₀]
    exact E.div_mem (hQ g hg) (hQ h hh)
  have huT : adjoin k (Set.range ![Y.u]) ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hu : Y.u ∈ L := (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ L) (subset_adjoin k _ ⟨0, rfl⟩)
    refine ⟨⟨Y.u, hu⟩, ?_, rfl⟩
    show Y.Q ⟨Y.u, hu⟩ ∈ E
    rw [Y.Q_u _ rfl]; exact huE
  have hAdjoinLe : L ≤ T' := sup_le hBaseLeImage huT
  obtain ⟨g, hg, hgf⟩ := hAdjoinLe f.2
  have : g = f := Subtype.ext hgf
  rw [← this]; exact hg

theorem append_one_one {m e : ℕ} : Fin.append (1 : Fin m → ℝ≥0) (1 : Fin e → ℝ≥0) = 1 := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem isGaussTuple_adjoinParams_gaussVariable_shiftParams (Y : PushedEmbedding X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) :
    IsGaussTuple (normValuation Ω) (adjoinParams K (Fin.append ![Y.u] Y.s')).val (Fin.append a Y.c) 1 := by
  have h3 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append (Fin.append ![Y.u] Y.s') Y.c)
      (Fin.append (Fin.append ![Y.ru] 1) 1) := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.cast_injective (Nat.add_assoc 1 X.e X.e))
    rw [Fin.append_assoc, Fin.append_assoc, append_one_one]
    exact this
  have h4 := isGaussTuple_sup_adjoin_of_append h3
  have h5 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
    have := isGaussTuple_comp_of_injective h3 (Fin.castAdd_injective _ X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  have h6 := isGaussTuple_swap hga h5
  have e : adjoinParams K a ⊔ adjoin k (range (Fin.append ![Y.u] Y.s')) =
      adjoinParams K (Fin.append ![Y.u] Y.s') ⊔ adjoin k (range a) := sup_right_comm _ _ _
  rw [e] at h4
  have h8 := isGaussTuple_append h6 h4
  rwa [append_one_one] at h8

theorem isGaussTuple_fieldRange_embedding (hT : HenselianIsRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) :
    IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := by
  let W := adjoinParams K (Fin.append ![Y.u] Y.s')
  have hW := isGaussTuple_adjoinParams_gaussVariable_shiftParams Y hga
  let E := W.toSubfield.topologicalClosure
  have hWE : ∀ z ∈ W, z ∈ E := fun z hz => Subfield.le_topologicalClosure _ hz
  have hu : Y.u ∈ W := (le_sup_right : adjoin k _ ≤ W) (subset_adjoin k _ ⟨Fin.castAdd X.e 0, by simp⟩)
  have hs : ∀ i, Y.s' i ∈ W := fun i =>
    (le_sup_right : adjoin k _ ≤ W) (subset_adjoin k _ ⟨Fin.natAdd 1 i, by simp⟩)
  have hmem : ∀ f, Y.Q f ∈ E := embedding_mem_of_isClosed hT Y E (Subfield.isClosed_topologicalClosure _)
    (fun f hf => hWE _ ((le_sup_left : K ≤ W) hf)) (hWE _ hu) (fun i => E.div_mem (hWE _ (hs i)) (hWE _ hu))
  refine isGaussTuple_of_dense hW fun z hz ε hε => ?_
  obtain ⟨f, rfl⟩ := hz
  obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.1 (hmem f) ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm] at hd⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
