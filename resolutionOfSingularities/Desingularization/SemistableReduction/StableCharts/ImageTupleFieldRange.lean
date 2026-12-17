import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.TorusLocalMonomialization
import Desingularization.SemistableReduction.StableCharts.StandingHypotheses
import Desingularization.SemistableReduction.StableCharts.ExtraVariablesGaussTuple
import Desingularization.SemistableReduction.StableCharts.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ProductChartPushforward
namespace EmbeddingFieldRange

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem le_adjoinTuple_parameter (Y : PushedEmbedding X) : K₀ ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem tuple_mem_adjoinTuple_parameter (Y : PushedEmbedding X) (i : Fin j) : T i ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] :=
  (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self K₀ T i)

theorem parameter_mem_adjoinTuple_parameter (Y : PushedEmbedding X) : Y.u ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self _ ![Y.u] 0

noncomputable abbrev imageBaseField (Y : PushedEmbedding X) : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
  (Y.Q.comp (IntermediateField.inclusion (le_adjoinTuple_parameter Y))).fieldRange

noncomputable def imageTuple (Y : PushedEmbedding X) : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => Y.Q ⟨T i, tuple_mem_adjoinTuple_parameter Y i⟩

noncomputable def imageTupleSnocUnit (Y : PushedEmbedding X) : Fin (j + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ := Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (imageTuple Y) Y.u

@[simp] theorem imageTupleSnocUnit_last (Y : PushedEmbedding X) : imageTupleSnocUnit Y (Fin.last j) = Y.u := by simp [imageTupleSnocUnit]
@[simp] theorem imageTupleSnocUnit_castSucc (Y : PushedEmbedding X) (i : Fin j) : imageTupleSnocUnit Y i.castSucc = imageTuple Y i := by simp [imageTupleSnocUnit]

theorem adjoinTuple_imageTupleSnocUnit_eq_fieldRange (Y : PushedEmbedding X) : adjoinTuple (imageBaseField Y) (imageTupleSnocUnit Y) = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [imageTupleSnocUnit_last]; exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, parameter_mem_adjoinTuple_parameter Y⟩, Y.Q_u _ rfl⟩
      · rw [imageTupleSnocUnit_castSucc]; exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have hadj : ∀ i, imageTupleSnocUnit Y i ∈ adjoinTuple (imageBaseField Y) (imageTupleSnocUnit Y) := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self _ _
    have hLe : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := le_sup_left
    refine _root_.Desingularization.SemistableReduction.FormalFlows.FieldRangeMonomialization.apply_mem_of_mem_sup_adjoin Y.Q _ (adjoinTuple K₀ T) (Set.range ![Y.u]) le_rfl (fun g hg => ?_)
      (fun g hg => ?_) f f.2
    · refine _root_.Desingularization.SemistableReduction.FormalFlows.FieldRangeMonomialization.apply_mem_of_mem_sup_adjoin Y.Q _ K₀ (Set.range T) (le_trans le_rfl hLe) (fun g' hg' => ?_)
        (fun g' hg' => ?_) g hg
      · refine (le_sup_left : imageBaseField Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨g', hg'⟩, ?_⟩)
        show Y.Q _ = Y.Q _; congr 1
      · obtain ⟨i, hi⟩ := hg'
        have : Y.Q g' = imageTuple Y i := by
          show Y.Q _ = Y.Q _
          congr 1; exact Subtype.ext hi.symm
        rw [this, ← imageTupleSnocUnit_castSucc]; exact hadj _
    · obtain ⟨i, hi⟩ := hg
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      rw [Y.Q_u g hi.symm, ← imageTupleSnocUnit_last Y]; exact hadj _

def castField {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {L L' : IntermediateField k Ω}
    (h : L = L') {M : ℕ} {b : Fin M → Ω} (Φ : IsometricFamily L b) : IsometricFamily L' b where
  g := Φ.g
  iso := Φ.iso
  apply_param := Φ.apply_param
  hens_eq := by cases h; exact Φ.hens_eq

theorem hasLocalMonomialization_fieldRange_embedding [Desingularization.PerfectBaseField k] [IsAlgClosed κ] [Fact p.Prime] [CharP k p] (Y : PushedEmbedding X) (H : StandingHypotheses K₀ T a FF ℓA X Y)
    (htor : ∀ i, ∃ Φ₁ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c), Φ₁.IsTorus (imageBaseField Y) (imageTuple Y) i ∧ Φ₁.g Y.u = Y.u)
    (hτ : ∃ τ, IsTorusOfUnit Y τ) : HasLocalMonomialization (normValuation _) Y.Q.fieldRange := by
  obtain ⟨hBig, hC⟩ := EquivariantActions.largeAndComplete k κ p H.inf
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := by
    intro c hc
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  have hg1 : IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y H.ga
  have heq := adjoinTuple_imageTupleSnocUnit_eq_fieldRange Y
  rw [← heq]
  have hess : Algebra.EssFiniteType k (imageBaseField Y) := by
    have := H.ess
    let Q' := Y.Q.comp (IntermediateField.inclusion (le_adjoinTuple_parameter Y))
    exact Algebra.EssFiniteType.of_surjective (Q'.codRestrict (imageBaseField Y).toSubalgebra fun x => ⟨x, rfl⟩)
      (fun ⟨z, hz⟩ => by obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)
  have hu0 : Y.u ≠ 0 := by
    have h1 := Y.gauss.1 (Fin.castAdd _ 0)
    simp only [Fin.append_left, Matrix.cons_val_zero] at h1
    intro h0
    rw [h0, map_zero] at h1
    exact Y.ru_pos.ne h1
  have hne : ∀ i, imageTupleSnocUnit Y i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [imageTupleSnocUnit_last]; exact hu0
    · rw [imageTupleSnocUnit_castSucc]
      refine (map_ne_zero Y.Q).2 fun h0 => H.ai.ne_zero i ?_
      have := congrArg Subtype.val h0
      simpa using this
  refine _root_.Desingularization.SemistableReduction.FormalFlows.FieldRangeMonomialization.hasLocalMonomialization_adjoinTuple_of_isTorus hw (imageBaseField Y) (imageTupleSnocUnit Y) (Fin.append a Y.c) hess hne (heq ▸ hg1) ?_
    (H.elu (Y.Q.comp (IntermediateField.inclusion (le_adjoinTuple_parameter Y))))
  intro i
  refine Fin.lastCases ?_ (fun i₀ => ?_) i
  · obtain ⟨τ, ⟨hfix, l, hl⟩, -⟩ := hτ
    refine ⟨castField heq.symm τ, l, fun f hf => ?_, fun i' => ?_⟩
    · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      exact hfix _ ((le_sup_left : K₀ ≤ adjoinTuple K₀ T) x.2)
    · refine Fin.lastCases ?_ (fun i'' => ?_) i'
      · rw [if_pos rfl, imageTupleSnocUnit_last]; exact hl
      · rw [if_neg (Fin.castSucc_ne_last i''), imageTupleSnocUnit_castSucc]
        exact hfix _ (Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self K₀ T i'')
  · obtain ⟨Φ, ⟨l, hK, hT⟩, hu⟩ := htor i₀
    refine ⟨castField heq.symm Φ, l, hK, fun i' => ?_⟩
    refine Fin.lastCases ?_ (fun i'' => ?_) i'
    · rw [if_neg (Fin.castSucc_ne_last i₀).symm, imageTupleSnocUnit_last]; exact hu
    · simp only [imageTupleSnocUnit_castSucc, Fin.castSucc_inj]
      exact hT i''

end
end EmbeddingFieldRange
end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
