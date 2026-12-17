import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.TorusActionMonomialization
import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
import Desingularization.LogResolution.StableChartRefinement.FamilyParamsGaussTuple
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.MovedGround.TorusActionGaussTuple
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.StableChartRefinement.TorusInvariantField
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.StableChartRefinement.PushedEmbedding
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies
namespace ImageGenerators

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem le_adjoinTuple_adjoinTuple (Y : PushedValuation X) : K₀ ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem apply_mem_adjoinTuple_adjoinTuple (Y : PushedValuation X) (i : Fin j) : T i ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] :=
  (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range K₀ T i)

theorem gaussVariable_mem_adjoinTuple_adjoinTuple (Y : PushedValuation X) : Y.u ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range _ ![Y.u] 0

noncomputable abbrev baseFieldImage (Y : PushedValuation X) : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
  (Y.Q.comp (IntermediateField.inclusion (le_adjoinTuple_adjoinTuple Y))).fieldRange

noncomputable def imageGenerators (Y : PushedValuation X) : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => Y.Q ⟨T i, apply_mem_adjoinTuple_adjoinTuple Y i⟩

noncomputable def imageGeneratorsSnocParameter (Y : PushedValuation X) : Fin (j + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ := Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (imageGenerators Y) Y.u

@[simp] theorem imageGeneratorsSnocParameter_last (Y : PushedValuation X) : imageGeneratorsSnocParameter Y (Fin.last j) = Y.u := by simp [imageGeneratorsSnocParameter]
@[simp] theorem imageGeneratorsSnocParameter_castSucc (Y : PushedValuation X) (i : Fin j) : imageGeneratorsSnocParameter Y i.castSucc = imageGenerators Y i := by simp [imageGeneratorsSnocParameter]

theorem adjoinTuple_baseFieldImage_eq_fieldRange (Y : PushedValuation X) : adjoinTuple (baseFieldImage Y) (imageGeneratorsSnocParameter Y) = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [imageGeneratorsSnocParameter_last]; exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, gaussVariable_mem_adjoinTuple_adjoinTuple Y⟩, Y.Q_u _ rfl⟩
      · rw [imageGeneratorsSnocParameter_castSucc]; exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have hadj : ∀ i, imageGeneratorsSnocParameter Y i ∈ adjoinTuple (baseFieldImage Y) (imageGeneratorsSnocParameter Y) := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range _ _
    have hLe : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := le_sup_left
    refine _root_.Desingularization.LogResolution.PushedBall.TorusLocalMonomialization.map_mem_of_mem_sup_adjoin Y.Q _ (adjoinTuple K₀ T) (Set.range ![Y.u]) le_rfl (fun g hg => ?_)
      (fun g hg => ?_) f f.2
    · refine _root_.Desingularization.LogResolution.PushedBall.TorusLocalMonomialization.map_mem_of_mem_sup_adjoin Y.Q _ K₀ (Set.range T) (le_trans le_rfl hLe) (fun g' hg' => ?_)
        (fun g' hg' => ?_) g hg
      · refine (le_sup_left : baseFieldImage Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨g', hg'⟩, ?_⟩)
        show Y.Q _ = Y.Q _; congr 1
      · obtain ⟨i, hi⟩ := hg'
        have : Y.Q g' = imageGenerators Y i := by
          show Y.Q _ = Y.Q _
          congr 1; exact Subtype.ext hi.symm
        rw [this, ← imageGeneratorsSnocParameter_castSucc]; exact hadj _
    · obtain ⟨i, hi⟩ := hg
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      rw [Y.Q_u g hi.symm, ← imageGeneratorsSnocParameter_last Y]; exact hadj _

def castOfFieldEq {Ω : Type u} [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω] {L L' : IntermediateField k Ω}
    (h : L = L') {M : ℕ} {b : Fin M → Ω} (Φ : AutomorphismFamily κg L b) : AutomorphismFamily κg L' b where
  g := Φ.g
  iso := Φ.iso
  apply_param_eq := Φ.apply_param_eq
  hens_eq := by cases h; exact Φ.hens_eq
  linked := Φ.linked

theorem hasLocalMonomialization_fieldRange_of_isTorusAction [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed κ] [Fact p.Prime] [CharP k p] (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y)
    (htor : ∀ i, ∃ Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c), Φ₁.IsTorusAction (baseFieldImage Y) (imageGenerators Y) i ∧ Φ₁.g Y.u = Y.u)
    (hτ : ∃ τ, IsTorusForParameter Y τ) : HasLocalMonomialization Y.pushedGround (normValuation _) Y.Q.fieldRange := by
  obtain ⟨hBig, hC⟩ := AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := by
    intro c hc
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  have hg1 : IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y H.ga
  have heq := adjoinTuple_baseFieldImage_eq_fieldRange Y
  rw [← heq]
  let Q' := Y.Q.comp (IntermediateField.inclusion (le_adjoinTuple_adjoinTuple Y))
  have hw' : ∀ c : k, c ≠ 0 → ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1 := fun c hc => by
    have h := hw c hc
    rw [NormedField.valuation_apply] at h
    simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  obtain ⟨B₃, hB₃, hR₃⟩ := X.thirdChart_isCenterOfFiniteType
  have hκR : ∀ c ∈ κg, c ∈ X.C₃.R := fun c hc => by
    have : c ∈ centerLocalization (normValuation _) B₃ := ⟨c, hB₃.ground_subset c hc, 1, B₃.one_mem, by simp, by simp⟩
    rw [← hR₃] at this; exact this
  have hQ : ∀ c : K₀, (c : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ κg → ‖Q' c‖ ≤ 1 := fun c hc =>
    (H.preserves_center_lowers_corank.1 (IntermediateField.inclusion (le_adjoinTuple_adjoinTuple Y) c) (hκR _ hc)).1
  have hgm : movedGround κg Q' = Y.pushedGround :=
    movedGround_congr (fun c hc => le_adjoinTuple_adjoinTuple Y (H.ess.mem_of_mem_ground c hc)) (fun c hc => H.ess.mem_of_mem_ground c hc)
      fun f f' _ e => by
        show Y.Q _ = Y.Q _
        congr 1; exact Subtype.ext e.symm
  have hess : IsSmallFiniteTypeOverGround Y.pushedGround (baseFieldImage Y) := by
    have h := H.ess.fieldRange hw' Q' hQ
    rw [hgm] at h
    exact h
  have hu0 : Y.u ≠ 0 := by
    have h1 := Y.gauss.1 (Fin.castAdd _ 0)
    simp only [Fin.append_left, Matrix.cons_val_zero] at h1
    intro h0
    rw [h0, map_zero] at h1
    exact Y.ru_pos.ne h1
  have hne : ∀ i, imageGeneratorsSnocParameter Y i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [imageGeneratorsSnocParameter_last]; exact hu0
    · rw [imageGeneratorsSnocParameter_castSucc]
      refine (map_ne_zero Y.Q).2 fun h0 => H.ai.ne_zero i ?_
      have := congrArg Subtype.val h0
      simpa using this
  have hTor : ∀ i, ∃ Φ : AutomorphismFamily Y.pushedGround (adjoinTuple (baseFieldImage Y) (imageGeneratorsSnocParameter Y)) (Fin.append a Y.c), Φ.IsTorusAction (baseFieldImage Y) (imageGeneratorsSnocParameter Y) i := by
    intro i
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · obtain ⟨τ, ⟨hfix, l, hl⟩, -⟩ := hτ
      refine ⟨castOfFieldEq heq.symm τ, l, fun f hf => ?_, fun i' => ?_⟩
      · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
        exact hfix _ ((le_sup_left : K₀ ≤ adjoinTuple K₀ T) x.2)
      · refine Fin.lastCases ?_ (fun i'' => ?_) i'
        · rw [if_pos rfl, imageGeneratorsSnocParameter_last]; exact hl
        · rw [if_neg (Fin.castSucc_ne_last i''), imageGeneratorsSnocParameter_castSucc]
          exact hfix _ (Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range K₀ T i'')
    · obtain ⟨Φ, ⟨l, hK, hT⟩, hu⟩ := htor i₀
      refine ⟨castOfFieldEq heq.symm Φ, l, hK, fun i' => ?_⟩
      refine Fin.lastCases ?_ (fun i'' => ?_) i'
      · rw [if_neg (Fin.castSucc_ne_last i₀).symm, imageGeneratorsSnocParameter_last]; exact hu
      · simp only [imageGeneratorsSnocParameter_castSucc, Fin.castSucc_inj]
        exact hT i''
  have hthick : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsThick (normValuation _) (baseFieldImage Y) := by
    have hG := TorusGaussTuple.isGaussTuple_of_isTorusAction hw (baseFieldImage Y) (imageGeneratorsSnocParameter Y) (Fin.append a Y.c) (heq ▸ hg1) hTor
    have hF : IsFull (normValuation _) (adjoinTuple (baseFieldImage Y) (imageGeneratorsSnocParameter Y)) := by rw [heq]; exact H.preserves_center_lowers_corank.2.2.2.2.2.2
    exact (isFull_iff_isFull_adjoinTuple hess.1 (fun i => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hne i))) hG).2 hF
  have hE := H.elu Q' hthick
  have hgm' : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround κg Q' = Y.pushedGround := hgm
  rw [hgm'] at hE
  exact _root_.Desingularization.LogResolution.PushedBall.TorusLocalMonomialization.hasLocalMonomialization_adjoinTuple_of_isTorusAction hw (baseFieldImage Y) (imageGeneratorsSnocParameter Y) (Fin.append a Y.c) hess hne (heq ▸ hg1) hTor hE

end
end ImageGenerators
end PushedFamilies
end Desingularization.LogResolution.PushedBall
