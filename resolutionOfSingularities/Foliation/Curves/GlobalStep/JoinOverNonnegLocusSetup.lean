import Foliation.Curves.GlobalStep.TauIdealsDefinition
import Foliation.Curves.GlobalStep.ImprovingStructures
import Foliation.Curves.GlobalStep.BoundaryValuationTubes

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem isPreGood_union {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W V₁ V₂ : Model k K} (hX : IsNormalVariety X) (hW : IsPrincipalizingBlowupModel D X W) (h1 : IsPreGood D X W V₁)
    (h2 : IsPreGood D X W V₂) : IsPreGood D X W (V₁ ∪ V₂) := by
  have h := preGoodUnion k K D X W hX hW (ULift.{u} Bool) (fun i => if i.down then V₁ else V₂)
    (fun i => by cases i with | up b => cases b <;> simpa)
  convert h using 1
  ext R
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (h | h)
    · exact ⟨ULift.up true, by simpa using h⟩
    · exact ⟨ULift.up false, by simpa using h⟩
  · rintro ⟨⟨b⟩, hb⟩
    cases b
    · exact Or.inr (by simpa using hb)
    · exact Or.inl (by simpa using hb)

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W : Model k K}
  {β : IdealSheaf k K}

structure ModificationFacts (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingPairData D X W β) : Prop where
  isVariety_W : IsNormalVariety W
  isVariety_blowup₀ : IsNormalVariety G.normalizedBlowup₀
  isVariety_blowup₁ : IsNormalVariety G.normalizedBlowup₁
  isVariety_joinBlowup : IsNormalVariety G.normalizedBlowupMul
  modif_blowup₀ : IsProperBirational G.normalizedBlowup₀ W
  modif_blowup₁ : IsProperBirational G.normalizedBlowup₁ W
  modif_joinBlowup : IsProperBirational G.normalizedBlowupMul W
  modif_joinBlowup_blowup₀ : IsProperBirational G.normalizedBlowupMul G.normalizedBlowup₀
  modif_joinBlowup_blowup₁ : IsProperBirational G.normalizedBlowupMul G.normalizedBlowup₁
  Vχ₀o : IsOpenSubspace G.chiNonnegPart₀ G.normalizedBlowup₀
  Vχ₁o : IsOpenSubspace G.chiNonnegPart₁ G.normalizedBlowup₁
  isOpenIn_joinPreimage₀ : IsOpenSubspace G.preimageChiNonnegPart₀ G.normalizedBlowupMul
  isOpenIn_joinPreimage₁ : IsOpenSubspace G.preimageChiNonnegPart₁ G.normalizedBlowupMul
  tube_nonnegPart₀ : tube W β G.chiNonnegPart₀ = {w | 0 ≤ G.χ w}
  tube_nonnegPart₁ : tube W β G.chiNonnegPart₁ = {w | 0 ≤ G.χ w}

theorem modificationFacts (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingPairData D X W β) : ModificationFacts hX hF G := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hJ₀ := G.isFrameSupportedIdeal_isStructure₀.1
  have hJ₁ := G.isFrameSupportedIdeal_isStructure₁.1
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₀, rfl⟩ : IsFrameBlowupModel W β G.normalizedBlowup₀)
  obtain ⟨hW₁v, hW₁m⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₁, rfl⟩ : IsFrameBlowupModel W β G.normalizedBlowup₁)
  obtain ⟨hWJv, hWJm⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, FrameOfVariety.isFrameSupportedIdeal_mulIdeal hWv hJ₀ hJ₁, rfl⟩ : IsFrameBlowupModel W β G.normalizedBlowupMul)
  have e0 : G.normalizedBlowupMul = normalizedBlowup G.normalizedBlowup₀ (pullback W G.modelIdeal₁) := ((ChartProperties.normalizedBlowupProperties k).mul hWv hJ₀.1 hJ₁.1).1
  have e1 : G.normalizedBlowupMul = normalizedBlowup G.normalizedBlowup₁ (pullback W G.modelIdeal₀) := by
    rw [show G.normalizedBlowupMul = normalizedBlowup W (mulIdeal G.modelIdeal₁ G.modelIdeal₀) from ((ChartProperties.normalizedBlowupProperties k).mul hWv hJ₀.1 hJ₁.1).2]
    exact ((ChartProperties.normalizedBlowupProperties k).mul hWv hJ₁.1 hJ₀.1).1
  have hp0 : IsCoherentIdeal G.normalizedBlowup₀ (pullback W G.modelIdeal₁) := ((ChartProperties.idealSheafAxioms k).pull_idl hWv (isOpenIn_self hW₀v) hW₀m.1 hJ₁.1).1
  have hp1 : IsCoherentIdeal G.normalizedBlowup₁ (pullback W G.modelIdeal₀) := ((ChartProperties.idealSheafAxioms k).pull_idl hWv (isOpenIn_self hW₁v) hW₁m.1 hJ₀.1).1
  have hWJ0 : IsProperBirational G.normalizedBlowupMul G.normalizedBlowup₀ := by rw [e0]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hW₀v hp0).2.1
  have hWJ1 : IsProperBirational G.normalizedBlowupMul G.normalizedBlowup₁ := by rw [e1]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hW₁v hp1).2.1
  have hVχ₀o : IsOpenSubspace G.chiNonnegPart₀ G.normalizedBlowup₀ := isOpenIn_posPart hWv hW₀v hW₀m.1 G.isFrameSupportedIdeal_isStructure₀.2.2.1.1 G.seeχ₀.1
  have hVχ₁o : IsOpenSubspace G.chiNonnegPart₁ G.normalizedBlowup₁ := isOpenIn_posPart hWv hW₁v hW₁m.1 G.isFrameSupportedIdeal_isStructure₁.2.2.1.1 G.seeχ₁.1
  exact ⟨hWv, hW₀v, hW₁v, hWJv, hW₀m, hW₁m, hWJm, hWJ0, hWJ1, hVχ₀o, hVχ₁o,
    ((ChartProperties.normalVarietyProperties k).preim hWJv hW₀v hWJ0.1 hVχ₀o).1, ((ChartProperties.normalVarietyProperties k).preim hWJv hW₁v hWJ1.1 hVχ₁o).1,
    (tubeOfChiPartEqNonnegLocus k K D X W β hX hF G).1, (tubeOfChiPartEqNonnegLocus k K D X W β hX hF G).2⟩

theorem preimageOpenAndAgreeOverB' (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingPairData D X W β) : G.PreimageOpenAndAgreeOverB := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have E := modificationFacts hX hF G
  refine ⟨E.isOpenIn_joinPreimage₀, (ChartProperties.normalVarietyProperties k).inter E.isOpenIn_joinPreimage₀ E.isOpenIn_joinPreimage₁, ?_⟩

  have side : ∀ {Wa Wb Va Vb : Model k K}, IsNormalVariety Wa → IsNormalVariety Wb → LiesOver G.normalizedBlowupMul Wa → LiesOver G.normalizedBlowupMul Wb →
      Va ⊆ Wa → Vb ⊆ Wb → tube W β Va = {w | 0 ≤ G.χ w} → tube W β Vb = {w | 0 ≤ G.χ w} →
      ∀ R ∈ G.normalizedBlowupMul, LiesOverB W β R → R ∈ preimageModel G.normalizedBlowupMul Va → R ∈ preimageModel G.normalizedBlowupMul Vb := by
    intro Wa Wb Va Vb hWa hWb hOa hOb hVa hVb ta tb R hR hB hRa
    obtain ⟨-, Ra, hRa', hda⟩ := hRa
    obtain ⟨w, hwc, -⟩ := (FrameOfVariety.tubeOpenClosedAndPreimage k K D X W β hX hF).2.2.2 G.normalizedBlowupMul ⟨_, FrameOfVariety.isFrameSupportedIdeal_mulIdeal E.isVariety_W G.isFrameSupportedIdeal_isStructure₀.1 G.isFrameSupportedIdeal_isStructure₁.1, rfl⟩ R hR hB
    have hwa : w ∈ tube W β Va := ⟨Ra, hRa', centre_of_dominates hwc hda⟩
    rw [ta, ← tb] at hwa
    obtain ⟨Rb, hRb, hwb⟩ := hwa
    obtain ⟨Rb', hRb', hdb⟩ := hOb R hR
    have : Rb' = Rb := (ChartProperties.valuationPointAxioms k).cen_uniq hWb hRb' (hVb hRb) (centre_of_dominates hwc hdb) hwb
    exact ⟨hR, Rb, hRb, this ▸ hdb⟩
  intro R hR hB
  exact ⟨side E.isVariety_blowup₀ E.isVariety_blowup₁ E.modif_joinBlowup_blowup₀.1 E.modif_joinBlowup_blowup₁.1 E.Vχ₀o.1 E.Vχ₁o.1 E.tube_nonnegPart₀ E.tube_nonnegPart₁ R hR hB,
    side E.isVariety_blowup₁ E.isVariety_blowup₀ E.modif_joinBlowup_blowup₁.1 E.modif_joinBlowup_blowup₀.1 E.Vχ₁o.1 E.Vχ₀o.1 E.tube_nonnegPart₁ E.tube_nonnegPart₀ R hR hB⟩

theorem exists_isDeltaCartierMultiple (G : GluingPairData D X W β) : ∃ m₀ : ℕ, G.IsDeltaCartierMultiple m₀ := by
  obtain ⟨-, ma, hma, heqa, -⟩ := G.isFrameSupportedIdeal_isStructure₀.2.2.1
  obtain ⟨-, mb, hmb, heqb, -⟩ := G.isFrameSupportedIdeal_isStructure₁.2.2.1
  refine ⟨mb * ma, Nat.mul_pos hmb hma, fun R hR => ?_, fun R hR => ?_⟩
  · obtain ⟨g, hg⟩ := heqa R hR
    exact ⟨g ^ mb, isDeltaLocalEquation_pow_index_mul hma hg⟩
  · obtain ⟨g, hg⟩ := heqb R hR
    exact ⟨g ^ ma, by rw [Nat.mul_comm]; exact isDeltaLocalEquation_pow_index_mul hmb hg⟩

end

end Foliation.Curves.GlobalStep.GluingBlowupData
