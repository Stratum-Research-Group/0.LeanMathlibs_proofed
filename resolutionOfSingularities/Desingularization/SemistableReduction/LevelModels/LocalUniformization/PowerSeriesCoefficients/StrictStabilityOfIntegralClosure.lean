import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedBlowupDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorusPresentationEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers MvPowerSeries
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

lemma principalIdeal_pow (μ : K) (M : ℕ) : principalIdeal (vk := vk) (μ ^ M) = idealPow (principalIdeal μ) M := by
  funext R
  show span R {μ ^ M} = (((Submodule.span R (span R {μ})) ^ M : Submodule R K) : Set K)
  unfold span
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

lemma span_pullback_idealPow (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W)
    (hJ : IsCoherentIdealSheaf W J) {R'' Rs O' : Subalgebra vk.integer K} (hR'' : R'' ∈ W) (hRs : IsLocalSubalgebra Rs) (hd : Dominates Rs R'')
    (hO' : IsLocalSubalgebra O') (hle : Rs ≤ O') (M : ℕ) :
    span O' (pullback W (idealPow J M) Rs) = idealPow (pullback W J) M O' := by
  rw [hI.pull_at hW hR'' hRs hd]
  show span O' (span Rs (((Submodule.span R'' (J R'')) ^ M : Submodule R'' K) : Set K)) =
    (((Submodule.span O' (pullback W J O')) ^ M : Submodule O' K) : Set K)
  rw [pullback_eq_span_of_le hB hV hI hW hJ hR'' hO' (hd.1.trans hle), span_span_eq hle, Submodule.span_pow]
  unfold span
  rw [Submodule.span_eq, Submodule.span_pow]
  exact span_span_eq (hd.1.trans hle)

lemma exists_mem_of_forall₂ {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {x : α} (hx : x ∈ l) : ∃ y ∈ l', P x y := by
  induction h with
  | nil => simp at hx
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hp⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isStrictlyStable_normalizedBlowup_integralClosureIdeal (hN : NormalizedBlowupProperties vk) (hChF : ChainProperties vk) (hSt : StabilityProperties vk) (hCF : CubeProperties vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K}
    (hc : IsCubeInOneVariable A B i μ N) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hs : A.IsStableIdeal (wallQuotientIdeal A N M a b)) (hΞ : B.IsStableIdeal Ξ) :
    IsCoherentIdealSheaf B.variety (idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b)) ∧
    IsStrictlyStable B.c (normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b)))
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (pullback B.variety (idealPow Ξ M))) := by
  have hXB : IsSeparatedVariety B.variety := B.F.var
  obtain ⟨-, -, -, hpull, -, hprI, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have inv : ∀ {J}, B.IsStableIdeal J → IsStable B.c B.variety J := fun h => ⟨h.1.1, h.1.2.1, h.2⟩
  have hEqvX : IsEquivariant B.c B.variety := (hChF.isEquivariant_and_isEquivariant_blowup B.c hXB B.F.inv (inv hΞ)).1
  have ops := fun {I J : IdealSheaf vk B.K} => (hSt.ops B.c hXB B.F.inv hEqvX (I := I) (J := J)).1
  have iμ : IsStable B.c B.variety (principalIdeal (μ ^ M)) := by
    rw [principalIdeal_pow]; exact (ops (inv (hprI ()).1) (inv (hprI ()).1)).2.2 M
  have iw : IsStable B.c B.variety (levelIdeal i A.variety μ M a b) :=
    (ops (ops iμ (inv (hpull b hb))).2.1 (inv (hpull a ha))).1
  have iJ : IsStable B.c B.variety (idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b)) :=
    (ops (inv (hpull _ hs)) iw).2.1
  have hNv := hN.var hXB iJ.1
  have hWv := hNv.1
  have hWi := hNv.2.2.2 B.F.G B.F.inv iJ.2.1
  have hEqvW := (hChF.isEquivariant_and_isEquivariant_blowup B.c hXB B.F.inv iJ).2
  have iP : IsStable B.c B.variety (idealPow Ξ M) := (ops (inv hΞ) (inv hΞ)).2.2 M
  have iPW := (hSt.pullI B.c hXB B.F.inv hWv hWi hNv.2.1.1 hEqvW).1 iP
  exact ⟨iJ.1, (hSt.icl_rad B.c hWv hWi hEqvW iPW).1⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
