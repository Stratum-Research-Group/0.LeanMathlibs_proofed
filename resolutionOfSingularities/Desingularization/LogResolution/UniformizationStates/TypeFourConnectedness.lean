import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.TypeFourPoints
open Polynomial IntermediateField Desingularization.LogResolution.Henselization
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {p : ℕ} [Fact p.Prime]

theorem exists_connected_intermediateField_of_isTypeFour (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) {C S : Type u} [NormedField C] [NormedField S]
    [IsUltrametricDist S] [IsAlgClosed S] [NormedAlgebra C S] [IsAlgClosed C] [CharP C p]
    (T : S) {δ : ℝ} (hδ : 0 < δ) (hTδ : ∀ c : C, δ ≤ ‖T - algebraMap C S c‖)
    (hTim : ∀ c : C, ∃ c' : C, ‖T - algebraMap C S c'‖ < ‖T - algebraMap C S c‖)
    (s : Finset S) (hs : ∀ x ∈ s, ∃ P : S[X], P.Separable ∧ P.eval x = 0 ∧
      ∀ i, P.coeff i ∈ IntermediateField.adjoin C {T}) :
    ∃ H : IntermediateField C S, T ∈ H ∧ (∀ x ∈ s, x ∈ H) ∧
      ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
        IsConnected (tensorSpectrum C H N') := by
  letI : CharP S p := charP_of_injective_algebraMap (algebraMap C S).injective p
  letI : Algebra (ZMod p) S := ZMod.algebra S p
  letI : Algebra (ZMod p) C := ZMod.algebra C p
  set k := algebraicClosure (ZMod p) S
  haveI : Desingularization.PerfectBaseField k := @Desingularization.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed k _ (IsAlgClosure.isAlgClosed (ZMod p))
  haveI : CharP k p := (algebraMap k S).charP (algebraMap k S).injective p
  set w : Valuation S ℝ≥0 := NormedField.valuation
  have hw : IsTrivialOn k S w := isTrivialOn_algebraicClosure_zmod (p := p)
  have hTow : SeparableExtensionTypeFourHenselization k S w := separableExtensionTypeFourHenselization hw (HenselizationAndApproximation.henselizationHasIsometricConjugates p hw) (HenselizationAndApproximation.isometricConjugatesHenselianUp hw)
    (HenselizationAndApproximation.typeFourPointProperties hw) (containsArtinSchreierExtension_of_isTrivialOn hw) (HenselizationAndApproximation.artinSchreierTypeFourPoint p hw)
  haveI hC' : IsAlgClosed (rangeIntermediateField p C S) := isAlgClosed_rangeIntermediateField
  set L := rangeIntermediateField p C S ⊔ IntermediateField.adjoin k {T}
  set F := HenselizationField.henselizationField w L
  have hLF : ∀ y ∈ L, y ∈ F := fun y hy => HenselizationField.self_subset_henselization w L hy
  have h4 := isTypeFour_of_forall_exists_lt (p := p) hδ hTδ hTim
  obtain ⟨T₁, h41, hH⟩ := hTow (rangeIntermediateField p C S) F T s hC' h4 rfl (fun x hx => by
    obtain ⟨P, hP, hPx, hPc⟩ := hs x hx
    exact isSeparable_of_separable_of_coeff_mem F P hP hPx fun i => hLF _ (mem_rangeIntermediateField_sup_adjoin_of_mem_adjoin (hPc i)))
  set L₁ := rangeIntermediateField p C S ⊔ IntermediateField.adjoin k {T₁}
  set H₁ := HenselizationField.henselizationField w L₁
  let H : IntermediateField C S := Subfield.toIntermediateField H₁.toSubfield fun c =>
    HenselizationField.self_subset_henselization w L₁ ((le_sup_left : _ ≤ L₁) ⟨c, rfl⟩)
  have memH : ∀ y, y ∈ F ⊔ IntermediateField.adjoin k (↑s : Set S) → y ∈ H := by
    intro y hy
    have : y ∈ ((F ⊔ IntermediateField.adjoin k (↑s : Set S) : IntermediateField k S) : Set S) := hy
    rw [hH] at this
    exact this
  refine ⟨H, memH T ((le_sup_left : F ≤ _) (hLF T ((le_sup_right : _ ≤ L)
    (mem_adjoin_simple_self k T)))), fun x hx => memH x ((le_sup_right : _ ≤ F ⊔ _)
      (subset_adjoin k _ hx)), ?_⟩
  intro N' _ _ _
  have hT₁H : T₁ ∈ H :=
    HenselizationField.self_subset_henselization w L₁ ((le_sup_right : _ ≤ L₁) (mem_adjoin_simple_self k T₁))
  let a : H := ⟨T₁, hT₁H⟩
  have hval : ∀ P : C[X], ((aeval a P : H) : S) = aeval T₁ P := fun P =>
    (Polynomial.aeval_algHom_apply H.val a P).symm
  refine isConnected_tensorSpectrum_of_dense_adjoin hAm a ?_ ?_
  · intro halg
    have h1 : IsAlgebraic C T₁ := by
      obtain ⟨P, hP, e⟩ := halg
      exact ⟨P, hP, by rw [← hval, e]; rfl⟩
    haveI : Algebra.IsAlgebraic C (IntermediateField.adjoin C {T₁}) :=
      isAlgebraic_adjoin_simple h1.isIntegral
    have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (IntermediateField.adjoin C {T₁})
    have hmem : T₁ ∈ (⊥ : IntermediateField C S) := hbot ▸ mem_adjoin_simple_self C T₁
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    have hle : LocalMonomialization.valDist w T₁ (rangeIntermediateField p C S) ≤ w (T₁ - T₁) :=
      ciInf_le (OrderBot.bddBelow _) (⟨T₁, c, hc⟩ : rangeIntermediateField p C S)
    rw [sub_self, map_zero] at hle
    exact absurd h41.1 (not_lt.mpr hle)
  · intro n ε hε
    obtain ⟨G, hGc, hG⟩ := (HenselizationAndApproximation.typeFourPointProperties hw (rangeIntermediateField p C S) T₁ hC' h41).2.2.1 (n : S) n.2
      ⟨ε, hε.le⟩ hε
    obtain ⟨P, hP'⟩ : G ∈ Polynomial.lifts (algebraMap C S) :=
      (lifts_iff_coeff_lifts G).mpr fun i => hGc i
    have hP : P.map (algebraMap C S) = G := hP'
    refine ⟨aeval a P, IntermediateField.algebra_adjoin_le_adjoin C {a}
      (Polynomial.aeval_mem_adjoin_singleton C a), ?_⟩
    have : ‖(n : S) - aeval T₁ P‖ < ε := by
      have e : aeval T₁ P = G.eval T₁ := by rw [aeval_def, ← eval_map, hP]
      rw [e]; exact hG
    rw [← hval] at this
    exact this

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
