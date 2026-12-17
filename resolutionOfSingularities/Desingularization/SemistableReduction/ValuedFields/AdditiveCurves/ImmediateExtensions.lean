import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.RootApproximation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ArtinSchreierHenselRoot
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ArtinSchreierDecomposition
import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TypeFourPoints
open Polynomial IntermediateField Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

variable {p : ℕ} [Fact p.Prime]

theorem isImmediate_extension (hAm : amalgamation.{u}) {C S : Type u} [NormedField C] [NormedField S]
    [IsUltrametricDist S] [IsAlgClosed S] [NormedAlgebra C S] [IsAlgClosed C] [CharP C p]
    (T : S) {δ : ℝ} (hδ : 0 < δ) (hTδ : ∀ c : C, δ ≤ ‖T - algebraMap C S c‖)
    (hTim : ∀ c : C, ∃ c' : C, ‖T - algebraMap C S c'‖ < ‖T - algebraMap C S c‖)
    (s : Finset S) (hs : ∀ x ∈ s, ∃ P : S[X], P.Separable ∧ P.eval x = 0 ∧
      ∀ i, P.coeff i ∈ IntermediateField.adjoin C {T}) :
    ∃ H : IntermediateField C S, T ∈ H ∧ (∀ x ∈ s, x ∈ H) ∧
      ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
        _root_.IsConnected (specPair C H N') := by
  letI : CharP S p := charP_of_injective_algebraMap (algebraMap C S).injective p
  letI : Algebra (ZMod p) S := ZMod.algebra S p
  letI : Algebra (ZMod p) C := ZMod.algebra C p
  set k := _root_.algebraicClosure (ZMod p) S
  haveI : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := @Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k _ (IsAlgClosure.isAlgClosed (ZMod p))
  haveI : CharP k p := (algebraMap k S).charP (algebraMap k S).injective p
  set w : Valuation S ℝ≥0 := NormedField.valuation
  have hw : trivialValuation k S w := norm_trivial_on_algebraicClosure (p := p)
  have hTow : ValuedFieldTower k S w := isHenselian_tower hw (AlgebraicallyClosedValuedField.isHenselian_of_ringEquiv p hw) (AlgebraicallyClosedValuedField.ringEquiv_lift hw)
    (isAlgebraic_trans hw) (isPGroup_galoisGroup hw) (exists_root_of_hensel_condition (p := p) hw (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw) (AlgebraicallyClosedValuedField.hensel_simple_root p hw) (isAlgebraic_trans hw)
      (exists_unique_frobenius_decomposition p) (exists_root_approximation hw (AlgebraicallyClosedValuedField.exists_derivation_transcendental hw) (AlgebraicallyClosedValuedField.isSeparable_iff_derivation p hw)))
  haveI hC' : IsAlgClosed (completion p C S) := isAlgClosed_padicComplex
  set L := completion p C S ⊔ IntermediateField.adjoin k {T}
  set F := HenselizationClosure.henselizationField w L
  have hLF : ∀ y ∈ L, y ∈ F := fun y hy => HenselizationClosure.self_subset_henselization w L hy
  have h4 := isTypeFour_of (p := p) hδ hTδ hTim
  obtain ⟨T₁, h41, hH⟩ := hTow (completion p C S) F T s hC' h4 rfl (fun x hx => by
    obtain ⟨P, hP, hPx, hPc⟩ := hs x hx
    exact isSeparable_of_polynomial F P hP hPx fun i => hLF _ (adjoin_subset (hPc i)))
  set L₁ := completion p C S ⊔ IntermediateField.adjoin k {T₁}
  set H₁ := HenselizationClosure.henselizationField w L₁
  let H : IntermediateField C S := Subfield.toIntermediateField H₁.toSubfield fun c =>
    HenselizationClosure.self_subset_henselization w L₁ ((le_sup_left : _ ≤ L₁) ⟨c, rfl⟩)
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
    HenselizationClosure.self_subset_henselization w L₁ ((le_sup_right : _ ≤ L₁) (mem_adjoin_simple_self k T₁))
  let a : H := ⟨T₁, hT₁H⟩
  have hval : ∀ P : C[X], ((aeval a P : H) : S) = aeval T₁ P := fun P =>
    (Polynomial.aeval_algHom_apply H.val a P).symm
  refine isConnected_of_rational_dense hAm a ?_ ?_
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
    have hle : LocalUniformization.dist w T₁ (completion p C S) ≤ w (T₁ - T₁) :=
      ciInf_le (OrderBot.bddBelow _) (⟨T₁, c, hc⟩ : completion p C S)
    rw [sub_self, map_zero] at hle
    exact absurd h41.1 (not_lt.mpr hle)
  · intro n ε hε
    obtain ⟨G, hGc, hG⟩ := (isAlgebraic_trans hw (completion p C S) T₁ hC' h41).2.2.1 (n : S) n.2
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

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
