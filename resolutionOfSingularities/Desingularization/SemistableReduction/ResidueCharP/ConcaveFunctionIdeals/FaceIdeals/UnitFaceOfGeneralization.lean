import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace MonomialFaces
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem localizationAt_antitone {A : Subalgebra vk.integer K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q :=
  Algebra.adjoin_le (Set.union_subset (le_localizationAt A q) (by
    rintro _ ⟨b, hb, rfl⟩; exact Algebra.subset_adjoin (Or.inr ⟨b, fun h' => hb (h h'), rfl⟩)))

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra vk.integer K} {q : Ideal A} (hq : q.IsPrime) {b : A} (hb : b ∈ q) :
    ¬ IsUnitIn (localizationAt A q) (b : K) := by
  rintro ⟨-, hb0, hinv⟩
  obtain ⟨a, s, hs, he⟩ := (mem_localizationAt_iff hq).1 hinv
  apply hs
  have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem hs
  rw [eq_div_iff hs0] at he
  have : s = b * a := Subtype.ext (by
    show (s : K) = (b : K) * (a : K)
    rw [← he, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul])
  rw [this]; exact q.mul_mem_right a hb

theorem exists_le_isPrime_comap_eq_of_isEtaleInclusion {P B : Subalgebra vk.integer K} (hPB : P ≤ B) (het : IsEtaleInclusion P B hPB) {p : Ideal B} (hp : p.IsPrime)
    {pF : Ideal P} (hpF : pF.IsPrime) (hle : ∀ x ∈ pF, Subalgebra.inclusion hPB x ∈ p) :
    ∃ q : Ideal B, q ≤ p ∧ q.IsPrime ∧ ∀ x : P, x ∈ pF ↔ Subalgebra.inclusion hPB x ∈ q := by
  let _ : Algebra P B := (Subalgebra.inclusion hPB).toRingHom.toAlgebra
  have _ : Algebra.Etale P B := het
  have _ : Module.Flat P B := inferInstance
  have _ : Algebra.HasGoingDown P B := Algebra.HasGoingDown.of_flat
  have hle2 : pF ≤ p.comap (algebraMap P B) := hle
  have : (p.comap (algebraMap P B)).IsPrime := Ideal.IsPrime.comap _
  have : p.LiesOver (p.comap (algebraMap P B)) := ⟨rfl⟩
  obtain ⟨q, hqp, hq, hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := pF) p hle2
  exact ⟨q, hqp, hq, fun x => by rw [hlies.over]; rfl⟩

theorem exists_le_isPrime_monomialTerm_mem_iff_not_mem_face {r c d : ℕ} {e : Fin r → Kˣ} {Q F : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K}
    {B : Subalgebra vk.integer K} (hPB : monoidTermAlgebra (vk := vk) e Q y W ≤ B) (het : IsEtaleInclusion (monoidTermAlgebra e Q y W) B hPB)
    (hL : LogMonomialsLinearIndependent (k := k) e Q y W) (h : IsNonzeroFace vk Q F) (h1 : ((1 : k), (0 : Fin r → ℤ)) ∈ F)
    (hm : ∀ a ∈ F, ∀ b ∈ F, (a.1 * b.1, a.2 + b.2) ∈ F) {p : Ideal B} (hp : p.IsPrime)
    (hunit : ∀ a ∈ Q, IsUnitIn (localizationAt B p) (monomialTerm e a) → a ∈ F) :
    ∃ q : Ideal B, q ≤ p ∧ q.IsPrime ∧ (∀ a (ha : a ∈ Q), (⟨monomialTerm e a, hPB (monomialTerm_mem_monoidTermAlgebra ha)⟩ : B) ∈ q ↔ a ∉ F) ∧
      ∀ i, (⟨y i, hPB (y_mem_monoidTermAlgebra i)⟩ : B) ∉ q := by
  obtain ⟨pF, hpF, hmem, hy, hle⟩ := exists_isPrime_monomialTerm_mem_iff_not_mem_face hL h h1 hm
  obtain ⟨q, hqp, hq, hiff⟩ := exists_le_isPrime_comap_eq_of_isEtaleInclusion hPB het hp hpF (fun x hx => by
    have h2 : pF ≤ p.comap (Subalgebra.inclusion hPB).toRingHom := by
      refine hle.trans (Ideal.span_le.2 ?_)
      rintro x ⟨a, ha, haF, hx⟩
      show Subalgebra.inclusion hPB x ∈ p
      by_contra h'
      exact haF (hunit a ha (by rw [← hx]; exact isUnitIn_localizationAt h'))
    exact h2 hx)
  refine ⟨q, hqp, hq, fun a ha => ?_, fun i hi => hy i ?_⟩
  · rw [← hmem a ha, hiff]; rfl
  · rw [hiff]; exact hi
end MonomialFaces

theorem faceEqUnitFaceOfGeneralization_of_discretelyValuedBaseSubfield {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : FaceEqUnitFaceOfGeneralization vk := by
  intro K _ _ π A r c d e Q F y W a₀ hC hFQ h1 hmul hface R hR hunit
  obtain ⟨-, hOM, ⟨hPA, het⟩, hind, -⟩ := hC
  obtain ⟨p, hp, rfl⟩ := hR
  have hterm0 : ∀ a : k × (Fin r → ℤ), IsUnitIn (localizationAt A p) (monomialTerm e a) → a.1 ≠ 0 := by
    intro a hU h0
    apply hU.2.1
    simp [monomialTerm, h0]
  obtain ⟨q, hqp, hq, hmem, -⟩ := MonomialFaces.exists_le_isPrime_monomialTerm_mem_iff_not_mem_face hPA het hind (MonomialFaces.isNonzeroFace_of_isPolytopeMonoid hOM hface) ⟨h1, one_ne_zero⟩
    (fun a ha b hb => ⟨hmul a ha.1 b hb.1, mul_ne_zero ha.2 hb.2⟩) hp
    (fun a ha hU => ⟨hunit a ha (hterm0 a hU) hU, hterm0 a hU⟩)
  refine ⟨localizationAt A q, ⟨q, hq, rfl⟩, MonomialFaces.localizationAt_antitone hqp, fun a ha h0 => ⟨fun hU => ?_, fun haF => ?_⟩⟩
  · by_contra haF
    exact MonomialFaces.not_isUnitIn_localizationAt_of_mem hq ((hmem a ha).2 (fun h => haF h.1)) hU
  · exact isUnitIn_localizationAt (b := (⟨monomialTerm e a, hPA (MonomialFaces.monomialTerm_mem_monoidTermAlgebra ha)⟩ : A)) (fun h => (hmem a ha).1 h ⟨haF, h0⟩)
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
