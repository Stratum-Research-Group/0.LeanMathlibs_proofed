import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceCutOut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EtaleMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

private theorem exists_mem_map_ideal_span_of_mem_span {P A : Subalgebra vk.integer K} (h : P ≤ A) (T : Set K) (hT : T ⊆ P) (x : K)
    (hx : x ∈ Submodule.span A T) :
    ∃ hxA : x ∈ A, (⟨x, hxA⟩ : A) ∈ (Ideal.span {y : P | (y : K) ∈ T}).map (Subalgebra.inclusion h).toRingHom := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact ⟨h (hT hy), Ideal.mem_map_of_mem (Subalgebra.inclusion h).toRingHom
      (Ideal.subset_span (show (⟨y, hT hy⟩ : P) ∈ {y : P | (y : K) ∈ T} from hy))⟩
  | zero => exact ⟨A.zero_mem, Ideal.zero_mem _⟩
  | add y w _ _ hy hw =>
    obtain ⟨h1, h2⟩ := hy
    obtain ⟨h3, h4⟩ := hw
    exact ⟨A.add_mem h1 h3, Ideal.add_mem _ h2 h4⟩
  | smul c y _ hy =>
    obtain ⟨h1, h2⟩ := hy
    exact ⟨A.mul_mem c.2 h1, Ideal.mul_mem_left _ c h2⟩

private theorem mem_span_of_mem_map_ideal_span {P A : Subalgebra vk.integer K} (h : P ≤ A) (T : Set K) (a : A)
    (ha : a ∈ (Ideal.span {y : P | (y : K) ∈ T}).map (Subalgebra.inclusion h).toRingHom) :
    (a : K) ∈ Submodule.span A T := by
  let J' : Ideal A := (Submodule.span A T).comap (Algebra.linearMap A K)
  have hle : (Ideal.span {y : P | (y : K) ∈ T}).map (Subalgebra.inclusion h).toRingHom ≤ J' := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro y hy
    exact Submodule.subset_span (s := T) hy
  exact hle ha
end

theorem logChartFaceIdealPrime_of_faceQuotientIsNormalDomain (hQ : FaceQuotientIsNormalDomain.{u}) : LogChartFaceIdealPrime.{u} := by
  intro kk _ g B K _ _ L A' r s m t e z hch S hS F' hF hUF
  obtain ⟨-, hm, ⟨hPA, hEt⟩, hli⟩ := hch
  obtain ⟨hD, hIC⟩ := hQ kk g B K L r s m t e z hm hli F' hF
  obtain ⟨hlocS, hlocOf⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hS
  obtain ⟨p, hp, hpU, -, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.exists_isLocalizationAtPrime_of_mem_spec hlocOf.1 hS
  set T : Set L.FormField := {x | ∃ q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F', x = monomialTerm e q} with hTdef
  have hTP : T ⊆ (logChartAlgebra L t e z : Set L.FormField) := by
    rintro _ ⟨q, hq, rfl⟩
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq.1.1, rfl⟩))
  have hTN : T ⊆ nonunitsIn S := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hlocOf.1 (hPA (hTP ⟨q, hq, rfl⟩)), fun hu => hq.2 (hUF ⟨hq.1, hu⟩)⟩
  have hI : faceComplementIdeal L t e z F' = Ideal.span {y : logChartAlgebra L t e z | (y : L.FormField) ∈ T} := rfl
  change (1 : L.FormField) ∉ span S T ∧ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ span S T → x ∈ span S T ∨ y ∈ span S T
  refine ⟨fun h1 => ?_, ?_⟩
  · have h2 : (1 : L.FormField) ∈ span S (nonunitsIn S) := Submodule.span_mono hTN h1
    rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hlocS] at h2
    exact h2.2 ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩
  · intro x hx y hy hxy
    letI : Algebra (logChartAlgebra L t e z) A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
    have : Algebra.Etale (logChartAlgebra L t e z) A' := hEt
    obtain ⟨a, haA, b, hbA, hbU, rfl⟩ := hlocOf.2 x hx
    obtain ⟨a', haA', b', hbA', hbU', rfl⟩ := hlocOf.2 y hy
    obtain ⟨c, hcA, hcU, hc⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_of_isLocalizationOf hlocOf).1 hxy
    have hb0 := hbU.2.1
    have hb0' := hbU'.2.1
    have h3 : c * (a * a') ∈ Submodule.span A' T := by
      have := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span (A'.mul_mem hbA hbA') hc
      have e1 : b * b' * (c * (a / b * (a' / b'))) = c * (a * a') := by field_simp
      rwa [e1] at this
    obtain ⟨h4, h5⟩ := exists_mem_map_ideal_span_of_mem_span hPA T hTP _ h3
    have hle : (faceComplementIdeal L t e z F').map (algebraMap (logChartAlgebra L t e z) A') ≤ p := by
      rw [Ideal.map_le_iff_le_comap, hI, Ideal.span_le]
      intro w hw
      exact (hpU _).2 (hTN hw).2
    obtain ⟨u, hu, h6⟩ := exists_not_mem_mul_mem_map_of_etale (logChartAlgebra L t e z) A' (faceComplementIdeal L t e z F') p hle
      ⟨a, haA⟩ ⟨a', haA'⟩ ⟨c, hcA⟩ (fun h => (hpU _).1 h hcU) h5
    have huU : IsUnitIn S (u : L.FormField) := by
      by_contra h; exact hu ((hpU u).2 h)
    have fin : ∀ (a b : L.FormField) (haA : a ∈ A'), b ∈ A' → IsUnitIn S b →
        u * (⟨a, haA⟩ : A') ∈ (faceComplementIdeal L t e z F').map (algebraMap (logChartAlgebra L t e z) A') → a / b ∈ span S T := by
      intro a b haA hbA hbU h7
      refine (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_of_isLocalizationOf hlocOf).2 ⟨u * b, A'.mul_mem u.2 hbA, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul huU hbU, ?_⟩
      have h8 := mem_span_of_mem_map_ideal_span hPA T _ h7
      have hb0 := hbU.2.1
      have e1 : (u : L.FormField) * b * (a / b) = u * a := by field_simp
      rw [e1]
      exact h8
    rcases h6 with h6 | h6
    · exact Or.inl (fin a b haA hbA hbU h6)
    · exact Or.inr (fin a' b' haA' hbA' hbU' h6)

end Desingularization.SemistableReduction.LevelIdeals
