import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ZPowIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallDescentConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MuPowerGradings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {k K : Type*} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_eq_div_iSup_of_adjoin_eq_top {ι : Type*} [AddZeroClass ι] (p : ι → Submodule k K) (h1 : (1 : K) ∈ p 0)
    (hmul : ∀ l l' x y, x ∈ p l → y ∈ p l' → x * y ∈ p (l + l')) (T : Set K)
    (hT : IntermediateField.adjoin k T = ⊤)
    (hTS : T ⊆ Subfield.closure (((⨆ l, p l).toSubalgebra (Submodule.mem_iSup_of_mem 0 h1)
      (mul_mem_iSup_of_mul_mem hmul)) : Set K)) :
    ∀ x : K, ∃ a ∈ ⨆ l, p l, ∃ b ∈ ⨆ l, p l, b ≠ 0 ∧ x = a / b := by
  have key : ∀ S : Subalgebra k K, T ⊆ Subfield.closure (S : Set K) →
      ∀ x : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b := by
    intro S hTS x
    let E : IntermediateField k K := (Subfield.closure (S : Set K)).toIntermediateField (fun r => by
      apply Subfield.subset_closure
      exact S.algebraMap_mem r)
    have hx : x ∈ E := by
      have : IntermediateField.adjoin k T ≤ E := IntermediateField.adjoin_le_iff.2 hTS
      exact this (hT ▸ IntermediateField.mem_top)
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
    have hcl : ∀ w ∈ Subring.closure (S : Set K), w ∈ S := fun w hw =>
      (Subring.closure_le (t := S.toSubring)).2 (fun u hu => hu) hw
    by_cases hz0 : z = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [hz0]⟩
    · exact ⟨y, hcl y hy, z, hcl z hz, hz0, rfl⟩
  exact key _ hTS

theorem iSupIndep_restrictScalars {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    {ι : Type*} {p : ι → Submodule F K} (hp : iSupIndep p) :
    iSupIndep (fun j => (p j).restrictScalars k) := by
  intro j
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ (l) (_ : l ≠ j), (p l).restrictScalars k) ≤ (⨆ (l) (_ : l ≠ j), p l).restrictScalars k :=
    iSup₂_le fun l hl => Submodule.restrictScalars_mono k (le_iSup₂ (f := fun l (_ : l ≠ j) => p l) l hl)
  exact (Submodule.disjoint_def.1 (hp j)) x hx (hle hx')
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def muPowerPiece (i : K →ₐ[k] K') (μ : K') (n : ℤ) : Submodule k K' :=
  (Submodule.span i.fieldRange {μ ^ n}).restrictScalars k

theorem mem_muPowerPiece_iff (i : K →ₐ[k] K') (μ : K') (n : ℤ) (x : K') : x ∈ muPowerPiece i μ n ↔ HasWeight i μ n x := by
  unfold muPowerPiece HasWeight
  rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 a.2
    exact ⟨g, by rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hg]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨i g, AlgHom.mem_fieldRange.2 ⟨g, rfl⟩⟩, ?_⟩
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]

variable (i : K →ₐ[k] K') (μ : K')

theorem mul_mem_muPowerPiece_add (hμ0 : μ ≠ 0) (a b : ℤ) (x y : K') (hx : x ∈ muPowerPiece i μ a) (hy : y ∈ muPowerPiece i μ b) :
    x * y ∈ muPowerPiece i μ (a + b) := by
  rw [mem_muPowerPiece_iff] at *
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hμ0]; ring⟩

theorem inv_mem_muPowerPiece_neg (a : ℤ) (x : K') (hx : x ∈ muPowerPiece i μ a) : x⁻¹ ∈ muPowerPiece i μ (-a) := by
  rw [mem_muPowerPiece_iff] at *
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

theorem one_mem_muPowerPiece_zero : (1 : K') ∈ muPowerPiece i μ 0 := by
  rw [mem_muPowerPiece_iff]; exact ⟨1, by simp⟩

theorem iSupIndep_muPowerPiece (hμ : Transcendental i.fieldRange μ) : iSupIndep (muPowerPiece i μ) :=
  iSupIndep_restrictScalars (linearIndependent_zpow_of_transcendental μ hμ).iSupIndep_span_singleton

theorem ne_zero_of_transcendental (hμ : Transcendental i.fieldRange μ) : μ ≠ 0 := fun h => hμ (h ▸ isAlgebraic_zero)

noncomputable def muPowerGrading (hμ : Transcendental i.fieldRange μ)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => μ)) = ⊤) : TorusGrading vk K' 1 where
  pc l := muPowerPiece i μ (l 0)
  one := one_mem_muPowerPiece_zero i μ
  mul l l' x y hx hy := mul_mem_muPowerPiece_add i μ (ne_zero_of_transcendental i μ hμ) _ _ x y hx hy
  inv l x hx := inv_mem_muPowerPiece_neg i μ _ x hx
  indep := (iSupIndep_muPowerPiece i μ hμ).comp (f := fun l : Fin 1 → ℤ => l 0) (fun l l' h => funext fun j => by
    rw [Subsingleton.elim j 0]; exact h)
  frac := by
    refine exists_eq_div_iSup_of_adjoin_eq_top (fun l : Fin 1 → ℤ => muPowerPiece i μ (l 0)) (one_mem_muPowerPiece_zero i μ)
      (fun l l' x y hx hy => mul_mem_muPowerPiece_add i μ (ne_zero_of_transcendental i μ hμ) _ _ x y hx hy) _ hgen ?_
    rintro x hx
    apply Subfield.subset_closure
    rcases hx with ⟨g, rfl⟩ | ⟨_, rfl⟩
    · refine Submodule.mem_iSup_of_mem (fun _ => 0) ?_
      rw [mem_muPowerPiece_iff]; exact ⟨g, by simp⟩
    · refine Submodule.mem_iSup_of_mem (fun _ => 1) ?_
      rw [mem_muPowerPiece_iff]; exact ⟨1, by simp⟩

theorem muPowerGrading_component (hμ : Transcendental i.fieldRange μ)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => μ)) = ⊤) (l : Fin 1 → ℤ) :
    ((muPowerGrading (vk := vk) i μ hμ hgen).pc l : Set K') = {x | HasWeight i μ (l 0) x} := by
  ext x; exact mem_muPowerPiece_iff i μ (l 0) x
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MuPowerGradings
