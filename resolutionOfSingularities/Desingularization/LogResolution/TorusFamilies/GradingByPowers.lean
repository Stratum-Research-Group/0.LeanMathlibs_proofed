import Desingularization.MaximalIdealGenerators.TranscendentalPowersIndependent
import Desingularization.LogResolution.TorusFamilies.PowerGradedCharts
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.WeightGrading
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem exists_eq_div_mem_iSup_of_mul_mem {ι : Type*} [AddZeroClass ι] (p : ι → Submodule k K) (h1 : (1 : K) ∈ p 0)
    (hmul : ∀ l l' x y, x ∈ p l → y ∈ p l' → x * y ∈ p (l + l')) (T : Set K)
    (hT : IntermediateField.adjoin k T = ⊤)
    (hTS : T ⊆ Subfield.closure (((⨆ l, p l).toSubalgebra (Submodule.mem_iSup_of_mem 0 h1)
      (Desingularization.Families.TranscendentalPowers.mul_mem_iSup_of_mul_mem hmul)) : Set K)) :
    ∀ x : K, ∃ a ∈ ⨆ l, p l, ∃ b ∈ ⨆ l, p l, b ≠ 0 ∧ x = a / b :=
  Desingularization.Families.TranscendentalPowers.exists_eq_div_of_adjoin_eq_top_of_subset_closure _ T hT hTS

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
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def weightSubmodule (i : K →ₐ[k] K') (μ : K') (n : ℤ) : Submodule k K' :=
  (Submodule.span i.fieldRange {μ ^ n}).restrictScalars k

theorem mem_weightSubmodule (i : K →ₐ[k] K') (μ : K') (n : ℤ) (x : K') : x ∈ weightSubmodule i μ n ↔ HasPowerWeight i μ n x := by
  unfold weightSubmodule HasPowerWeight
  rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 a.2
    exact ⟨g, by rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hg]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨i g, AlgHom.mem_fieldRange.2 ⟨g, rfl⟩⟩, ?_⟩
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]

variable (i : K →ₐ[k] K') (μ : K')

theorem mul_mem_weightSubmodule_add (hμ0 : μ ≠ 0) (a b : ℤ) (x y : K') (hx : x ∈ weightSubmodule i μ a) (hy : y ∈ weightSubmodule i μ b) :
    x * y ∈ weightSubmodule i μ (a + b) := by
  rw [mem_weightSubmodule] at *
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hμ0]; ring⟩

theorem inv_mem_weightSubmodule_neg (a : ℤ) (x : K') (hx : x ∈ weightSubmodule i μ a) : x⁻¹ ∈ weightSubmodule i μ (-a) := by
  rw [mem_weightSubmodule] at *
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

theorem one_mem_weightSubmodule_zero : (1 : K') ∈ weightSubmodule i μ 0 := by
  rw [mem_weightSubmodule]; exact ⟨1, by simp⟩

theorem iSupIndep_weightSubmodule (hμ : Transcendental i.fieldRange μ) : iSupIndep (weightSubmodule i μ) :=
  iSupIndep_restrictScalars (Desingularization.Families.TranscendentalPowers.linearIndependent_zpow_of_transcendental μ hμ).iSupIndep_span_singleton

theorem ne_zero_of_transcendental (hμ : Transcendental i.fieldRange μ) : μ ≠ 0 := fun h => hμ (h ▸ isAlgebraic_zero)

noncomputable def gradingByPowers (hμ : Transcendental i.fieldRange μ)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => μ)) = ⊤) : Desingularization.LogRegularModels.TorusGrading k K' 1 where
  pc l := weightSubmodule i μ (l 0)
  one := one_mem_weightSubmodule_zero i μ
  mul l l' x y hx hy := mul_mem_weightSubmodule_add i μ (ne_zero_of_transcendental i μ hμ) _ _ x y hx hy
  inv l x hx := inv_mem_weightSubmodule_neg i μ _ x hx
  indep := (iSupIndep_weightSubmodule i μ hμ).comp (f := fun l : Fin 1 → ℤ => l 0) (fun l l' h => funext fun j => by
    rw [Subsingleton.elim j 0]; exact h)
  frac := by
    refine exists_eq_div_mem_iSup_of_mul_mem (fun l : Fin 1 → ℤ => weightSubmodule i μ (l 0)) (one_mem_weightSubmodule_zero i μ)
      (fun l l' x y hx hy => mul_mem_weightSubmodule_add i μ (ne_zero_of_transcendental i μ hμ) _ _ x y hx hy) _ hgen ?_
    rintro x hx
    apply Subfield.subset_closure
    rcases hx with ⟨g, rfl⟩ | ⟨_, rfl⟩
    · refine Submodule.mem_iSup_of_mem (fun _ => 0) ?_
      rw [mem_weightSubmodule]; exact ⟨g, by simp⟩
    · refine Submodule.mem_iSup_of_mem (fun _ => 1) ?_
      rw [mem_weightSubmodule]; exact ⟨1, by simp⟩

theorem gradingByPowers_component (hμ : Transcendental i.fieldRange μ)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => μ)) = ⊤) (l : Fin 1 → ℤ) :
    ((gradingByPowers i μ hμ hgen).pc l : Set K') = {x | HasPowerWeight i μ (l 0) x} := by
  ext x; exact mem_weightSubmodule i μ (l 0) x
end
end Desingularization.LogResolution.Torification.WeightGrading
