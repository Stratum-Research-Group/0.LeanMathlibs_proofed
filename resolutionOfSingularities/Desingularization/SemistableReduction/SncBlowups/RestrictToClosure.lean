import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfRegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {B ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

def restrictTo (ρ : ξ →ₐ[k] K') (h : B ≤ ξ) : B →ₐ[k] K' := ρ.comp (Subalgebra.inclusion h)

theorem restrictTo_apply (h : B ≤ ξ) (b : B) : restrictTo ρ h b = ρ ⟨b, h b.2⟩ := rfl

theorem mem_residueImage_iff (h : B ≤ ξ) {z : K'} : z ∈ residueImage ρ B ↔ ∃ b : B, restrictTo ρ h b = z := by
  unfold residueImage; rw [Subalgebra.mem_map]; constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨Subalgebra.inclusion h b, b.2, rfl⟩

theorem restrictTo_mem_residueImage (h : B ≤ ξ) (b : B) : restrictTo ρ h b ∈ residueImage ρ B := (mem_residueImage_iff h).2 ⟨b, rfl⟩

theorem restrictTo_eq_zero_iff (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) : restrictTo ρ h b = 0 ↔ (b : K) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  rw [restrictTo_apply, hρ.2]; exact ⟨fun hn => ⟨h b.2, hn⟩, fun hn => hn.2⟩

theorem mem_closureIdeal_iff (h : B ≤ ξ) {f : K} : f ∈ closureIdeal ξ B ↔ f ∈ B ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ :=
  ⟨fun hf => ⟨hf.1, hf.2 h⟩, fun hf => ⟨hf.1, fun _ => hf.2⟩⟩

theorem closureIdeal_subset_nonUnits (h : B ≤ ξ) : closureIdeal ξ B ⊆ Desingularization.LogRegularModels.nonUnits B := fun _ hf =>
  ⟨hf.1, fun hu => (hf.2 h).2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono h hu)⟩

theorem isUnitIn_of_isUnitIn_restrictTo (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B)
    (hu : Desingularization.LogRegularModels.IsUnitIn (residueImage ρ B) (restrictTo ρ h b)) : Desingularization.LogRegularModels.IsUnitIn B b := by
  obtain ⟨g, hg⟩ := (mem_residueImage_iff h).1 hu.2.2
  have h1 : restrictTo ρ h (1 - b * g) = 0 := by
    rw [map_sub, map_mul, hg, map_one, mul_inv_cancel₀ hu.2.1, sub_self]
  have h2 : ((1 - b * g : B) : K) ∈ Desingularization.LogRegularModels.nonUnits B :=
    closureIdeal_subset_nonUnits h ((mem_closureIdeal_iff h).2 ⟨(1 - b * g).2, (restrictTo_eq_zero_iff hρ h _).1 h1⟩)
  have h3 : Desingularization.LogRegularModels.IsUnitIn B ((b : K) * g) := by
    rcases hB _ h2.1 with h4 | h4
    · exact absurd h4 h2.2
    · simpa using h4
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left h3 b.2 g.2

theorem isUnitIn_restrictTo (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) (hu : Desingularization.LogRegularModels.IsUnitIn B b) :
    Desingularization.LogRegularModels.IsUnitIn (residueImage ρ B) (restrictTo ρ h b) := by
  have hb' : (⟨(b : K)⁻¹, hu.2.2⟩ : B) * b = 1 := Subtype.ext (inv_mul_cancel₀ hu.2.1)
  have e : restrictTo ρ h ⟨(b : K)⁻¹, hu.2.2⟩ * restrictTo ρ h b = 1 := by rw [← map_mul, hb', map_one]
  refine ⟨restrictTo_mem_residueImage h b, fun h0 => ?_, ?_⟩
  · rw [h0, mul_zero] at e; exact zero_ne_one e
  · rw [inv_eq_of_mul_eq_one_left e]; exact restrictTo_mem_residueImage h _

theorem mem_nonUnits_of_restrictTo_mem_nonUnits (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) (hn : restrictTo ρ h b ∈ Desingularization.LogRegularModels.nonUnits (residueImage ρ B)) :
    (b : K) ∈ Desingularization.LogRegularModels.nonUnits B := ⟨b.2, fun hu => hn.2 (isUnitIn_restrictTo hρ h b hu)⟩

theorem restrictTo_mem_nonUnits (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) (hn : (b : K) ∈ Desingularization.LogRegularModels.nonUnits B) :
    restrictTo ρ h b ∈ Desingularization.LogRegularModels.nonUnits (residueImage ρ B) := ⟨restrictTo_mem_residueImage h b, fun hu => hn.2 (isUnitIn_of_isUnitIn_restrictTo hB hρ h b hu)⟩

theorem exists_preimage_of_mem_spanIn_image (h : B ≤ ξ) (T : Set B) {z : K'} (hz : z ∈ Desingularization.LogRegularModels.spanIn (residueImage ρ B) (restrictTo ρ h '' T)) :
    ∃ g : B, (g : K) ∈ Desingularization.LogRegularModels.spanIn B ((↑) '' T) ∧ restrictTo ρ h g = z := by
  unfold Desingularization.LogRegularModels.spanIn at hz ⊢
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨t, Submodule.subset_span ⟨t, ht, rfl⟩, rfl⟩
  | zero => exact ⟨0, by simp, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, h1, e1⟩ := hx; obtain ⟨g2, h2, e2⟩ := hy
    refine ⟨g1 + g2, ?_, by rw [map_add, e1, e2]⟩
    have := Submodule.add_mem _ h1 h2
    push_cast; exact this
  | smul s x _ hx =>
    obtain ⟨g1, h1, e1⟩ := hx
    obtain ⟨b, hb⟩ := (mem_residueImage_iff h).1 s.2
    refine ⟨b * g1, ?_, ?_⟩
    · have := Submodule.smul_mem _ b h1
      rw [Subalgebra.smul_def] at this; push_cast; exact this
    · rw [map_mul, hb, e1]; rfl

theorem coe_aeval {σ : Type*} (g : σ → B) (p : MvPolynomial σ k) :
    ((MvPolynomial.aeval g p : B) : K) = MvPolynomial.aeval (fun i => (g i : K)) p :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval g B.val) p

theorem restrictTo_aeval (h : B ≤ ξ) {σ : Type*} (g : σ → B) (p : MvPolynomial σ k) :
    restrictTo ρ h (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i => restrictTo ρ h (g i)) p :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval g (restrictTo ρ h)) p
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
