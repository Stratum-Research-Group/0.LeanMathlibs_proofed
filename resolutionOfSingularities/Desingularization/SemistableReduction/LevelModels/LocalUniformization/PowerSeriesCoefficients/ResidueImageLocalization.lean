import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_span {R : Subalgebra vk.integer K} {T : Set K} {c y : K} (hc : c ∈ R) (hy : y ∈ span R T) :
    c * y ∈ span R T := (Submodule.span R T).smul_mem (⟨c, hc⟩ : R) hy

theorem mem_span_singleton {S : Subalgebra vk.integer K} {n f : K} :
    f ∈ span S {n} ↔ ∃ a ∈ S, f = a * n := by
  simp only [span, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem span_subset_radical {S S' : Subalgebra vk.integer K} (hle : S ≤ S') {n : K} {I : Set K}
    (hI : I ⊆ radical S {n}) (hn : n ∈ S) : span S' I ⊆ radical S' {n} := by
  classical
  let n' : S' := ⟨n, hle hn⟩
  let J : Ideal S' := (Ideal.span {n'}).radical
  have key : ∀ f : S', f ∈ J ↔ (f : K) ∈ radical S' {n} := by
    intro f
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨f.2, m, mem_span_singleton.2 ⟨a, a.2, ?_⟩⟩
      have := congrArg (fun x : S' => (x : K)) ha
      simpa [n'] using this.symm
    · rintro ⟨_, m, hm⟩
      obtain ⟨a, ha, he⟩ := mem_span_singleton.1 hm
      refine ⟨m, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, Subtype.ext ?_⟩⟩
      simp [n', he]
  intro f hf
  simp only [span, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxS, m, hm⟩ := hI hx
    obtain ⟨a, ha, he⟩ := mem_span_singleton.1 hm
    exact ⟨hle hxS, m, mem_span_singleton.2 ⟨a, hle ha, he⟩⟩
  | zero => exact ⟨S'.zero_mem, 1, mem_span_singleton.2 ⟨0, S'.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy =>
    have := J.add_mem ((key ⟨x, hx.1⟩).2 hx) ((key ⟨y, hy.1⟩).2 hy)
    simpa using (key _).1 this
  | smul a x _ hx =>
    have := J.mul_mem_left a ((key ⟨x, hx.1⟩).2 hx)
    simpa [Subalgebra.smul_def] using (key _).1 this

end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K')

theorem mem_residueImage {R : Subalgebra vk.integer K} (hR : R ≤ ξ) {s : K} (hs : s ∈ R) : ρ ⟨s, hR hs⟩ ∈ residueImage ρ R :=
  ⟨⟨s, hR hs⟩, hs, rfl⟩

theorem exists_mem_of_mem_residueImage {R : Subalgebra vk.integer K} {y : K'} (hy : y ∈ residueImage ρ R) : ∃ s : ξ, (s : K) ∈ R ∧ ρ s = y := by
  obtain ⟨s, hs, rfl⟩ := hy
  exact ⟨s, hs, rfl⟩

theorem isUnitIn_residueImage (hres : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hR : R ≤ ξ) {s : K} (hs : IsUnitIn R s) :
    IsUnitIn (residueImage ρ R) (ρ ⟨s, hR hs.1⟩) := by
  have hsξ : IsUnitIn ξ s := ⟨hR hs.1, hs.2.1, hR hs.2.2⟩
  refine ⟨mem_residueImage ρ hR hs.1, fun h0 => ((hres.2 _).1 h0) hsξ, ?_⟩
  have e : (ρ ⟨s, hR hs.1⟩)⁻¹ = ρ ⟨s⁻¹, hR hs.2.2⟩ := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [← map_mul, show (⟨s, hR hs.1⟩ * ⟨s⁻¹, hR hs.2.2⟩ : ξ) = 1 from Subtype.ext (mul_inv_cancel₀ hs.2.1), map_one]
  rw [e]; exact mem_residueImage ρ hR hs.2.2

theorem mem_nonunitsIn_residueImage (hres : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hR : R ≤ ξ) (hloc : IsLocalSubalgebra R) {s : K} (hs : s ∈ nonunitsIn R) :
    ρ ⟨s, hR hs.1⟩ ∈ nonunitsIn (residueImage ρ R) := by
  refine ⟨mem_residueImage ρ hR hs.1, fun hu => hs.2 ?_⟩
  obtain ⟨h, hhR, hh⟩ := exists_mem_of_mem_residueImage ρ hu.2.2
  have h1 : ρ (⟨s, hR hs.1⟩ * h) = 1 := by rw [map_mul, hh, mul_inv_cancel₀ hu.2.1]
  have hsh : s * (h : K) ∈ R := R.mul_mem hs.1 hhR
  have hnot : ¬ IsUnitIn ξ (s * (h : K) - 1) := by
    have := (hres.2 (⟨s, hR hs.1⟩ * h - 1)).1 (by rw [map_sub, h1, map_one, sub_self])
    simpa using this
  rcases hloc (s * h) hsh with hu1 | hu1
  · refine ⟨hs.1, fun h0 => hu1.2.1 (by rw [h0, zero_mul]), ?_⟩
    have : s⁻¹ = h * (s * h)⁻¹ := by
      have hs0 : s ≠ 0 := fun h0 => hu1.2.1 (by rw [h0, zero_mul])
      have hh0 : (h : K) ≠ 0 := fun h0 => hu1.2.1 (by rw [h0, mul_zero])
      field_simp
    rw [this]; exact R.mul_mem hhR hu1.2.2
  · exfalso; apply hnot
    have hu2 : IsUnitIn ξ (1 - s * h) := ⟨hR hu1.1, hu1.2.1, hR hu1.2.2⟩
    refine ⟨ξ.sub_mem (ξ.mul_mem (hR hs.1) h.2) ξ.one_mem, fun h0 => hu2.2.1 (by rw [← neg_sub, h0, neg_zero]), ?_⟩
    rw [← neg_sub, inv_neg]; exact ξ.neg_mem hu2.2.2

theorem isUnitIn_of_dominates_residueImage (hres : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hR : R ≤ ξ) (hloc : IsLocalSubalgebra R) {R' : Subalgebra vk.integer K'}
    (hdom : Dominates R' (residueImage ρ R)) {s : K} (hs : s ∈ R) (hu : IsUnitIn R' (ρ ⟨s, hR hs⟩)) : IsUnitIn R s := by
  by_contra hn
  exact (hdom.2 (mem_nonunitsIn_residueImage ρ hres hR hloc ⟨hs, hn⟩)).2 hu

theorem le_of_residueImage_le_of_dominates (hres : IsResidueMap ξ ρ) {O z R₁ : Subalgebra vk.integer K} {z' R₁' : Subalgebra vk.integer K'}
    (hzO : IsLocalizationOf O z) (hOR : O ≤ R₁) (hR₁ξ : R₁ ≤ ξ) (hR₁loc : IsLocalSubalgebra R₁) (hzξ : z ≤ ξ) (hz'z : residueImage ρ z ≤ z')
    (hz'R : z' ≤ R₁') (hdom : Dominates R₁' (residueImage ρ R₁)) : z ≤ R₁ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hzO.2 x hx
  have hbR : IsUnitIn R₁ b := by
    apply isUnitIn_of_dominates_residueImage ρ hres hR₁ξ hR₁loc hdom (hOR hb)
    have h1 := isUnitIn_residueImage ρ hres hzξ hbu
    exact ⟨hz'R (hz'z h1.1), h1.2.1, hz'R (hz'z h1.2.2)⟩
  rw [div_eq_mul_inv]; exact R₁.mul_mem (hOR ha) hbR.2.2

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
