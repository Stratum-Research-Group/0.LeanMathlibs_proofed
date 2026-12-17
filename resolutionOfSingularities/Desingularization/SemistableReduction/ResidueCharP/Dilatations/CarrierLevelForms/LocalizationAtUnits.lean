import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartAlgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem residueMap_add {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a + b ∈ ξ) :
    ρ ⟨a + b, h⟩ = ρ ⟨a, ha⟩ + ρ ⟨b, hb⟩ := by rw [← map_add]; rfl

theorem residueMap_mul {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a * b ∈ ξ) :
    ρ ⟨a * b, h⟩ = ρ ⟨a, ha⟩ * ρ ⟨b, hb⟩ := by rw [← map_mul]; rfl

theorem residueMap_sub {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a - b ∈ ξ) :
    ρ ⟨a - b, h⟩ = ρ ⟨a, ha⟩ - ρ ⟨b, hb⟩ := by rw [← map_sub]; rfl

theorem residueMap_eq_of_sub_mem_nonunitsIn (hρ : IsResidueMap ξ ρ) {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a - b ∈ nonunitsIn ξ) :
    ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ := by
  have := residueMap_eq_zero_of_not_isUnitIn hρ (b := ⟨a - b, ξ.sub_mem ha hb⟩) h.2
  rw [residueMap_sub ha hb] at this
  exact sub_eq_zero.1 this

theorem isUnitIn_residueImage_residueMap (hρ : IsResidueMap ξ ρ) {B : Subalgebra vk.integer K} (hBξ : B ≤ ξ) {w : ξ} (hw : IsUnitIn B (w : K)) :
    IsUnitIn (residueImage ρ B) (ρ w) := by
  refine ⟨mem_residueImage_iff.2 ⟨w, hw.1, rfl⟩, residueMap_ne_zero_of_isUnitIn hρ (isUnitIn_of_le hBξ hw), ?_⟩
  have hwi : (w : K)⁻¹ ∈ ξ := hBξ hw.2.2
  have h1 : ρ ⟨(w : K)⁻¹, hwi⟩ * ρ w = 1 := by
    rw [← map_mul, ← map_one ρ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hw.2.1)
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact mem_residueImage_iff.2 ⟨_, hw.2.2, rfl⟩

theorem isLocalSubalgebra_residueImage (hρ : IsResidueMap ξ ρ) {B : Subalgebra vk.integer K} (hBξ : B ≤ ξ) (hBl : IsLocalSubalgebra B) : IsLocalSubalgebra (residueImage ρ B) := by
  intro z hz
  obtain ⟨w, hwB, rfl⟩ := mem_residueImage_iff.1 hz
  rcases hBl w hwB with h | h
  · exact Or.inl (isUnitIn_residueImage_residueMap hρ hBξ h)
  · right
    have h' : IsUnitIn B ((1 - w : ξ) : K) := by push_cast; exact h
    have := isUnitIn_residueImage_residueMap hρ hBξ h'
    rwa [map_sub, map_one] at this
end

theorem residueMap_mem_adjoin_of_mem_adjoinQuotientsSpan {O ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ) {Jset : Set K}
    (hJO : Jset ⊆ O) {j : ξ} (hj : IsUnitIn ξ (j : K)) {s : ℕ} {φ : ξ} (hφ : IsUnitIn ξ (φ : K)) {quotientResidues : Set K'}
    (hJ : ∀ f ∈ Jset, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈ quotientResidues) (hO1ξ : adjoinQuotientsSpan O Jset (j : K) ≤ ξ) :
    ∀ n ∈ adjoinQuotientsSpan O Jset (j : K), ∀ hn : n ∈ ξ, ρ ⟨n, hn⟩ ∈
      Algebra.adjoin vk.integer ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' quotientResidues) := by
  set D := Algebra.adjoin vk.integer ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' quotientResidues)
  have hOD : ∀ z (hz : z ∈ O), ρ ⟨z, hOξ hz⟩ ∈ D := fun z hz =>
    Algebra.subset_adjoin (Or.inl (mem_residueImage_iff.2 ⟨_, hz, rfl⟩))
  have hspO : ((Submodule.span O Jset : Submodule O K) : Set K) ⊆ O := span_subset_of_subset hJO
  have hdivξ : ∀ z ∈ O, z / j ∈ ξ := fun z hz => by
    rw [div_eq_mul_inv]; exact ξ.mul_mem (hOξ hz) hj.2.2
  have hρj := residueMap_ne_zero_of_isUnitIn hρ hj
  have hρφ : ρ φ ^ s ≠ 0 := pow_ne_zero _ (residueMap_ne_zero_of_isUnitIn hρ hφ)
  have hsp : ∀ f ∈ Submodule.span O Jset, ∀ h : f / j ∈ ξ, ρ ⟨f / j, h⟩ ∈ D := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      intro h
      have hfξ : f ∈ ξ := hOξ (hJO hf)
      have e1 := residueMap_div hρ (a := ⟨f, hfξ⟩) (b := j) (w := ⟨f / j, h⟩) hj rfl
      rw [e1]
      have e2 : ρ ⟨f, hfξ⟩ / ρ j = ρ φ ^ s * (ρ ⟨f, hfξ⟩ / ρ φ ^ s) / ρ j := by field_simp
      rw [e2]
      exact Algebra.subset_adjoin (Or.inr ⟨_, hJ f hf hfξ, rfl⟩)
    | zero =>
      intro h
      have : (⟨0 / (j : K), h⟩ : ξ) = 0 := Subtype.ext (zero_div _)
      rw [this, map_zero]
      exact D.zero_mem
    | add x y hx hy a b =>
      intro h
      have hx' := hdivξ x (hspO hx)
      have hy' := hdivξ y (hspO hy)
      have : (⟨(x + y) / j, h⟩ : ξ) = ⟨x / j, hx'⟩ + ⟨y / j, hy'⟩ := Subtype.ext (add_div _ _ _)
      rw [this, map_add]
      exact D.add_mem (a hx') (b hy')
    | smul r x hx a =>
      intro h
      have hx' := hdivξ x (hspO hx)
      have : (⟨(r • x) / j, h⟩ : ξ) = ⟨r, hOξ r.2⟩ * ⟨x / j, hx'⟩ :=
        Subtype.ext (by simp [Subalgebra.smul_def, mul_div_assoc])
      rw [this, map_mul]
      exact D.mul_mem (hOD r r.2) (a hx')
  intro n hn
  induction hn using Algebra.adjoin_induction with
  | mem x hx =>
    intro h
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact hOD x hx
    · exact hsp f hf h
  | algebraMap c =>
    intro h
    have : (⟨algebraMap vk.integer K c, h⟩ : ξ) = algebraMap vk.integer ξ c := rfl
    rw [this, AlgHom.commutes]
    exact D.algebraMap_mem c
  | add x y hx hy a b =>
    intro h
    rw [residueMap_add (hO1ξ hx) (hO1ξ hy)]
    exact D.add_mem (a _) (b _)
  | mul x y hx hy a b =>
    intro h
    rw [residueMap_mul (hO1ξ hx) (hO1ξ hy)]
    exact D.mul_mem (a _) (b _)

theorem residueImage_isLocalizationOf_adjoin {O ξ B : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ) (hBξ : B ≤ ξ)
    (hOB : O ≤ B) {Jset : Set K} (hJO : Jset ⊆ O) {j : ξ} (hj : IsUnitIn ξ (j : K)) {s : ℕ} {φ : ξ}
    (hφ : IsUnitIn ξ (φ : K)) {quotientResidues : Set K'} (hJ : ∀ f ∈ Jset, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈ quotientResidues)
    (hJ' : ∀ h ∈ quotientResidues, ∃ f ∈ Jset, ∃ hf : f ∈ ξ, ρ ⟨f, hf⟩ = ρ φ ^ s * h)
    (hO1B : adjoinQuotientsSpan O Jset (j : K) ≤ B)
    (hcl2 : ∀ z ∈ B, ∃ n ∈ adjoinQuotientsSpan O Jset (j : K), ∃ s' ∈ adjoinQuotientsSpan O Jset (j : K), IsUnitIn B s' ∧ z - n / s' ∈ closureIdeal ξ B) :
    IsLocalizationOf (Algebra.adjoin vk.integer ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' quotientResidues)) (residueImage ρ B) := by
  have hO1ξ := hO1B.trans hBξ
  constructor
  · refine Algebra.adjoin_le (Set.union_subset (residueImage_mono hOB) ?_)
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨f, hfJ, hf, hfe⟩ := hJ' h hh
    have hfj : f / j ∈ adjoinQuotientsSpan O Jset (j : K) :=
      Algebra.subset_adjoin (Or.inr ⟨f, Submodule.subset_span hfJ, rfl⟩)
    refine mem_residueImage_iff.2 ⟨⟨f / j, hO1ξ hfj⟩, hO1B hfj, ?_⟩
    rw [residueMap_div hρ (a := ⟨f, hf⟩) (b := j) hj rfl, hfe]
  · intro z hz
    obtain ⟨w, hwB, rfl⟩ := mem_residueImage_iff.1 hz
    obtain ⟨n, hn, s', hs', hsU, hcl⟩ := hcl2 w hwB
    have hsξ : IsUnitIn ξ s' := isUnitIn_of_le hBξ hsU
    have hns : n / s' ∈ ξ := by
      rw [div_eq_mul_inv]; exact ξ.mul_mem (hO1ξ hn) hsξ.2.2
    refine ⟨ρ ⟨n, hO1ξ hn⟩, residueMap_mem_adjoin_of_mem_adjoinQuotientsSpan hρ hOξ hJO hj hφ hJ hO1ξ n hn _, ρ ⟨s', hO1ξ hs'⟩,
      residueMap_mem_adjoin_of_mem_adjoinQuotientsSpan hρ hOξ hJO hj hφ hJ hO1ξ s' hs' _, isUnitIn_residueImage_residueMap hρ hBξ (w := ⟨s', hO1ξ hs'⟩) hsU, ?_⟩
    have e1 : ρ w = ρ ⟨n / s', hns⟩ := by
      have := residueMap_eq_of_sub_mem_nonunitsIn hρ (ρ := ρ) w.2 hns ((mem_closureIdeal_iff hBξ).1 hcl).2
      exact this
    rw [e1, residueMap_div hρ (a := ⟨n, hO1ξ hn⟩) (b := ⟨s', hO1ξ hs'⟩) hsξ rfl]

theorem isUnitIn_one (B : Subalgebra vk.integer K) : IsUnitIn B 1 :=
  ⟨B.one_mem, one_ne_zero, by rw [inv_one]; exact B.one_mem⟩

def localizationAtUnits (B A : Subalgebra vk.integer K) : Subalgebra vk.integer K where
  carrier := {z | ∃ n ∈ A, ∃ s ∈ A, IsUnitIn B s ∧ z = n / s}
  mul_mem' := by
    rintro _ _ ⟨n, hn, s, hs, hsU, rfl⟩ ⟨n', hn', s', hs', hsU', rfl⟩
    exact ⟨n * n', A.mul_mem hn hn', s * s', A.mul_mem hs hs', isUnitIn_mul hsU hsU', by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨n, hn, s, hs, hsU, rfl⟩ ⟨n', hn', s', hs', hsU', rfl⟩
    exact ⟨n * s' + s * n', A.add_mem (A.mul_mem hn hs') (A.mul_mem hs hn'), s * s', A.mul_mem hs hs',
      isUnitIn_mul hsU hsU', by rw [div_add_div _ _ hsU.2.1 hsU'.2.1]⟩
  algebraMap_mem' c := ⟨algebraMap vk.integer K c, A.algebraMap_mem c, 1, A.one_mem, isUnitIn_one B, by rw [div_one]⟩

theorem localizationAtUnits_le {B A : Subalgebra vk.integer K} (h : A ≤ B) : localizationAtUnits B A ≤ B := by
  rintro _ ⟨n, hn, s, hs, hsU, rfl⟩
  rw [div_eq_mul_inv]
  exact B.mul_mem (h hn) hsU.2.2

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
