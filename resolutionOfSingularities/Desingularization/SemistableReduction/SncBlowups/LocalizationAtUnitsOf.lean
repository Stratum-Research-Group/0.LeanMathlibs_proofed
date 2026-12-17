import Desingularization.SemistableReduction.SncBlowups.WeightedBlowupChart
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem map_mk_add {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a + b ∈ ξ) :
    ρ ⟨a + b, h⟩ = ρ ⟨a, ha⟩ + ρ ⟨b, hb⟩ := by rw [← map_add]; rfl

theorem map_mk_mul {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a * b ∈ ξ) :
    ρ ⟨a * b, h⟩ = ρ ⟨a, ha⟩ * ρ ⟨b, hb⟩ := by rw [← map_mul]; rfl

theorem map_mk_sub {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a - b ∈ ξ) :
    ρ ⟨a - b, h⟩ = ρ ⟨a, ha⟩ - ρ ⟨b, hb⟩ := by rw [← map_sub]; rfl

theorem map_mk_eq_of_sub_mem_nonUnits (hρ : IsResidueMap ξ ρ) {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a - b ∈ Desingularization.LogRegularModels.nonUnits ξ) :
    ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ := by
  have := map_eq_zero_of_not_isUnitIn hρ (b := ⟨a - b, ξ.sub_mem ha hb⟩) h.2
  rw [map_mk_sub ha hb] at this; exact sub_eq_zero.1 this

theorem isUnitIn_residueImage (hρ : IsResidueMap ξ ρ) {B : Subalgebra k K} (hBξ : B ≤ ξ) {w : ξ} (hw : Desingularization.LogRegularModels.IsUnitIn B (w : K)) :
    Desingularization.LogRegularModels.IsUnitIn (residueImage ρ B) (ρ w) := by
  refine ⟨mem_residueImage.2 ⟨w, hw.1, rfl⟩, map_ne_zero_of_isUnitIn hρ (isUnitIn_of_le hBξ hw), ?_⟩
  have hwi : (w : K)⁻¹ ∈ ξ := hBξ hw.2.2
  have h1 : ρ ⟨(w : K)⁻¹, hwi⟩ * ρ w = 1 := by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (inv_mul_cancel₀ hw.2.1)
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact mem_residueImage.2 ⟨_, hw.2.2, rfl⟩

theorem isLocalSubalgebra_residueImage (hρ : IsResidueMap ξ ρ) {B : Subalgebra k K} (hBξ : B ≤ ξ) (hBl : IsLocalSubalgebra B) : IsLocalSubalgebra (residueImage ρ B) := by
  intro z hz
  obtain ⟨w, hwB, rfl⟩ := mem_residueImage.1 hz
  rcases hBl w hwB with h | h
  · exact Or.inl (isUnitIn_residueImage hρ hBξ h)
  · right
    have h' : Desingularization.LogRegularModels.IsUnitIn B ((1 - w : ξ) : K) := by push_cast; exact h
    have := isUnitIn_residueImage hρ hBξ h'
    rwa [map_sub, map_one] at this
end

theorem map_mem_adjoin_of_mem_blowupChart {O ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ) {Jset : Set K}
    (hJO : Jset ⊆ O) {j : ξ} (hj : Desingularization.LogRegularModels.IsUnitIn ξ (j : K)) {s : ℕ} {φ : ξ} (hφ : Desingularization.LogRegularModels.IsUnitIn ξ (φ : K)) {ICL : Set K'}
    (hJ : ∀ f ∈ Jset, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈ ICL) (hO1ξ : blowupChart O Jset (j : K) ≤ ξ) :
    ∀ n ∈ blowupChart O Jset (j : K), ∀ hn : n ∈ ξ, ρ ⟨n, hn⟩ ∈
      Algebra.adjoin k ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' ICL) := by
  set D := Algebra.adjoin k ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' ICL)
  have hOD : ∀ z (hz : z ∈ O), ρ ⟨z, hOξ hz⟩ ∈ D := fun z hz =>
    Algebra.subset_adjoin (Or.inl (mem_residueImage.2 ⟨_, hz, rfl⟩))
  have hspO : ((Submodule.span O Jset : Submodule O K) : Set K) ⊆ O := spanIn_subset_of_subset hJO
  have hdivξ : ∀ z ∈ O, z / j ∈ ξ := fun z hz => by rw [div_eq_mul_inv]; exact ξ.mul_mem (hOξ hz) hj.2.2
  have hρj := map_ne_zero_of_isUnitIn hρ hj
  have hρφ : ρ φ ^ s ≠ 0 := pow_ne_zero _ (map_ne_zero_of_isUnitIn hρ hφ)
  have hsp : ∀ f ∈ Submodule.span O Jset, ∀ h : f / j ∈ ξ, ρ ⟨f / j, h⟩ ∈ D := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      intro h
      have hfξ : f ∈ ξ := hOξ (hJO hf)
      have e1 := map_div_of_isUnitIn hρ (a := ⟨f, hfξ⟩) (b := j) (w := ⟨f / j, h⟩) hj rfl
      rw [e1]
      have e2 : ρ ⟨f, hfξ⟩ / ρ j = ρ φ ^ s * (ρ ⟨f, hfξ⟩ / ρ φ ^ s) / ρ j := by field_simp
      rw [e2]; exact Algebra.subset_adjoin (Or.inr ⟨_, hJ f hf hfξ, rfl⟩)
    | zero =>
      intro h
      have : (⟨0 / (j : K), h⟩ : ξ) = 0 := Subtype.ext (zero_div _)
      rw [this, map_zero]; exact D.zero_mem
    | add x y hx hy a b =>
      intro h
      have hx' := hdivξ x (hspO hx)
      have hy' := hdivξ y (hspO hy)
      have : (⟨(x + y) / j, h⟩ : ξ) = ⟨x / j, hx'⟩ + ⟨y / j, hy'⟩ := Subtype.ext (add_div _ _ _)
      rw [this, map_add]; exact D.add_mem (a hx') (b hy')
    | smul r x hx a =>
      intro h
      have hx' := hdivξ x (hspO hx)
      have : (⟨(r • x) / j, h⟩ : ξ) = ⟨r, hOξ r.2⟩ * ⟨x / j, hx'⟩ :=
        Subtype.ext (by simp [Subalgebra.smul_def, mul_div_assoc])
      rw [this, map_mul]; exact D.mul_mem (hOD r r.2) (a hx')
  intro n hn
  induction hn using Algebra.adjoin_induction with
  | mem x hx =>
    intro h
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact hOD x hx
    · exact hsp f hf h
  | algebraMap c =>
    intro h
    have : (⟨algebraMap k K c, h⟩ : ξ) = algebraMap k ξ c := rfl
    rw [this, AlgHom.commutes]; exact D.algebraMap_mem c
  | add x y hx hy a b =>
    intro h
    rw [map_mk_add (hO1ξ hx) (hO1ξ hy)]; exact D.add_mem (a _) (b _)
  | mul x y hx hy a b =>
    intro h
    rw [map_mk_mul (hO1ξ hx) (hO1ξ hy)]; exact D.mul_mem (a _) (b _)

theorem isLocalizationOf_residueImage {O ξ B : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ) (hBξ : B ≤ ξ)
    (hOB : O ≤ B) {Jset : Set K} (hJO : Jset ⊆ O) {j : ξ} (hj : Desingularization.LogRegularModels.IsUnitIn ξ (j : K)) {s : ℕ} {φ : ξ}
    (hφ : Desingularization.LogRegularModels.IsUnitIn ξ (φ : K)) {ICL : Set K'} (hJ : ∀ f ∈ Jset, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈ ICL)
    (hJ' : ∀ h ∈ ICL, ∃ f ∈ Jset, ∃ hf : f ∈ ξ, ρ ⟨f, hf⟩ = ρ φ ^ s * h)
    (hO1B : blowupChart O Jset (j : K) ≤ B)
    (hcl2 : ∀ z ∈ B, ∃ n ∈ blowupChart O Jset (j : K), ∃ s' ∈ blowupChart O Jset (j : K), Desingularization.LogRegularModels.IsUnitIn B s' ∧ z - n / s' ∈ closureIdeal ξ B) :
    IsLocalizationOf (Algebra.adjoin k ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' ICL)) (residueImage ρ B) := by
  have hO1ξ := hO1B.trans hBξ
  constructor
  · refine Algebra.adjoin_le (Set.union_subset (residueImage_mono hOB) ?_)
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨f, hfJ, hf, hfe⟩ := hJ' h hh
    have hfj : f / j ∈ blowupChart O Jset (j : K) :=
      Algebra.subset_adjoin (Or.inr ⟨f, Submodule.subset_span hfJ, rfl⟩)
    refine mem_residueImage.2 ⟨⟨f / j, hO1ξ hfj⟩, hO1B hfj, ?_⟩
    rw [map_div_of_isUnitIn hρ (a := ⟨f, hf⟩) (b := j) hj rfl, hfe]
  · intro z hz
    obtain ⟨w, hwB, rfl⟩ := mem_residueImage.1 hz
    obtain ⟨n, hn, s', hs', hsU, hcl⟩ := hcl2 w hwB
    have hsξ : Desingularization.LogRegularModels.IsUnitIn ξ s' := isUnitIn_of_le hBξ hsU
    have hns : n / s' ∈ ξ := by rw [div_eq_mul_inv]; exact ξ.mul_mem (hO1ξ hn) hsξ.2.2
    refine ⟨ρ ⟨n, hO1ξ hn⟩, map_mem_adjoin_of_mem_blowupChart hρ hOξ hJO hj hφ hJ hO1ξ n hn _, ρ ⟨s', hO1ξ hs'⟩,
      map_mem_adjoin_of_mem_blowupChart hρ hOξ hJO hj hφ hJ hO1ξ s' hs' _, isUnitIn_residueImage hρ hBξ (w := ⟨s', hO1ξ hs'⟩) hsU, ?_⟩
    have e1 : ρ w = ρ ⟨n / s', hns⟩ := by
      have := map_mk_eq_of_sub_mem_nonUnits hρ (ρ := ρ) w.2 hns ((mem_closureIdeal hBξ).1 hcl).2
      exact this
    rw [e1, map_div_of_isUnitIn hρ (a := ⟨n, hO1ξ hn⟩) (b := ⟨s', hO1ξ hs'⟩) hsξ rfl]

theorem isUnitIn_one (B : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn B 1 := ⟨B.one_mem, one_ne_zero, by rw [inv_one]; exact B.one_mem⟩

def localizationAtUnitsOf (B A : Subalgebra k K) : Subalgebra k K where
  carrier := {z | ∃ n ∈ A, ∃ s ∈ A, Desingularization.LogRegularModels.IsUnitIn B s ∧ z = n / s}
  mul_mem' := by
    rintro _ _ ⟨n, hn, s, hs, hsU, rfl⟩ ⟨n', hn', s', hs', hsU', rfl⟩
    exact ⟨n * n', A.mul_mem hn hn', s * s', A.mul_mem hs hs', isUnitIn_mul hsU hsU', by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨n, hn, s, hs, hsU, rfl⟩ ⟨n', hn', s', hs', hsU', rfl⟩
    exact ⟨n * s' + s * n', A.add_mem (A.mul_mem hn hs') (A.mul_mem hs hn'), s * s', A.mul_mem hs hs',
      isUnitIn_mul hsU hsU', by rw [div_add_div _ _ hsU.2.1 hsU'.2.1]⟩
  algebraMap_mem' c := ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem, isUnitIn_one B, by rw [div_one]⟩

theorem localizationAtUnitsOf_le {B A : Subalgebra k K} (h : A ≤ B) : localizationAtUnitsOf B A ≤ B := by
  rintro _ ⟨n, hn, s, hs, hsU, rfl⟩
  rw [div_eq_mul_inv]; exact B.mul_mem (h hn) hsU.2.2

theorem le_localizationAtUnitsOf {B A : Subalgebra k K} : A ≤ localizationAtUnitsOf B A := fun z hz =>
  ⟨z, hz, 1, A.one_mem, isUnitIn_one B, by rw [div_one]⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
