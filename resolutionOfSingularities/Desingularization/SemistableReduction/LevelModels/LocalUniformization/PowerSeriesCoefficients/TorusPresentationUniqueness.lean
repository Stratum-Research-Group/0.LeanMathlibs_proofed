import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationLifting
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra vk.integer K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ :=
  ⟨le_trans h₂.1 h₁.1, fun _ hf => h₁.2 (h₂.2 hf)⟩

theorem span_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) : span R S ⊆ span R' S := by
  intro x hx
  unfold span at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨r.1, h r.2⟩ : R') • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem radical_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {S : Set K} : radical R S ⊆ radical R' S :=
  fun _ hf => ⟨h hf.1, hf.2.choose, span_mono h S hf.2.choose_spec⟩

theorem span_subset_radical_singleton {R : Subalgebra vk.integer K} {n : K} (hn : n ∈ R) {T : Set K} (hT : T ⊆ radical R {n}) :
    span R T ⊆ radical R {n} := by
  let I : Ideal R := Ideal.span {⟨n, hn⟩}
  let P : Submodule R K := Submodule.map (Algebra.linearMap R K) I.radical
  have key : ∀ (f : K) (hf : f ∈ R), f ∈ radical R {n} ↔ (⟨f, hf⟩ : R) ∈ I.radical := by
    intro f hf
    constructor
    · rintro ⟨_, m, hm⟩
      refine ⟨m, ?_⟩
      unfold span at hm
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hm
      obtain ⟨a, ha⟩ := hm
      rw [Ideal.mem_span_singleton']
      refine ⟨a, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, ← ha]
      rfl
    · rintro ⟨m, hm⟩
      refine ⟨hf, m, ?_⟩
      rw [Ideal.mem_span_singleton'] at hm
      obtain ⟨a, ha⟩ := hm
      unfold span
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      have := congrArg Subtype.val ha
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow] at this
      rw [Subalgebra.smul_def]
      exact this
  have hTP : T ⊆ P := by
    intro t ht
    exact ⟨⟨t, (hT ht).1⟩, (key t (hT ht).1).1 (hT ht), rfl⟩
  have hPr : (P : Set K) ⊆ radical R {n} := by
    rintro x ⟨y, hy, rfl⟩
    exact (key (y : K) y.2).2 hy
  intro x hx
  unfold span at hx
  exact hPr ((Submodule.span_le.mpr hTP) hx)

theorem radical_subset_radical_singleton_of_span_subset {R : Subalgebra vk.integer K} {n : K} {I : Set K} (h : span R I ⊆ radical R {n}) :
    radical R I ⊆ radical R {n} := by
  rintro x ⟨hx, a, ha⟩
  obtain ⟨_, b, hb⟩ := h ha
  exact ⟨hx, a * b, by rw [pow_mul]; exact hb⟩

theorem mem_span_of_mem_span_span {R : Subalgebra vk.integer K} {S : Set K} {x : K} (h : x ∈ span R (span R S)) : x ∈ span R S := by
  unfold span at h ⊢
  rwa [Submodule.span_eq] at h

theorem algHom_ext_of_component {j} {L : Type*} [CommRing L] [Algebra k L] (G : TorusGrading vk K j)
    (φ ψ : K →ₐ[k] L) (h : ∀ l, ∀ f ∈ G.pc l, φ f = ψ f) : φ = ψ := by
  have hS : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := fun x hx =>
    Submodule.iSup_induction _ (motive := fun x => φ x = ψ x) hx h (by simp)
      (fun x y hx hy => by simp [hx, hy])
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have h1 : φ b⁻¹ * φ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  have h2 : φ b * ψ b⁻¹ = 1 := by rw [hS b hb, ← map_mul, mul_inv_cancel₀ hb0, map_one]
  have h3 : φ b⁻¹ = ψ b⁻¹ := left_inv_eq_right_inv h1 h2
  rw [div_eq_mul_inv, map_mul, map_mul, h3, hS a ha]

theorem isUnit_prod_one_add_X_pow {N : ℕ} (n : Fin N → ℕ) :
    IsUnit (∏ i : Fin N, (1 + X i : MvPowerSeries (Fin N) K) ^ n i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp

theorem eq_of_isTorusPresentation {j} {G : TorusGrading vk K j} {p p' : LocalPresentation vk K} (hp : IsTorusPresentation G p) (hp' : IsTorusPresentation G p') :
    p = p' := by
  obtain ⟨hT, hε, h, hτ⟩ := hp
  obtain ⟨hT', hε', h', hτ'⟩ := hp'
  cases p with
  | mk N τ id0 T ε fixT =>
  cases p' with
  | mk N' τ' id0' T' ε' fixT' =>
  simp only at h h' hτ hτ' hT hT' hε hε'
  subst h
  subst h'
  subst hT
  subst hT'
  obtain rfl : ε = ε' := funext fun i => (hε i).trans (hε' i).symm
  obtain rfl : τ = τ' := by
    apply algHom_ext_of_component G
    intro l f hf
    have e := hτ l f hf
    have e' := hτ' l f hf
    simp only [Fin.cast_eq_self] at e e'
    exact (isUnit_prod_one_add_X_pow (K := K) _).mul_left_inj.mp (e.trans e'.symm)
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationLifting
