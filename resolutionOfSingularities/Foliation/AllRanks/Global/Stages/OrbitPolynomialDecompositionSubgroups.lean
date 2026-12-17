import Foliation.AllRanks.Global.Stages.QuotientChartReductionLemmas
import Foliation.AllRanks.Global.Stages.AdmissibleOnZ
namespace Foliation.AllRanks.Global.Stages.QuotientChartReduction end Foliation.AllRanks.Global.Stages.QuotientChartReduction

noncomputable section

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Compat.Torification Stages Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.exists_aut_eq_of_fixes_fixedSubalgebra (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E) {B : Subalgebra k E}
    {S0 : Subgroup (E ≃ₐ[K] E)} (hst : ∀ σ ∈ S0, autImage K σ B = B) (τ : E →+* E)
    (hτ : ∀ y ∈ fixedSubalgebra K B S0, τ y = y) {b : E} (hb : b ∈ B) : ∃ σ ∈ S0, τ b = σ b := by
  classical
  have hfin := galoisOrbit_finite K hKE S0 b
  have horbB : ∀ y ∈ hfin.toFinset, y ∈ B := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    obtain ⟨σ, hσ, rfl⟩ := hy
    rw [← hst σ hσ]; exact Subalgebra.mem_map.2 ⟨b, hb, rfl⟩
  have hlift : (∏ y ∈ hfin.toFinset, (X - C y)) ∈ Polynomial.lifts (algebraMap B E) := by
    refine Subsemiring.prod_mem _ (fun y hy => ?_)
    refine (Polynomial.mem_lifts _).2 ⟨X - C ⟨y, horbB y hy⟩, ?_⟩
    simp
  have hcB : ∀ n, (∏ y ∈ hfin.toFinset, (X - C y)).coeff n ∈ B := by
    intro n
    obtain ⟨z, hz⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hlift n
    rw [← hz]; exact z.2
  have hmap : ∀ σ ∈ S0, (∏ y ∈ hfin.toFinset, (X - C y)).map σ.toAlgHom.toRingHom =
      ∏ y ∈ hfin.toFinset, (X - C y) := by
    intro σ hσ
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_nbij' (fun y => σ y) (fun y => σ.symm y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rw [Set.Finite.mem_toFinset] at hy ⊢
      obtain ⟨τ', hτ', rfl⟩ := hy
      exact ⟨σ * τ', S0.mul_mem hσ hτ', rfl⟩
    · intro y hy
      rw [Set.Finite.mem_toFinset] at hy ⊢
      obtain ⟨τ', hτ', rfl⟩ := hy
      exact ⟨σ⁻¹ * τ', S0.mul_mem (S0.inv_mem hσ) hτ', rfl⟩
    · intro y _; simp
    · intro y _; simp
    · intro y _; rfl
  have hcfix : ∀ n, ∀ σ ∈ S0, σ ((∏ y ∈ hfin.toFinset, (X - C y)).coeff n) =
      (∏ y ∈ hfin.toFinset, (X - C y)).coeff n := by
    intro n σ hσ
    have := congrArg (fun p => p.coeff n) (hmap σ hσ)
    simpa [Polynomial.coeff_map] using this
  have hcA : ∀ n, (∏ y ∈ hfin.toFinset, (X - C y)).coeff n ∈ fixedSubalgebra K B S0 :=
    fun n => (mem_fixedSubalgebra_iff K B S0 _).2 ⟨hcB n, hcfix n⟩
  have hτmap : (∏ y ∈ hfin.toFinset, (X - C y)).map τ = ∏ y ∈ hfin.toFinset, (X - C y) := by
    ext n; rw [Polynomial.coeff_map, hτ _ (hcA n)]
  have hev : (∏ y ∈ hfin.toFinset, (X - C y)).eval b = 0 := by
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (i := b)
    · rw [Set.Finite.mem_toFinset]; exact ⟨1, S0.one_mem, rfl⟩
    · simp
  have hev' : (∏ y ∈ hfin.toFinset, (X - C y)).eval (τ b) = 0 := by
    have h1 : ((∏ y ∈ hfin.toFinset, (X - C y)).map τ).eval (τ b) =
        τ ((∏ y ∈ hfin.toFinset, (X - C y)).eval b) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [hτmap] at h1; rw [h1, hev, _root_.map_zero]
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev'
  obtain ⟨y, hy, hy0⟩ := hev'
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨σ, hσ, rfl⟩ := hy
  refine ⟨σ, hσ, ?_⟩
  simpa [sub_eq_zero] using hy0

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.apply_mem_of_fixes_fixedSubalgebra (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E) {B : Subalgebra k E}
    {S0 : Subgroup (E ≃ₐ[K] E)} (hst : ∀ σ ∈ S0, autImage K σ B = B) (τ : E →+* E)
    (hτ : ∀ y ∈ fixedSubalgebra K B S0, τ y = y) {b : E} (hb : b ∈ B) : τ b ∈ B := by
  obtain ⟨σ, hσ, e⟩ := QuotientChartReduction.exists_aut_eq_of_fixes_fixedSubalgebra K hKE hst τ hτ hb
  rw [e, ← hst σ hσ]; exact Subalgebra.mem_map.2 ⟨b, hb, rfl⟩

def _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.autOverFixedField (K F : IntermediateField k E) (σ : E ≃ₐ[K] E) (h : ∀ y ∈ F, σ y = y) : E ≃ₐ[F] E :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => h x x.2)

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.autOverFixedField_apply (K F : IntermediateField k E) (σ : E ≃ₐ[K] E) (h : ∀ y ∈ F, σ y = y) (y : E) :
    QuotientChartReduction.autOverFixedField K F σ h y = σ y := rfl

def _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.autRestrictScalars (K F : IntermediateField k E) (hKF : ∀ y ∈ K, y ∈ F) (τ : E ≃ₐ[F] E) : E ≃ₐ[K] E :=
  AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun x => τ.commutes ⟨(x : E), hKF x x.2⟩)

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.autRestrictScalars_apply (K F : IntermediateField k E) (hKF : ∀ y ∈ K, y ∈ F) (τ : E ≃ₐ[F] E) (y : E) :
    QuotientChartReduction.autRestrictScalars K F hKF τ y = τ y := rfl

def _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.decompositionSubgroupFixing (K F : IntermediateField k E) (R : Subalgebra k E) (P : Set E)
    (hR : ∀ σ : E ≃ₐ[K] E, (∀ y ∈ F, σ y = y) → ∀ y ∈ R, σ y ∈ R) : Subgroup (E ≃ₐ[K] E) where
  carrier := {σ | (∀ y ∈ F, σ y = y) ∧ ∀ y ∈ R, (σ y ∈ P ↔ y ∈ P)}
  mul_mem' := by
    rintro σ τ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun y hy => by rw [AlgEquiv.mul_apply, h3 y hy, h1 y hy], fun y hy => ?_⟩
    rw [AlgEquiv.mul_apply, h2 _ (hR τ h3 y hy), h4 y hy]
  one_mem' := ⟨fun y _ => rfl, fun y _ => Iff.rfl⟩
  inv_mem' := by
    rintro σ ⟨h1, h2⟩
    have hfix : ∀ y ∈ F, σ⁻¹ y = y := fun y hy => by
      conv_lhs => rw [← h1 y hy]
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    refine ⟨hfix, fun y hy => ?_⟩
    have hy' := hR σ⁻¹ hfix y hy
    rw [← h2 _ hy', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.mem_decompositionSubgroupFixing {K F : IntermediateField k E} {R : Subalgebra k E} {P : Set E}
    {hR : ∀ σ : E ≃ₐ[K] E, (∀ y ∈ F, σ y = y) → ∀ y ∈ R, σ y ∈ R} {σ : E ≃ₐ[K] E} :
    σ ∈ QuotientChartReduction.decompositionSubgroupFixing K F R P hR ↔ (∀ y ∈ F, σ y = y) ∧ ∀ y ∈ R, (σ y ∈ P ↔ y ∈ P) := Iff.rfl

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.fixedSubalgebra_decompositionSubgroupFixing (K F : IntermediateField k E) (hKF : ∀ y ∈ K, y ∈ F) (R : Subalgebra k E) (P : Set E)
    (hR : ∀ σ : E ≃ₐ[K] E, (∀ y ∈ F, σ y = y) → ∀ y ∈ R, σ y ∈ R) :
    fixedSubalgebra K R (QuotientChartReduction.decompositionSubgroupFixing K F R P hR) = FieldCriterion.decompositionRing F R P := by
  ext y
  rw [mem_fixedSubalgebra_iff, FieldCriterion.mem_decompositionRing_iff]
  constructor
  · rintro ⟨hyR, hfix⟩
    refine ⟨hyR, fun τ hτ => ?_⟩
    have hmem : QuotientChartReduction.autRestrictScalars K F hKF τ ∈ QuotientChartReduction.decompositionSubgroupFixing K F R P hR :=
      ⟨fun z hz => τ.commutes ⟨z, hz⟩, fun z hz => hτ z hz⟩
    exact hfix _ hmem
  · rintro ⟨hyR, hfix⟩
    refine ⟨hyR, fun σ hσ => ?_⟩
    exact hfix (QuotientChartReduction.autOverFixedField K F σ hσ.1) hσ.2

end Foliation.AllRanks.Global.Stages.QuotientChart
