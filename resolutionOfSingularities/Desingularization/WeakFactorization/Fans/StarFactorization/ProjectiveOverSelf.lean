import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Fans.StarFactorization

open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem linearIndependent_toRatVec_basis (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) :
    LinearIndependent ℚ (fun i => toRatVec (b i)) := by
  have hZ : LinearIndependent ℤ (fun i => toRatVec (b i)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hb := b.linearIndependent
    rw [linearIndependent_iff'] at hb
    apply hb s g _ i hi
    funext j
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.zero_apply, toRatVec, zsmul_eq_mul, Pi.mul_apply,
      Pi.intCast_apply] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast hj
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp hZ

theorem linearIndependent_toRatVec_of_subset_basis (σ : Finset (Fin m → ℤ)) (b : Module.Basis (Fin m) ℤ (Fin m → ℤ))
    (hσ : (σ : Set (Fin m → ℤ)) ⊆ Set.range b) :
    LinearIndependent ℚ (fun v : (σ : Set (Fin m → ℤ)) => toRatVec (v : Fin m → ℤ)) := by
  have h1 := linearIndependent_toRatVec_basis b
  choose f hf using fun v : (σ : Set (Fin m → ℤ)) => hσ v.2
  have hinj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    rw [← hf v, ← hf w, h]
  have h2 := h1.comp f hinj
  convert h2 using 1
  funext v
  simp [Function.comp, hf v]

theorem subset_of_cone_subset (Δ : RegularFan m) (σ τ : Finset (Fin m → ℤ)) (hσ : σ ∈ Δ.cones)
    (hτ : τ ∈ Δ.cones) (h : rationalCone σ ⊆ rationalCone τ) : σ ⊆ τ := by
  intro v hv
  by_contra hvτ
  obtain ⟨b, hb⟩ := Δ.unimodular σ hσ
  have hlin := linearIndependent_toRatVec_of_subset_basis σ b hb
  have hmem : toRatVec v ∈ rationalCone σ := by
    refine ⟨fun w => if w = v then 1 else 0, fun w => by by_cases hw : w = v <;> simp [hw], ?_⟩
    rw [Finset.sum_eq_single v]
    · funext i; simp [toRatVec]
    · intro w _ hw; simp [hw]
    · intro hv'; exact absurd hv hv'
  have h2 : toRatVec v ∈ rationalCone (σ ∩ τ) := by
    rw [← Δ.cone_inter σ hσ τ hτ]
    exact ⟨hmem, h hmem⟩
  obtain ⟨c, -, hc⟩ := h2
  apply hlin.notMem_span_image (s := {w | (w : Fin m → ℤ) ∈ τ}) (x := ⟨v, Finset.mem_coe.mpr hv⟩)
    (by simpa using hvτ)
  show toRatVec v ∈ _
  rw [hc]
  apply Submodule.sum_mem
  intro w hw
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_inter.mp hw).1⟩, (Finset.mem_inter.mp hw).2, rfl⟩

theorem projOver_self : ProjectiveOverSelf := by
  intro m Δ₀
  refine ⟨fun _ => 0, ?_⟩
  intro σ₀ hσ₀ σ hσ hsub hcard
  have hss := subset_of_cone_subset Δ₀ σ σ₀ hσ hσ₀ hsub
  have heq : σ = σ₀ := Finset.eq_of_subset_of_card_le hss (le_of_eq hcard.symm)
  subst heq
  refine ⟨0, fun x hx => ⟨by simp, ?_⟩⟩
  simp [hx]

end Desingularization.WeakFactorization.Fans.StarFactorization
