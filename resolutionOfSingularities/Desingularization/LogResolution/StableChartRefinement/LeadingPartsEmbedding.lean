import Desingularization.LogResolution.StableChartRefinement.ImageInFieldOfHenselization
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {M : ℕ}

theorem map_mem_subalgebra_of_mem_localHenselization [CompleteSpace Ω] {C : ValuationChart (normValuation Ω) K} {b : Fin M → Ω} {B' : Subalgebra k Ω} (H : LocalHenselization.HenselizationSubalgebra κg (normValuation Ω) B')
    (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (hl : IsUniformlyNearId κg σ) (hR : ∀ f ∈ C.R, σ f ∈ H.S) (hb : ∀ i, σ (b i) ∈ H.S) :
    ∀ y ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C b), σ y ∈ H.S := by
  intro y hy
  have hy' : y ∈ localHenselization κg (normValuation Ω) (C.R ⊔ Algebra.adjoin k (range b)) := by
    rw [← LocalHenselization.localHenselization_centerSubalgebra]; exact hy
  have hB : C.R ⊔ Algebra.adjoin k (range b) ≤ H.S.comap (σ : Ω →ₐ[k] Ω) :=
    sup_le (fun f hf => hR f hf) (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hb i))
  have := map_mem_localHenselization_of_isUniformlyNearId H σ hσ hl (fun f hf => hB hf) hy'
  rw [← H.coe] at this; exact this

theorem isCentredPoint_comp_isometry {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (h : IsCentredPoint S x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : IsCentredPoint S ![] ((j : Ω →ₐ[k] Ω).comp π) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  have e : ((j : Ω →ₐ[k] Ω).comp π) f = j (π f) := rfl
  rw [e, hj]; exact h.1 f

theorem isCentredPoint_comp_of_norm_eq {S T : Subalgebra k Ω} {Pt : T →ₐ[k] Ω} (hPt : IsCentredPoint T ![] Pt) (σ : S →ₐ[k] T)
    (hσ : ∀ f : S, ‖((σ f : T) : Ω)‖ = ‖(f : Ω)‖) : IsCentredPoint S ![] (Pt.comp σ) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  have h := hPt.1 (σ f)
  refine ⟨h.1, fun hf => h.2 ?_⟩
  rw [hσ]; exact hf

noncomputable def restrictEquiv (S T : Subalgebra k Ω) (σ : Ω ≃ₐ[k] Ω) (h : ∀ y ∈ S, σ y ∈ T) : S →ₐ[k] T :=
  ((σ : Ω →ₐ[k] Ω).comp S.val).codRestrict T (fun y => h y y.2)

theorem coe_restrictEquiv_apply (S T : Subalgebra k Ω) (σ : Ω ≃ₐ[k] Ω) (h : ∀ y ∈ S, σ y ∈ T) (y : S) :
    ((restrictEquiv S T σ h y : T) : Ω) = σ y := rfl

def leadingPartsEmbedding (N e : ℕ) : Fin (N + N) → Fin ((N + e) + (N + e)) :=
  Fin.append (fun i => Fin.castAdd (N + e) (Fin.castAdd e i)) (fun i => Fin.natAdd (N + e) (Fin.castAdd e i))

theorem leadingPartsEmbedding_injective (N e : ℕ) : Function.Injective (leadingPartsEmbedding N e) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leadingPartsEmbedding, Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h ⊢ <;> omega

theorem isGaussTuple_imageOnBase_append_castAdd (Y : PushedValuation X) {e : ℕ} (a' a'' : Fin (N + e) → Ω)
    (hG : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a' a'') 1) :
    IsGaussTuple (normValuation Ω) (imageOnBase Y) (Fin.append (fun i => a' (Fin.castAdd e i)) (fun i => a'' (Fin.castAdd e i))) 1 := by
  have h := isGaussTuple_comp_of_injective hG (leadingPartsEmbedding_injective N e)
  have e1 : Fin.append a' a'' ∘ leadingPartsEmbedding N e = Fin.append (fun i => a' (Fin.castAdd e i)) (fun i => a'' (Fin.castAdd e i)) := by
    funext i
    induction i using Fin.addCases <;> simp only [Function.comp_apply, leadingPartsEmbedding, Fin.append_left, Fin.append_right]
  have e2 : (1 : Fin ((N + e) + (N + e)) → ℝ≥0) ∘ leadingPartsEmbedding N e = 1 := by funext i; simp
  rw [e1, e2] at h
  exact isGaussTuple_of_forall_mem (φ := imageOnBase Y) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) h

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
