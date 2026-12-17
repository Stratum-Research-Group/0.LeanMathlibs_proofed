import Desingularization.SemistableReduction.WeightedGaussCompletion.SimpleRootFactor
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K]

def topologicalClosure (S : Subfield K) : Subfield K :=
  { S.toSubring.topologicalClosure with
    inv_mem' := fun z hz => by
      change z ∈ closure (S : Set K) at hz
      change z⁻¹ ∈ closure (S : Set K)
      by_cases h0 : z = 0
      · rw [h0, inv_zero]; exact subset_closure S.zero_mem
      · have h := ((continuousAt_inv₀ h0).continuousWithinAt (s := (S : Set K))).mem_closure_image hz
        exact closure_mono (by rintro y ⟨x, hx, rfl⟩; exact S.inv_mem hx) h }

theorem le_topologicalClosure (S : Subfield K) : S ≤ topologicalClosure S := fun _ hx => subset_closure hx

theorem isClosed_topologicalClosure (S : Subfield K) : IsClosed (topologicalClosure S : Set K) := isClosed_closure

theorem isometry_inclusion {S T : Subfield K} (h : S ≤ T) : Isometry (Subfield.inclusion h) :=
  Isometry.of_dist_eq fun _ _ => rfl

theorem denseRange_inclusion_topologicalClosure (S : Subfield K) : DenseRange (Subfield.inclusion (le_topologicalClosure S)) := by
  unfold DenseRange
  rw [Subtype.dense_iff]
  intro x hx
  refine closure_mono ?_ hx
  intro y hy
  exact ⟨⟨y, le_topologicalClosure S hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

variable [CompleteSpace K]

theorem exists_continuous_extension_topologicalClosure (S : Subfield K) (f : S →+* S) (hf : ∀ x, ‖(f x : K)‖ = ‖(x : K)‖) :
    ∃ F : topologicalClosure S →+* topologicalClosure S, Continuous F ∧ (∀ x, ‖(F x : K)‖ = ‖(x : K)‖) ∧
      ∀ a : S, (F (Subfield.inclusion (le_topologicalClosure S) a) : K) = f a := by
  have : CompleteSpace (topologicalClosure S) := (isClosed_topologicalClosure S).completeSpace_coe
  have ue : IsUniformInducing (Subfield.inclusion (le_topologicalClosure S)) :=
    (isometry_inclusion _).isUniformInducing
  have dr := denseRange_inclusion_topologicalClosure S
  have fiso : Isometry ((Subfield.inclusion (le_topologicalClosure S)).comp f) :=
    Isometry.of_dist_eq fun x y => by
      simp only [dist_eq_norm]
      change ‖(f x : K) - f y‖ = ‖(x : K) - y‖
      rw [← Subfield.coe_sub, ← map_sub, hf, Subfield.coe_sub]
  have uc := fiso.uniformContinuous
  have hc := (uniformContinuous_uniformly_extend ue dr uc).continuous
  have key : ∀ a : S, (IsDenseInducing.extendRingHom ue dr uc) (Subfield.inclusion (le_topologicalClosure S) a) =
      ((Subfield.inclusion (le_topologicalClosure S)).comp f) a := fun a =>
    IsDenseInducing.extend_eq (ue.isDenseInducing dr) uc.continuous a
  refine ⟨IsDenseInducing.extendRingHom ue dr uc, hc, fun x => ?_, fun a => ?_⟩
  · refine DenseRange.induction_on dr x (isClosed_eq (continuous_norm.comp
      (continuous_subtype_val.comp hc)) (continuous_norm.comp continuous_subtype_val)) fun a => ?_
    rw [key a]
    exact hf a
  · rw [key a]
    rfl

theorem topologicalClosure_ext_of_continuous (S : Subfield K) {φ ψ : topologicalClosure S → topologicalClosure S} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ a : S, φ (Subfield.inclusion (le_topologicalClosure S) a) = ψ (Subfield.inclusion (le_topologicalClosure S) a)) :
    φ = ψ :=
  (denseRange_inclusion_topologicalClosure S).equalizer hφ hψ (funext h)

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
