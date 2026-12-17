import Desingularization.SemistableReduction.InitialFrames.VerticalFiberCoefficients
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section

lemma sphericallyComplete_of_isometry_surjective {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X → Y)
    (he : Isometry e) (hs : Function.Surjective e) (h : Desingularization.AbsorbingWords.SphericallyComplete X) :
    Desingularization.AbsorbingWords.SphericallyComplete Y := by
  intro S hne hpair
  choose g hg using hs
  obtain ⟨x, hx⟩ := h ((fun a => (g a.1, a.2)) '' S) (hne.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨y, hy1, hy2⟩ := hpair a ha b hb
    refine ⟨g y, ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← he.dist_eq, hg, hg]; exact hy1
    · rw [Metric.mem_closedBall, ← he.dist_eq, hg, hg]; exact hy2)
  refine ⟨e x, ?_⟩
  simp only [Set.mem_iInter, Metric.mem_closedBall] at hx ⊢
  intro a ha
  have := hx (g a.1, a.2) ⟨a, ha, rfl⟩
  rw [← hg a.1, he.dist_eq]; exact this

lemma orthonormalPBasis_map_isometry {σ : Type} [Fintype σ] [DecidableEq σ] {K₁ K₂ : Type*} [NormedField K₁]
    [NormedField K₂] {p : ℕ} (e : K₁ ≃+* K₂) (he : ∀ x, ‖e x‖ = ‖x‖) {u : σ → K₁}
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun m => e (u m) := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 (e.symm x)
    refine ⟨fun I => e (a I), ?_⟩
    have := congrArg e ha
    rw [e.apply_symm_apply] at this
    rw [this, map_sum]; simp [map_mul, map_prod, map_pow]
  · have h := hu.2 (fun I => e.symm (a I)) J
    have e1 : ∑ I, (∏ m, e (u m) ^ (I m : ℕ)) * a I ^ p =
        e (∑ I, (∏ m, u m ^ (I m : ℕ)) * e.symm (a I) ^ p) := by
      simp [map_sum, map_mul, map_prod, map_pow]
    refine ⟨?_, fun m => by rw [he]; exact h.2 m⟩
    rw [e1, he]
    have := h.1
    rwa [← he (e.symm (a J)), e.apply_symm_apply] at this

lemma orthonormalPBasis_comp_equiv {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {E : Type*} [NormedField E] {p : ℕ} (e : τ ≃ σ) {u : σ → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (u ∘ e) := by
  let A : (σ → Fin p) ≃ (τ → Fin p) := Equiv.arrowCongr e.symm (Equiv.refl _)
  have hA : ∀ I : σ → Fin p, A I = I ∘ e := fun I => by
    funext m; simp [A, Equiv.arrowCongr_apply]
  have key : ∀ a : (τ → Fin p) → E, ∑ I : τ → Fin p, (∏ m, (u ∘ e) m ^ (I m : ℕ)) * a I ^ p =
      ∑ I : σ → Fin p, (∏ s, u s ^ (I s : ℕ)) * a (I ∘ e) ^ p := by
    intro a
    rw [← Equiv.sum_comp A]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hA I]
    congr 1
    exact Equiv.prod_comp e (fun s => u s ^ (I s : ℕ))
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 x
    refine ⟨fun I => a (I ∘ e.symm), ?_⟩
    rw [key, ha]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 3; funext s; simp
  · have h := hu.2 (fun I => a (I ∘ e)) (J ∘ e.symm)
    refine ⟨?_, fun m => h.2 (e m)⟩
    rw [key]
    have : J ∘ e.symm ∘ e = J := by funext m; simp
    have h1 := h.1
    simp only [Function.comp_assoc, this] at h1
    exact h1

lemma norm_rangeRestrictFieldEquiv {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
    (x : A) : ‖φ.rangeRestrictFieldEquiv x‖ = ‖x‖ := hφ x

lemma rangeRestrictFieldEquiv_apply {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B) (x : A) :
    ((φ.rangeRestrictFieldEquiv x : φ.fieldRange) : B) = φ x := rfl

lemma sphericallyComplete_fieldRange {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
    (h : Desingularization.AbsorbingWords.SphericallyComplete A) : Desingularization.AbsorbingWords.SphericallyComplete φ.fieldRange :=
  sphericallyComplete_of_isometry_surjective φ.rangeRestrictFieldEquiv
    (AddMonoidHomClass.isometry_of_norm φ.rangeRestrictFieldEquiv (norm_rangeRestrictFieldEquiv φ hφ))
    φ.rangeRestrictFieldEquiv.surjective h

end

end Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions
