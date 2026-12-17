import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.WeightedFlag
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OptimalFlagBasis
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

theorem sphericallyComplete_of_isometry {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (e : A → B)
    (he : Isometry e) (hs : Function.Surjective e) : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete A → Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete B := by
  intro hA S hne hpair
  set g : B → A := Function.surjInv hs with hg
  have heg : ∀ b, e (g b) = b := Function.surjInv_eq hs
  have hd : ∀ x y, dist (g x) (g y) = dist x y := fun x y => by
    rw [← he.dist_eq, heg, heg]
  set S' : Set (A × ℝ) := (fun p : B × ℝ => (g p.1, p.2)) '' S with hS'
  obtain ⟨x, hx⟩ := hA S' (hne.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨z, hz1, hz2⟩ := hpair a ha b hb
    refine ⟨g z, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz1 ⊢; rw [hd]; exact hz1
    · rw [Metric.mem_closedBall] at hz2 ⊢; rw [hd]; exact hz2)
  refine ⟨e x, ?_⟩
  simp only [Set.mem_iInter] at hx ⊢
  intro b hb
  have := hx (g b.1, b.2) ⟨b, hb, rfl⟩
  rw [Metric.mem_closedBall] at this ⊢
  rw [← heg b.1, he.dist_eq]; exact this

theorem exists_flag {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (hB : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.BestApproximation.{u}) (S : IntermediateFieldData K) (hP : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete S.P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r) {M : ℕ} (v : Fin M → K)
    (hv : ∀ k, v k ∈ Submodule.span S.P (S.L : Set K)) :
    ∃ (N : ℕ) (W : Flag S N), ∀ k, v k ∈ Submodule.span S.P (Set.range W.w) := by
  classical
  choose T hTL hTv using fun k => Submodule.mem_span_finite_of_mem_span (hv k)
  set T0 : Finset K := Finset.univ.biUnion T with hT0
  have hT0L : (T0 : Set K) ⊆ (S.L : Set K) := by
    intro x hx
    rw [Finset.mem_coe, hT0, Finset.mem_biUnion] at hx
    obtain ⟨k, -, hk⟩ := hx
    exact hTL k hk
  have hvT : ∀ k, v k ∈ Submodule.span S.P (T0 : Set K) := fun k =>
    Submodule.span_mono (fun x hx => by
      rw [Finset.mem_coe, hT0, Finset.mem_biUnion]; exact ⟨k, Finset.mem_univ _, hx⟩) (hTv k)
  obtain ⟨b, hbT, hbspan, hbli⟩ := exists_linearIndependent S.P (T0 : Set K)
  have hbfin : b.Finite := (T0.finite_toSet).subset hbT
  haveI : Fintype b := hbfin.fintype
  set eq : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm with heq
  set h' : Fin (Fintype.card b) → K := fun i => (eq i : K) with hh'
  have hind : LinearIndependent S.P h' := hbli.comp eq eq.injective
  obtain ⟨w, ha, hspan, hnorm, horth⟩ := flag_basis hB S.P hP honto h' hind
  choose a hwdef htri hdiag using ha
  let W : Flag S (Fintype.card b) :=
    { w := w
      h' := h'
      hL := fun l => hT0L (hbT (eq l).2)
      a := fun i l => (a i l : K)
      aP := fun i l => (a i l).2
      wdef := hwdef
      tri := fun i l hil => by simp [htri i l hil]
      diag := fun i h0 => hdiag i (Subtype.ext h0)
      span := hspan
      norm1 := hnorm
      orth := horth }
  refine ⟨Fintype.card b, W, fun k => ?_⟩
  have hle : Submodule.span S.P b ≤ Submodule.span S.P (Set.range W.w) := by
    rw [Submodule.span_le]
    intro x hx
    have hx' : x = h' (eq.symm ⟨x, hx⟩) := by simp [hh']
    rw [hx']
    exact Submodule.span_mono (Set.image_subset_range _ _) (hspan _)
  exact hle (hbspan ▸ hvT k)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
