import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CardinalBounds
open Cardinal Filter Topology
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SmallExtensions
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem coeff_C_mem (M' : IntermediateField k P) {c : P} (hc : c ∈ M') (I : ℕ →₀ ℕ) :
    (MvPolynomial.C c : MvPolynomial ℕ P).coeff I ∈ M' := by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem exists_embedding_small (hE : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalEmbedding.{u}) (hBig : LargeAction k P) (M' : IntermediateField k P)
    (h0 : ℵ₀ < #(residue P)) (hM' : #M' < #(residue P)) (Φ : MvPolynomial ℕ P → ℝ)
    (h1 : ∀ x ∈ M', Φ (MvPolynomial.C x) = ‖x‖)
    (h2 : ∀ F G : MvPolynomial ℕ P, (∀ I, F.coeff I ∈ M') → (∀ I, G.coeff I ∈ M') →
      Φ (F * G) = Φ F * Φ G ∧ Φ (F + G) ≤ max (Φ F) (Φ G))
    (h3 : ∀ F, 0 ≤ Φ F) :
    ∃ y : ℕ → P, ∀ F : MvPolynomial ℕ P, (∀ I, F.coeff I ∈ M') →
      ‖MvPolynomial.eval y F‖ = Φ F := by
  classical
  let ψ : MvPolynomial ℕ M' →+* MvPolynomial ℕ P := MvPolynomial.map (algebraMap M' P)
  have hψc : ∀ (F : MvPolynomial ℕ M') I, (ψ F).coeff I ∈ M' := fun F I => by
    simp only [ψ, MvPolynomial.coeff_map]
    exact (F.coeff I).2
  have hψC : ∀ c : M', ψ (MvPolynomial.C c) = MvPolynomial.C (c : P) := fun c => by
    simp [ψ]
  let x : MvPolynomial ℕ M' → ℝ := fun F => Φ (ψ F)
  have hC1 : Φ (MvPolynomial.C (-1 : P)) = 1 := by
    rw [h1 _ (neg_mem (one_mem _)), norm_neg, norm_one]
  have hx : IsMultiplicativeSeminorm x := {
    mul := fun a b => by
      simp only [x, map_mul]
      exact (h2 _ _ (hψc a) (hψc b)).1
    add := fun a b => by
      simp only [x, map_add]
      exact (h2 _ _ (hψc a) (hψc b)).2
    one := by
      simp only [x, map_one]
      rw [← MvPolynomial.C_1, h1 _ (one_mem _), norm_one]
    zero := by
      simp only [x, map_zero]
      rw [← MvPolynomial.C_0, h1 _ (zero_mem _), norm_zero]
    nonneg := fun a => h3 _
    neg := fun a => by
      simp only [x, map_neg]
      rw [neg_eq_neg_one_mul, ← MvPolynomial.C_1, ← map_neg,
        (h2 _ _ (coeff_C_mem M' (neg_mem (one_mem _))) (hψc a)).1, hC1, one_mul] }
  haveI := instIsPrimeKernelIdeal x hx
  letI : NormedField (FractionRing (MvPolynomial ℕ M' ⧸ kernelIdeal x hx)) := instNormedFieldFractionRingQuotientKernelIdeal hx
  haveI : IsUltrametricDist (FractionRing (MvPolynomial ℕ M' ⧸ kernelIdeal x hx)) := instIsUltrametricDistFractionRingQuotient hx
  let j : M' →+* FractionRing (MvPolynomial ℕ M' ⧸ kernelIdeal x hx) := (pointInclusion hx).comp MvPolynomial.C
  have hj : ∀ c : M', ‖j c‖ = ‖c‖ := fun c => by
    simp only [j, RingHom.comp_apply, norm_inclusion, x, hψC]
    exact h1 _ c.2
  have hcard : #(FractionRing (MvPolynomial ℕ M' ⧸ kernelIdeal x hx)) < #(residue P) :=
    lt_of_le_of_lt (cardinal_fractionRing_le (D := MvPolynomial ℕ M' ⧸ kernelIdeal x hx))
      (max_lt (lt_of_le_of_lt (cardinal_quotient_le _)
        (lt_of_le_of_lt cardinal_mvPolynomial_le (max_lt hM' h0))) h0)
  obtain ⟨ι, hι, hιj⟩ := hE P ⟨hBig.ac, hBig.sph, hBig.onto⟩ M'
    (FractionRing (MvPolynomial ℕ M' ⧸ kernelIdeal x hx)) (algebraMap M' P) j (fun _ => rfl) hj h0 hcard
  refine ⟨fun n => ι (pointInclusion hx (MvPolynomial.X n)), fun F hF => ?_⟩
  have hcomp : ι.comp (pointInclusion hx) =
      (MvPolynomial.eval fun n => ι (pointInclusion hx (MvPolynomial.X n))).comp ψ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun n => ?_)
    · have := hιj c
      simp only [j, RingHom.comp_apply] at this
      simp [this, ψ]
    · simp [ψ]
  obtain ⟨F', rfl⟩ : F ∈ Set.range ψ := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 hc
    exact ⟨⟨_, hF I⟩, rfl⟩
  have := congrArg (fun f => f F') hcomp
  simp only [RingHom.comp_apply] at this
  rw [← this, hι, norm_inclusion]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SmallExtensions
