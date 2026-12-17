import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegerLift
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableTranscendenceBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WittVectorIndependence
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

open IntermediateField

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem restriction_apply (L : IntermediateField k Ω) (x : L) : restrict w L x = w (x : Ω) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coeff_lift [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] (hO : ExistsAdaptedBasis k p)
    (L : IntermediateField k Ω) (hL : IsValuedFunctionFieldOverGround k (restrict w L)) {θ : L →ₐ[k] PowerSeries L}
    {ρ c0 : ℝ≥0} {A : Subalgebra k L} {W : L} (hS : IsAlmostIterativeSubalgebra (restrict w L) θ ρ A c0)
    (hD : DerivationData (restrict w L) θ ρ A) (hDv : DivisibilityData (restrict w L) θ ρ A W) :
    ∃ (l : IntermediateField k Ω) (n : ℕ) (ut : Fin n → Ω),
      Algebra.EssFiniteType k l ∧ (l : Set Ω) ⊆ henselization w L ∧
      (∀ s ∈ A, initialIndex (restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) ∧
      (∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ l ⊔ k⟮(W : Ω)⟯, w ((g : Ω) - f) < ε) ∧
      (∀ i, ut i ∈ L) ∧ Algebra.trdeg k l = n ∧
      (∀ t ∈ l, IsAlgebraic (adjoin k (Set.range ut)) t) ∧
      AlgebraicIndependent k (fun o : Option (Fin n) => o.elim (W : Ω) ut) := by
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI : CharP (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion.CompletionField w) p := charP_of_injective_ringHom (integralSubring w).injective p
  set σ0 : L →+* Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion.CompletionField w := (integralSubring w).comp (algebraMap L Ω)
  have hσ0 : ∀ x, ‖σ0 x‖₊ = restrict w L x := fun x => nonneg_of_mem_integers w (x : Ω)
  obtain ⟨h, ρ', jH, O, halg, hdat⟩ := teichmuller_spec hO hS hD hDv σ0 hσ0
  letI := fieldH h
  obtain ⟨n, u, hsep, hu⟩ := hdat
  choose a ha1 ha2 using hu
  have halg' : ∀ c : k, jH (algebraMap k (A ⧸ primePow h) c) = integralSubring w (algebraMap k Ω c) := fun c => halg c
  have hE : adjoin k (Set.range u) ≤ preimageLift jH L halg' := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨((a i : L) : Ω), (a i : L).2, (ha2 i).symm⟩
  obtain ⟨jO, hjO⟩ := exists_lift_integers jH L halg' _ hE hsep.2
  let f : (A ⧸ primePow h) →ₐ[k] jO.fieldRange :=
    { toFun := fun y => ⟨jO y, ⟨y, rfl⟩⟩
      map_one' := Subtype.ext (map_one jO)
      map_mul' := fun x y => Subtype.ext (map_mul jO x y)
      map_zero' := Subtype.ext (map_zero jO)
      map_add' := fun x y => Subtype.ext (map_add jO x y)
      commutes' := fun c => Subtype.ext (jO.commutes c) }
  have fsurj : Function.Surjective f := by rintro ⟨_, ⟨y, rfl⟩⟩; exact ⟨y, rfl⟩
  have finj : Function.Injective f := fun x y hxy => jO.toRingHom.injective (congrArg Subtype.val hxy)
  refine ⟨jO.fieldRange, n, fun i => ((a i : L) : Ω), ?_, ?_, ?_, ?_, fun i => (a i : L).2, ?_, ?_, ?_⟩
  · haveI := isEssFiniteType h hD
    exact Algebra.EssFiniteType.of_surjective f fsurj
  · intro t ht
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 ht
    refine ⟨(hjO y).2, fun ε hε => ?_⟩
    obtain ⟨b, -, hb2, -⟩ := O.seq y (ε / 2) (half_pos hε)
    refine ⟨((b : L) : Ω), (b : L).2, ?_⟩
    rw [← nonneg_of_mem_integers w, map_sub, (hjO y).1]
    exact lt_of_le_of_lt hb2 (half_lt_self hε)
  · intro s hs hs0
    refine ⟨jO (Ideal.Quotient.mk (primePow h) ⟨s, hs⟩), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩, ?_⟩
    rw [← nonneg_of_mem_integers w, map_sub, (hjO _).1]
    exact O.close ⟨s, hs⟩ hs0
  · intro g hg ε hε
    obtain ⟨M, ys, hM⟩ := denseRange hσ0 O ⟨g, hg⟩ hε
    refine ⟨∑ i ∈ Finset.range M, (W : Ω) ^ i * jO (ys i), ?_, ?_⟩
    · refine sum_mem fun i _ => mul_mem (pow_mem ?_ _) ?_
      · exact le_sup_right (a := jO.fieldRange) (mem_adjoin_simple_self k (W : Ω))
      · exact le_sup_left (b := k⟮(W : Ω)⟯) (AlgHom.mem_fieldRange.2 ⟨ys i, rfl⟩)
    · rw [← nonneg_of_mem_integers w, map_sub, map_sum]
      simp only [map_mul, map_pow, (hjO _).1]
      exact hM
  · rw [← (AlgEquiv.ofBijective f ⟨finj, fsurj⟩).trdeg_eq]; exact isSeparable_of_transcendenceBasis u hsep
  · intro t ht
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 ht
    set K1 := adjoin k (Set.range fun i => ((a i : L) : Ω))
    have hjOu : ∀ i, jO (u i) = ((a i : L) : Ω) := fun i =>
      (integralSubring w).injective (by rw [(hjO _).1, ha2]; rfl)
    set E := adjoin k (Set.range u)
    have hEK : E ≤ K1.comap jO := by
      rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      show jO (u i) ∈ K1
      rw [hjOu]; exact subset_adjoin k _ ⟨i, rfl⟩
    let ψ : E →+* K1 :=
      { toFun := fun e => ⟨jO e, hEK e.2⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    refine ⟨(minpoly E y).map ψ, Polynomial.map_ne_zero (minpoly.ne_zero (hsep.2 y).isIntegral), ?_⟩
    have hcomp : (algebraMap K1 Ω).comp ψ = jO.toRingHom.comp (algebraMap E (A ⧸ primePow h)) := by
      ext e; rfl
    have h1 := Polynomial.hom_eval₂ (minpoly E y) (algebraMap E (A ⧸ primePow h)) jO.toRingHom y
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact h1.symm
  · have hW0 : (W : L) ≠ 0 := by
      intro h0; have := h.Wlt; rw [h0, map_zero, norm_zero] at this; exact lt_irrefl _ this
    have hu' : AlgebraicIndependent k (fun i => Ideal.Quotient.mk (primePow h) (a i)) := by
      have : (fun i => Ideal.Quotient.mk (primePow h) (a i)) = u := funext ha1
      rw [this]; exact hsep.1
    have hi := algebraicIndependent_wittVector A (primePow h) a h.WA hW0 (fun x => quot_X x.2) hu'
    have hi2 := hi.map' (f := L.val) L.val.toRingHom.injective
    convert hi2 using 1
    funext o; cases o <;> rfl

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
