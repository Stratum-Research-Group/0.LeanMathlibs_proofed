import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableLiftToCompletion
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgebraicIndependence
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

open IntermediateField

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem restr_apply (L : IntermediateField k Ω) (x : L) : Desingularization.restrict w L x = w (x : Ω) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_coefficientField_of_isWeierstrassDivisor [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] (hO : ExistsAlmostOrthogonalPBasis k p)
    (L : IntermediateField k Ω) (hL : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w L)) {θ : L →ₐ[k] PowerSeries L}
    {ρ c0 : ℝ≥0} {A : Subalgebra k L} {W : L} (hS : IsConvergentStableFamily (Desingularization.restrict w L) θ ρ A c0)
    (hD : HasBoundedDualDerivations (Desingularization.restrict w L) θ ρ A) (hDv : IsWeierstrassDivisor (Desingularization.restrict w L) θ ρ A W) :
    ∃ (l : IntermediateField k Ω) (n : ℕ) (ut : Fin n → Ω),
      Algebra.EssFiniteType k l ∧ (l : Set Ω) ⊆ Desingularization.henselization w L ∧
      (∀ s ∈ A, IsIndexZero (Desingularization.restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) ∧
      (∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ l ⊔ k⟮(W : Ω)⟯, w ((g : Ω) - f) < ε) ∧
      (∀ i, ut i ∈ L) ∧ Algebra.trdeg k l = n ∧
      (∀ t ∈ l, IsAlgebraic (adjoin k (Set.range ut)) t) ∧
      AlgebraicIndependent k (fun o : Option (Fin n) => o.elim (W : Ω) ut) := by
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI : CharP (Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension.Completion w) p := charP_of_injective_ringHom (toCompletion w).injective p
  set σ0 : L →+* Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension.Completion w := (toCompletion w).comp (algebraMap L Ω)
  have hσ0 : ∀ x, ‖σ0 x‖₊ = Desingularization.restrict w L x := fun x => nnnorm_toCompletion w (x : Ω)
  obtain ⟨h, ρ', jH, O, halg, hdat⟩ := exists_ringHom_isResidueLift hO hS hD hDv hL.2.1 σ0 hσ0
  letI := fieldQuotient h
  obtain ⟨n, u, hsep, hu⟩ := hdat
  choose a ha1 ha2 using hu
  have halg' : ∀ c : k, jH (algebraMap k (A ⧸ residueZeroIdeal h) c) = toCompletion w (algebraMap k Ω c) :=
    fun c => halg c
  have hE : adjoin k (Set.range u) ≤ liftPreimage jH L halg' := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨((a i : L) : Ω), (a i : L).2, (ha2 i).symm⟩
  obtain ⟨jO, hjO⟩ := exists_algHom_toCompletion_eq_and_isSeparable jH L halg' _ hE hsep.2
  let f : (A ⧸ residueZeroIdeal h) →ₐ[k] jO.fieldRange :=
    { toFun := fun y => ⟨jO y, ⟨y, rfl⟩⟩
      map_one' := Subtype.ext (map_one jO)
      map_mul' := fun x y => Subtype.ext (map_mul jO x y)
      map_zero' := Subtype.ext (map_zero jO)
      map_add' := fun x y => Subtype.ext (map_add jO x y)
      commutes' := fun c => Subtype.ext (jO.commutes c) }
  have fsurj : Function.Surjective f := by
    rintro ⟨_, ⟨y, rfl⟩⟩
    exact ⟨y, rfl⟩
  have finj : Function.Injective f := fun x y hxy =>
    jO.toRingHom.injective (congrArg Subtype.val hxy)
  refine ⟨jO.fieldRange, n, fun i => ((a i : L) : Ω), ?_, ?_, ?_, ?_,
    fun i => (a i : L).2, ?_, ?_, ?_⟩
  · haveI := essFiniteType_quotient_residueZeroIdeal h hD
    exact Algebra.EssFiniteType.of_surjective f fsurj
  · intro t ht
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 ht
    refine ⟨(hjO y).2, fun ε hε => ?_⟩
    obtain ⟨b, -, hb2, -⟩ := O.seq y (ε / 2) (half_pos hε)
    refine ⟨((b : L) : Ω), (b : L).2, ?_⟩
    rw [← nnnorm_toCompletion w, map_sub, (hjO y).1]
    exact lt_of_le_of_lt hb2 (half_lt_self hε)
  · intro s hs hs0
    refine ⟨jO (Ideal.Quotient.mk (residueZeroIdeal h) ⟨s, hs⟩), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩, ?_⟩
    rw [← nnnorm_toCompletion w, map_sub, (hjO _).1]
    exact O.close ⟨s, hs⟩ hs0
  · intro g hg ε hε
    obtain ⟨M, ys, hM⟩ := exists_nnnorm_sub_sum_pow_mul_lt hσ0 O ⟨g, hg⟩ hε
    refine ⟨∑ i ∈ Finset.range M, (W : Ω) ^ i * jO (ys i), ?_, ?_⟩
    · refine sum_mem fun i _ => mul_mem (pow_mem ?_ _) ?_
      · exact le_sup_right (a := jO.fieldRange) (mem_adjoin_simple_self k (W : Ω))
      · exact le_sup_left (b := k⟮(W : Ω)⟯) (AlgHom.mem_fieldRange.2 ⟨ys i, rfl⟩)
    · rw [← nnnorm_toCompletion w, map_sub, map_sum]
      simp only [map_mul, map_pow, (hjO _).1]
      exact hM
  · rw [← (AlgEquiv.ofBijective f ⟨finj, fsurj⟩).trdeg_eq]
    exact trdeg_eq_of_isSeparatingTranscendenceBasis u hsep
  · intro t ht
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 ht
    set K1 := adjoin k (Set.range fun i => ((a i : L) : Ω))
    have hjOu : ∀ i, jO (u i) = ((a i : L) : Ω) := fun i =>
      (toCompletion w).injective (by rw [(hjO _).1, ha2]; rfl)
    set E := adjoin k (Set.range u)
    have hEK : E ≤ K1.comap jO := by
      rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show jO (u i) ∈ K1
      rw [hjOu]
      exact subset_adjoin k _ ⟨i, rfl⟩
    let ψ : E →+* K1 :=
      { toFun := fun e => ⟨jO e, hEK e.2⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    refine ⟨(minpoly E y).map ψ,
      Polynomial.map_ne_zero (minpoly.ne_zero (hsep.2 y).isIntegral), ?_⟩
    have hcomp : (algebraMap K1 Ω).comp ψ = jO.toRingHom.comp (algebraMap E (A ⧸ residueZeroIdeal h)) := by
      ext e
      rfl
    have h1 := Polynomial.hom_eval₂ (minpoly E y) (algebraMap E (A ⧸ residueZeroIdeal h)) jO.toRingHom y
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact h1.symm
  · have hW0 : (W : L) ≠ 0 := by
      intro h0
      have := h.Wlt
      rw [h0, map_zero, gaussNorm_zero] at this
      exact lt_irrefl _ this
    have hu' : AlgebraicIndependent k (fun i => Ideal.Quotient.mk (residueZeroIdeal h) (a i)) := by
      have : (fun i => Ideal.Quotient.mk (residueZeroIdeal h) (a i)) = u := funext ha1
      rw [this]
      exact hsep.1
    have hi := algebraicIndependent_option_of_mul_mem_ideal A (residueZeroIdeal h) a h.WA hW0 (fun x => residueSeminorm_divisor_mul x.2) hu'
    have hi2 := hi.map' (f := L.val) L.val.toRingHom.injective
    convert hi2 using 1
    funext o
    cases o <;> rfl

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
