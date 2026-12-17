import Foliation.AllRanks.Local.LieAlgebroid.RestrictionToLocalRing

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem card_le_card_of_linearIndependent_of_mem_span {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → M) (w : κ → M) (hu : LinearIndependent F u) (hsub : ∀ i, u i ∈ Submodule.span F (Set.range w)) :
    Fintype.card ι ≤ Fintype.card κ := by
  set W := Submodule.span F (Set.range w)
  have : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range w)
  let u' : ι → W := fun i => ⟨u i, hsub i⟩
  have hu' : LinearIndependent F u' := LinearIndependent.of_comp W.subtype hu
  exact hu'.fintype_card_le_finrank.trans (finrank_range_le_card w)

theorem mem_Kn_of_mem_boundaryNormalization {z : E} (hz : z ∈ D.boundaryNormalization) : z ∈ D.adjoinBoundary := hz.2

theorem mem_Kn_of_mem_K {z : E} (hz : z ∈ D.K) : z ∈ D.adjoinBoundary := by
  show z ∈ IntermediateField.adjoin D.K (Set.range D.n)
  exact (IntermediateField.adjoin D.K (Set.range D.n)).algebraMap_mem (⟨z, hz⟩ : D.K)

section Basis

variable [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ)
  {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ} {np : ℕ} {cp : Fin np → E}
  {τ : Fin np → Derivation k E E} {dn : Fin D.numBoundary → Derivation k E E} {dl : Fin e' → Derivation k E E}
  (hF : IsLogFrame D n np cp τ e' nl bl dn dl)
include hv

theorem exists_common_denominator_boundaryNormalization {ι : Type*} [Fintype ι] (z : ι → E) (hz : ∀ i, z i ∈ D.adjoinBoundary) :
    ∃ d ∈ D.boundaryNormalization, d ≠ 0 ∧ ∀ i, d * z i ∈ D.boundaryNormalization := by
  classical
  suffices H : ∀ s : Finset ι, ∃ d ∈ D.boundaryNormalization, d ≠ 0 ∧ ∀ i ∈ s, d * z i ∈ D.boundaryNormalization by
    obtain ⟨d, hd, hd0, h⟩ := H Finset.univ
    exact ⟨d, hd, hd0, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, D.boundaryNormalization.one_mem, one_ne_zero, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, hd0, h⟩ := ih
    obtain ⟨d', hd', hd0', h'⟩ := exists_mul_mem_boundaryNormalization_of_mem_Kn hv (hz a)
    refine ⟨d * d', D.boundaryNormalization.mul_mem hd hd', mul_ne_zero hd0 hd0', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_assoc]; exact D.boundaryNormalization.mul_mem hd h'
    · rw [mul_comm d, mul_assoc]; exact D.boundaryNormalization.mul_mem hd' (h i hi)

include hF

theorem derivation_ext_of_eqOn_boundaryNormalization {Y1 Y2 : Derivation k E E} (h : ∀ z ∈ D.boundaryNormalization, Y1 z = Y2 z) : Y1 = Y2 :=
  derivation_ext_of_eq_on_cp_n_nl hv hF (fun p => h _ (mem_boundaryNormalization_of_mem_O hv (hF.2.2.1 p))) (fun i => by rw [h _ (boundaryCoord_mem_boundaryNormalization hv i)])
    (fun l => h _ (hF.2.1.mem_maxIdeal l).1)

theorem tangentFamily_independent_of_independent_boundaryNormalization {κ : Type u} [Fintype κ] (Θ : κ → Derivation k E E) (hΘ : ∀ j, IsFoliationLogDerivation D (Θ j))
    (hind : ∀ c : κ → E, (∀ j, c j ∈ D.boundaryNormalization) → ∑ j, c j • Θ j = 0 → ∀ j, c j = 0) :
    ∀ c : κ → E, ∑ j, c j • Θ j = 0 → ∀ j, c j = 0 := by
  intro c hc j0
  refine (Module.forall_dual_apply_eq_zero_iff D.adjoinBoundary (c j0)).1 fun f => ?_
  have hZ : ∑ j, ((f (c j) : D.adjoinBoundary) : E) • Θ j = 0 := by
    refine derivation_ext_of_eqOn_boundaryNormalization hv hF fun z hz => ?_
    have h1 := congrArg (fun θ : Derivation k E E => f (θ z)) hc
    simp only [Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Derivation.zero_apply, map_zero, map_sum] at h1
    have h2 : ∀ j, f (c j * Θ j z) = (⟨Θ j z, mem_Kn_of_mem_boundaryNormalization ((hΘ j).2.1 z hz)⟩ : D.adjoinBoundary) * f (c j) := by
      intro j
      rw [mul_comm, show Θ j z * c j = (⟨Θ j z, mem_Kn_of_mem_boundaryNormalization ((hΘ j).2.1 z hz)⟩ : D.adjoinBoundary) • c j from by
        rw [Algebra.smul_def]; rfl, f.map_smul, smul_eq_mul]
    rw [Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Derivation.zero_apply]
    have h3 : ((∑ j, f (c j * Θ j z) : D.adjoinBoundary) : E) = 0 := by rw [h1]; rfl
    rw [IntermediateField.coe_sum] at h3
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h3
    rw [h2 j, IntermediateField.coe_mul, mul_comm]
  obtain ⟨d, hd, hd0, hdc⟩ := exists_common_denominator_boundaryNormalization hv (fun j => ((f (c j) : D.adjoinBoundary) : E)) (fun j => (f (c j)).2)
  have hsum : ∑ j, (d * ((f (c j) : D.adjoinBoundary) : E)) • Θ j = 0 := by
    have : ∑ j, (d * ((f (c j) : D.adjoinBoundary) : E)) • Θ j = d • ∑ j, ((f (c j) : D.adjoinBoundary) : E) • Θ j := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
    rw [this, hZ, smul_zero]
  have h0 := hind _ hdc hsum j0
  apply Subtype.ext
  rw [IntermediateField.coe_zero]
  exact (mul_eq_zero.1 h0).resolve_left hd0

theorem card_tangentBasis_eq_rank {κ : Type u} [Fintype κ] (Θ : κ → Derivation k E E) (hΘ : ∀ j, IsFoliationLogDerivation D (Θ j))
    (hspan : ∀ Y, IsFoliationLogDerivation D Y → ∃ c : κ → E, (∀ j, c j ∈ D.boundaryNormalization) ∧ Y = ∑ j, c j • Θ j)
    (hEind : ∀ c : κ → E, ∑ j, c j • Θ j = 0 → ∀ j, c j = 0) : Fintype.card κ = ρ := by
  apply le_antisymm
  · have := card_le_card_of_linearIndependent_of_mem_span (F := E) Θ (foliationBasisDerivation hv) (Fintype.linearIndependent_iff.2 hEind) fun j => by
      obtain ⟨c, hc⟩ := exists_coeffs_foliationBasisDerivation_of_mem_extendedFoliation hv (hΘ j).1
      rw [hc]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    simpa using this
  · have hind : LinearIndependent E (foliationBasisDerivation hv) :=
      Fintype.linearIndependent_iff.2 fun g hg j => foliationBasisDerivation_independent hv g hg j
    have := card_le_card_of_linearIndependent_of_mem_span (F := E) (foliationBasisDerivation hv) Θ hind fun j => by
      have hh : ∀ l, IsHomogeneousOfDegree D (bl l) (foliationBasisDerivation hv j (nl l)) := fun l => by
        simpa using foliationBasisDerivation_isHomogeneousDerivation_zero hv j (bl l) (nl l) (hF.2.1.isHomogeneous l)
      let z : Fin np ⊕ (Fin D.numBoundary ⊕ Fin e') → E := Sum.elim (fun p => foliationBasisDerivation hv j (cp p))
        (Sum.elim (fun i => foliationBasisDerivation hv j (D.n i) / D.n i) (fun l => foliationBasisDerivation hv j (nl l)))
      have hz : ∀ q, z q ∈ D.adjoinBoundary := by
        rintro (p | i | l)
        · exact mem_Kn_of_mem_K (foliationBasisDerivation_mem_K hv j _ (mem_K_of_mem_O hv (hF.2.2.1 p)))
        · exact mem_Kn_of_mem_K (foliationBasisDerivation_boundary_div_mem_K hv j i).2
        · obtain ⟨κ0, hκ0, e0⟩ := hh l
          show foliationBasisDerivation hv j (nl l) ∈ D.adjoinBoundary
          rw [e0]; exact D.adjoinBoundary.mul_mem (mem_Kn_of_mem_K hκ0) (laurentMonomial_mem_Kn _)
      obtain ⟨d, hd, hd0, hdz⟩ := exists_common_denominator_boundaryNormalization hv z hz
      have hdt : IsFoliationLogDerivation D (d • foliationBasisDerivation hv j) := by
        refine ⟨Submodule.smul_mem _ _ (foliationBasisDerivation_mem_extendedFoliation hv j), (hF.2.2.2.2.2.2.2 _).2 ⟨fun p => ?_, fun i => ?_, fun l => ?_⟩⟩
        · simpa [z] using hdz (Sum.inl p)
        · have := hdz (Sum.inr (Sum.inl i))
          simp only [z, Sum.elim_inr, Sum.elim_inl] at this
          rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]; exact this
        · simpa [z] using hdz (Sum.inr (Sum.inr l))
      obtain ⟨c, -, hc⟩ := hspan _ hdt
      have : foliationBasisDerivation hv j = ∑ i, (d⁻¹ * c i) • Θ i := by
        have e1 : foliationBasisDerivation hv j = d⁻¹ • (d • foliationBasisDerivation hv j) := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
        rw [e1, hc, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    simpa using this

end Basis

end Foliation.AllRanks.Local.LieAlgebroid
