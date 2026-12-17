import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
open IntermediateField
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FinitePBasisDimension

theorem cardLtResidueField_range_comp {k L L' P : Type u} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (η : L' →ₐ[k] P) (g : L →ₐ[k] L') (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) :
    Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp g)) :=
  ⟨lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)) h.1, h.2⟩

theorem finiteDimensional_of_hasFinitePBasis {k M' : Type u} [Field k] [Field M'] [Algebra k M'] {p : ℕ} [hp : Fact p.Prime] [CharP M' p]
    (hfin : Desingularization.LogResolution.AlgClosedValuedFields.HasFinitePBasis M') {a : ℕ} (N : IntermediateField k M') (hpow : ∀ g : M', g ^ p ^ a ∈ N) :
    FiniteDimensional N M' := by
  obtain ⟨n, τ, hτ⟩ := hfin
  haveI : ExpChar M' p := ExpChar.prime hp.out
  have hτ' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ := by
    have := (Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_iff_isPBasis_ringExpChar τ).1 hτ
    rwa [ringExpChar.eq M' p] at this
  set N' := IntermediateField.adjoin N (Set.range τ)
  have hτN : ∀ i, τ i ∈ N' := fun i => IntermediateField.subset_adjoin N _ ⟨i, rfl⟩
  have hNN : ∀ g : N, (g : M') ∈ N' := fun g => N'.algebraMap_mem g
  have step : ∀ c, (∀ g : M', g ^ p ^ (c + 1) ∈ N') → ∀ g : M', g ^ p ^ c ∈ N' := by
    intro c hc g
    obtain ⟨b, hb, -⟩ := hτ' g
    rw [hb, sum_pow_char_pow]
    refine sum_mem fun I _ => ?_
    rw [mul_pow]
    refine mul_mem (pow_mem (prod_mem fun i _ => pow_mem (hτN i) _) _) ?_
    rw [← pow_mul, ← pow_succ']
    exact hc (b I)
  have hall : ∀ c, c ≤ a → ∀ g : M', g ^ p ^ (a - c) ∈ N' := by
    intro c
    induction c with
    | zero => intro _ g; simpa using hNN ⟨_, hpow g⟩
    | succ c ih =>
      intro hc g
      have h1 := ih (Nat.le_of_succ_le hc)
      have e : a - c = (a - (c + 1)) + 1 := by omega
      rw [e] at h1
      exact step _ h1 g
  have htop : N' = ⊤ := by
    rw [eq_top_iff]; intro g _
    simpa using hall a le_rfl g
  have hint : ∀ x ∈ Set.range τ, IsIntegral N x := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Polynomial.X ^ (p ^ a) - Polynomial.C ⟨τ i ^ p ^ a, hpow (τ i)⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), by simp⟩
  haveI := IntermediateField.finiteDimensional_adjoin hint
  rw [show IntermediateField.adjoin N (Set.range τ) = ⊤ from htop] at this
  exact (IntermediateField.topEquiv (F := N) (E := M')).toLinearEquiv.finiteDimensional

end Desingularization.LogResolution.ArtinSchreierFlows.FinitePBasisDimension
