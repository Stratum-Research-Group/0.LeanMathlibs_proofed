import Desingularization.LogResolution.UniformizationStates.TaylorMapOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem exists_isOrthoPBasis_isSeparatingBasis {p : ℕ} [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
    (v : Valuation K ℝ≥0) (hfin : HasFinitePBasis K) (hthick : HasBoundedDerivations k v) (c : ℝ≥0) (hc : 1 < c)
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)
    (f : K →ₐ[k] Ω) (hf : ∀ a, w (f a) = v a) (h4 : LocalMonomialization.PurelyInsepDistBound k Ω w p) :
    ∃ (n : ℕ) (τ : Fin n → K), IsOrthoPBasis v p τ c ∧ IsSeparatingBasis k τ := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, σ, hσpbf⟩ := hfin
  obtain ⟨T, hT0, hT1⟩ := exists_taylorMap_of_isPBasis (k := k) (p := p) σ hσpbf
  choose Cd hCd using fun l => hthick (taylorDerivation T hT0 l)
  let σ' : ℕ → K := fun j => if h : j < n then σ ⟨j, h⟩ else 0
  have hσ' : ∀ j (h : j < n), σ' j = σ ⟨j, h⟩ := fun j h => dif_pos h
  let EK : ℕ → IntermediateField k K := fun i =>
    adjoin k ((pthPowerField (k := k) (K := K) p : Set K) ∪ σ' '' Set.Iio i)
  have hKp : ∀ i, pthPowerField (k := k) (K := K) p ≤ EK i := fun i x hx =>
    subset_adjoin k _ (Or.inl hx)
  have hσmem : ∀ i j, j < i → σ' j ∈ EK i := fun i j hj =>
    subset_adjoin k _ (Or.inr ⟨j, hj, rfl⟩)
  have hker : ∀ i (hi : i < n), EK i ≤ derivationKernel (taylorDerivation T hT0 ⟨i, hi⟩) := by
    intro i hi
    rw [adjoin_le_iff]
    rintro x (hx | ⟨j, hj, rfl⟩)
    · obtain ⟨y, rfl⟩ := (mem_pthPowerField_iff (k := k) (K := K) p x).1 hx
      exact (mem_derivationKernel_iff _ _).2 (derivation_pow_char_eq_zero _ y)
    · have hjn : j < n := lt_trans hj hi
      show taylorDerivation T hT0 ⟨i, hi⟩ (σ' j) = 0
      rw [hσ' j hjn, taylorDerivation_apply_coord T hT0 σ hT1, if_neg]
      intro h; rw [Fin.mk.injEq] at h; exact (ne_of_lt (Set.mem_Iio.mp hj)) h
  have hpos : ∀ i (hi : i < n), 0 < distToIntermediateField v (EK i) (σ' i) := by
    intro i hi
    refine distToIntermediateField_pos_of_derivation_eq_one v (EK i) (σ' i) _ (Cd ⟨i, hi⟩) (hCd ⟨i, hi⟩) (hker i hi) ?_
    rw [hσ' i hi, taylorDerivation_apply_coord T hT0 σ hT1, if_pos rfl]
  obtain ⟨c', hc'1, hc'c⟩ := exists_one_lt_pow_le (n * (p - 1)) c hc
  have hchoose : ∀ i, ∃ h ∈ EK i, i < n → v (σ' i - h) < c' * distToIntermediateField v (EK i) (σ' i) := by
    intro i
    by_cases hi : i < n
    · have hlt : distToIntermediateField v (EK i) (σ' i) < c' * distToIntermediateField v (EK i) (σ' i) :=
        lt_mul_left (hpos i hi) hc'1
      obtain ⟨⟨h, hh⟩, hlt'⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨h, hh, fun _ => hlt'⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hi⟩
  choose hh hhmem hhlt using hchoose
  let τ' : ℕ → K := fun i => σ' i - hh i
  have hσp : ∀ i, σ' i ^ p ∈ EK i := fun i => hKp i ((mem_pthPowerField_iff (k := k) (K := K) p _).2 ⟨_, rfl⟩)
  have hτp : ∀ i < n, τ' i ^ p ∈ EK i := fun i _ => by
    show (σ' i - hh i) ^ p ∈ EK i
    rw [sub_pow_char]; exact sub_mem (hσp i) (pow_mem (hhmem i) _)
  have hstep : ∀ i < n, ∀ G : Polynomial (EK i), G.natDegree < p → ∀ j,
      v (G.coeff j : K) * v (τ' i) ^ j ≤ c' ^ (p - 1) * v (aeval (τ' i) G) := by
    intro i hi
    have hd := distToIntermediateField_le_sub_of_mem v (EK i) (σ' i) (hh i) (hhmem i)
    exact valuation_coeff_mul_pow_le_of_distToIntermediateField v w f hf h4 (EK i) (τ' i) (hτp i hi) (lt_of_lt_of_le (hpos i hi) hd) c'
      hc'1.le ((hhlt i hi).le.trans (mul_le_mul' le_rfl hd))
  have hrep : ∀ i < n, ∀ g ∈ EK (i + 1), ∃ P : Polynomial (EK i), aeval (τ' i) P = g := by
    intro i hi g hg
    have hint : IsIntegral (EK i) (σ' i) := by
      refine ⟨X ^ p - C ⟨σ' i ^ p, hσp i⟩, monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
      simp
    have hle : EK (i + 1) ≤ ((EK i)⟮σ' i⟯).restrictScalars k := by
      rw [adjoin_le_iff]
      rintro x (hx | ⟨j, hj, rfl⟩)
      · exact IntermediateField.algebraMap_mem ((EK i)⟮σ' i⟯) (⟨x, hKp i hx⟩ : EK i)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact IntermediateField.algebraMap_mem ((EK i)⟮σ' i⟯) (⟨σ' j, hσmem i j hj⟩ : EK i)
        · subst hj; exact mem_adjoin_simple_self (EK j) (σ' j)
    obtain ⟨P, hP⟩ := exists_aeval_eq_of_mem_adjoin_simple (EK i) (σ' i) g hint (hle hg)
    exact ⟨P.comp (X + C ⟨hh i, hhmem i⟩), by rw [aeval_sub_comp_X_add_C, hP]⟩
  have hdec := hasTowerDecompositionAt_of_le_of_mem v EK τ' c' n hτp hstep hrep n le_rfl
  have htop : ∀ g : K, g ∈ EK n := by
    intro g
    have hq : ringExpChar K = p := ringExpChar.eq K p
    obtain ⟨a, ha, -⟩ := hσpbf g
    rw [ha]
    refine sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem ?_ _) ?_
    · rw [← hσ' i i.2]; exact hσmem n i i.2
    · exact hKp n ((mem_pthPowerField_iff (k := k) (K := K) p _).2 ⟨a I, by rw [hq]⟩)
  have hE0 : EK 0 ≤ pthPowerField (k := k) (K := K) p := by
    rw [adjoin_le_iff]
    rintro x (hx | ⟨j, hj, rfl⟩)
    · exact hx
    · exact absurd hj (Nat.not_lt_zero _)
  have hexp : ∀ g : K, ∃ a : (Fin n → Fin p) → K,
      g = ∑ I, evalMonomial (fun i : Fin n => τ' i) I * a I ^ p ∧
      ∀ I, v (evalMonomial (fun i : Fin n => τ' i) I * a I ^ p) ≤ c' ^ (n * (p - 1)) * v g := by
    intro g
    obtain ⟨ι, hι, J, b, hb, hJ, hsum, hbd⟩ := hdec g (htop g)
    exact exists_bounded_expansion_of_hasTowerDecompositionAt v n τ' c' g ⟨ι, hι, J, b, fun t => hE0 (hb t), hJ, hsum, hbd⟩
  let τ : Fin n → K := fun i => τ' i
  have hsb : IsSeparatingBasis k τ := by
    have hq : p = ringExpChar K := (ringExpChar.eq K p).symm
    have hσpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p σ := by subst hq; exact hσpbf
    have hspanτ : ∀ g, g ∈ Desingularization.LogResolution.PBasisDegree.PDegree.pCombinations p τ := fun g => by
      obtain ⟨a, ha1, -⟩ := hexp g
      exact ⟨a, ha1⟩
    obtain ⟨hfd, hfr⟩ := Desingularization.LogResolution.PBasisDegree.PDegree.finrank_frobeniusFieldRange_of_isPBasis p σ hσpb
    have hli : LinearIndependent (Desingularization.LogResolution.PBasisDegree.PDegree.frobeniusFieldRange p K) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p τ) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank
        ((Desingularization.LogResolution.PBasisDegree.PDegree.top_le_span_pMonomial_iff p τ).2 hspanτ) (by rw [hfr]; simp [Fintype.card_fun])
    have hτpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ :=
      (Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_iff p τ).2 ⟨hspanτ, (Desingularization.LogResolution.PBasisDegree.PDegree.linearIndependent_pMonomial_iff p τ).1 hli⟩
    subst hq
    exact hτpb
  obtain ⟨Tτ, hTτ0, hTτ1⟩ := exists_taylorMap_of_isPBasis (k := k) (p := p) τ hsb
  refine ⟨n, τ, ⟨eq_zero_of_sum_evalMonomial_mul_pow_eq_zero τ Tτ hTτ0 hTτ1, fun g => ?_⟩, hsb⟩
  obtain ⟨a, ha1, ha2⟩ := hexp g
  exact ⟨a, ha1, fun I => (ha2 I).trans (by gcongr)⟩

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor
