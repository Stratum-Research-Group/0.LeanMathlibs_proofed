import LargeCharacteristic.Stage.PhaseOneGenData
import LargeCharacteristic.Stage.PhaseOneFiltrationGenerators

noncomputable section

universe u

open scoped ENNReal
open IsLocalRing

namespace LargeCharacteristic

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)
variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

section Monomials

variable (q : Ideal st.algebra) [q.IsPrime] {e : ℕ} (z : Fin e → st.algebra) (α : Fin e → ℝ)

theorem phaseOneGeneration_M_eq_top {b : ℝ} (hb : b ≤ 0) : phaseOneGen_M st ep₀ q z α b = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, 0, fun j hj => absurd rfl hj, by simpa using hb, by simp⟩

theorem phaseOneGeneration_M_antitone {b b' : ℝ} (h : b ≤ b') :
    phaseOneGen_M st ep₀ q z α b' ≤ phaseOneGen_M st ep₀ q z α b := by
  refine Ideal.span_mono ?_
  rintro g ⟨β, γ, hγ, hw, rfl⟩
  exact ⟨β, γ, hγ, h.trans hw, rfl⟩

theorem phaseOneGeneration_M_mul (b b' : ℝ) :
    phaseOneGen_M st ep₀ q z α b * phaseOneGen_M st ep₀ q z α b' ≤
      phaseOneGen_M st ep₀ q z α (b + b') := by
  rw [phaseOneGen_M, phaseOneGen_M, Ideal.span_mul_span]
  refine Ideal.span_mono ?_
  rintro _ ⟨g, ⟨β, γ, hγ, hw, rfl⟩, g', ⟨β', γ', hγ', hw', rfl⟩, rfl⟩
  refine ⟨β + β', γ + γ', fun j hj => ?_, ?_, ?_⟩
  · by_cases h1 : γ j = 0
    · exact hγ' j (by simpa [h1] using hj)
    · exact hγ j h1
  · simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul]
    ring

theorem phaseOneGeneration_prod_le {m : ℕ} (b : Fin m → ℝ) (s : Finset (Fin m)) :
    ∏ i ∈ s, phaseOneGen_M st ep₀ q z α (b i) ≤
      phaseOneGen_M st ep₀ q z α (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, phaseOneGeneration_M_eq_top st ep₀ q z α le_rfl,
      Ideal.one_eq_top]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (Ideal.mul_mono_right ih).trans (phaseOneGeneration_M_mul st ep₀ q z α _ _)

end Monomials

section Setting

variable [IsNoetherianRing R] [Algebra.FiniteType k R] (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → EFTLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ st.ioAt I q hq)

include hS1 hS5 heft hle

theorem phaseOneGeneration_of_data (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) :
    ∃ (e : ℕ) (z : Fin e → st.algebra) (α : Fin e → ℝ),
      (∀ i, ((z i : st.algebra) : Laurent R r).IsHomogeneous ∧
        (∀ l, ((z i : st.algebra) : Laurent R r).IsHomogeneousOfDegree l →
          ∀ j, st.tauElem j ∈ q → Even (l j)) ∧
        0 ≤ α i ∧ α i ≤ 1 ∧
        (α i = 0 → z i ∈ q) ∧ (0 < α i → z i ∈ st.phaseOneCentreIdeal I io₀ ep₀ (α i))) ∧
      Ideal.span (Set.range (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q}) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
      Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q))
          (IsLocalRing.CotangentSpace (Localization.AtPrime q)) =
        e + {j | st.tauElem j ∈ q}.ncard ∧
      ∀ a : ℝ,
        (generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) a).map
            (algebraMap st.algebra (Localization.AtPrime q)) =
          Ideal.span {g | ∃ (β : Fin e →₀ ℕ) (γ : Fin r →₀ ℕ),
            (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
            a ≤ ∑ i, (β i : ℝ) * α i + ∑ j, (γ j : ℝ) * ep₀ j ∧
            g = algebraMap st.algebra (Localization.AtPrime q)
              ((∏ i, z i ^ β i) * ∏ j, st.tauElem j ^ γ j)} := by
  classical
  obtain ⟨e, z, α, hz, hspan, hrank, hM⟩ :=
    phaseOneGen_data I st io₀ ep₀ hS1 hS5 heft hle q hqS
  refine ⟨e, z, α, hz, hspan, hrank, fun a => ?_⟩
  obtain ⟨hqp, hpt, hio, hep⟩ := hqS
  have hep1 : ∀ j, ep₀ j ≤ 1 := by
    intro j
    rw [← hep]
    exact Real.sSup_le (fun x hx => hx.2.1) zero_le_one
  change _ = phaseOneGen_M st ep₀ q z α a
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    unfold generatedFiltration
    refine iSup_le fun m => iSup_le fun b => iSup_le fun hb => ?_
    rw [← Ideal.map_le_iff_le_comap]
    have hmp : Ideal.map (algebraMap st.algebra (Localization.AtPrime q))
        (∏ i, st.phaseOneCentreIdeal I io₀ ep₀ (b i)) = ∏ i, Ideal.map
          (algebraMap st.algebra (Localization.AtPrime q)) (st.phaseOneCentreIdeal I io₀ ep₀ (b i)) :=
      map_prod (Ideal.mapHom (algebraMap st.algebra (Localization.AtPrime q))) _ _
    rw [hmp]
    refine le_trans ?_ ((phaseOneGeneration_prod_le st ep₀ q z α b Finset.univ).trans
      (phaseOneGeneration_M_antitone st ep₀ q z α hb.2))
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [(phaseOneSigma_map_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle q hpt (hb.1 i).1
      (hb.1 i).2).1 ⟨hqp, hpt, hio, hep⟩]
    exact hM _ (hb.1 i).1 (hb.1 i).2
  · rw [phaseOneGen_M, Ideal.span_le]
    rintro g ⟨β, γ, -, hw, rfl⟩
    apply Ideal.mem_map_of_mem
    have hzmem : ∀ i, z i ∈ generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (α i) := by
      intro i
      obtain ⟨-, -, h0, h1, -, hC⟩ := hz i
      rcases h0.lt_or_eq with hpos | hzero
      · exact filtrationGen_le_of_level _ hpos h1 (hC hpos)
      · rw [← hzero, filtrationGen_eq_top _ le_rfl]
        trivial
    have hτmem : ∀ j, st.tauElem j ∈ generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (ep₀ j) := by
      intro j
      rcases le_or_gt (ep₀ j) 0 with hle0 | hpos
      · rw [filtrationGen_eq_top _ hle0]
        trivial
      · exact filtrationGen_le_of_level _ hpos (hep1 j)
          (phaseOneSigma_tau_mem_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle j hpos)
    have hprodz : ∀ s : Finset (Fin e), ∏ i ∈ s, z i ^ β i ∈
        generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (∑ i ∈ s, (β i : ℝ) * α i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [filtrationGen_eq_top _ (le_refl (0 : ℝ))]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        exact filtrationGen_mul_le _ _ _
          (Ideal.mul_mem_mul (filtrationGen_pow_mem _ (hzmem i) _) ih)
    have hprodτ : ∀ s : Finset (Fin r), ∏ j ∈ s, st.tauElem j ^ γ j ∈
        generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (∑ j ∈ s, (γ j : ℝ) * ep₀ j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [filtrationGen_eq_top _ (le_refl (0 : ℝ))]
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        exact filtrationGen_mul_le _ _ _
          (Ideal.mul_mem_mul (filtrationGen_pow_mem _ (hτmem j) _) ih)
    exact filtrationGen_antitone _ hw
      (filtrationGen_mul_le _ _ _ (Ideal.mul_mem_mul (hprodz Finset.univ) (hprodτ Finset.univ)))

end Setting

end LargeCharacteristic

end
