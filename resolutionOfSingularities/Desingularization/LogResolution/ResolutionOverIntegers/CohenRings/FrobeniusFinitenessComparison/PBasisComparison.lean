import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.PowerSeriesResolutionComparison
open Module IntermediateField Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.EmbeddedResolutionComparison

def pMonomial {L : Type*} [CommRing L] (p : ℕ) {e : ℕ} (s : Fin e → L) (a : Fin e → Fin p) : L :=
  ∏ i, s i ^ (a i : ℕ)

theorem exists_span_pMonomial_eq_top_finrank_eq_pow (p : ℕ) [hp : Fact p.Prime] (L : Type u) [Field L] [CharP L p] :
    ∀ (n : ℕ) (F : Type u) [Field F] [Algebra F L] [FiniteDimensional F L],
      finrank F L ≤ n → (∀ x : L, ∃ a : F, algebraMap F L a = x ^ p) →
      ∃ (e : ℕ) (s : Fin e → L), Submodule.span F (Set.range (pMonomial p s)) = ⊤ ∧
        finrank F L = p ^ e := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ h _
    have := Module.finrank_pos (R := F) (M := L); omega
  | succ n ih =>
    intro F _ _ _ hn hpow
    by_cases htop : ∀ g : L, g ∈ (⊥ : IntermediateField F L)
    · have hall : ∀ w : L, ∃ c : F, c • (1 : L) = w := fun w => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (htop w)
        exact ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩
      refine ⟨0, Fin.elim0, ?_, ?_⟩
      · refine eq_top_iff.2 fun w _ => ?_
        obtain ⟨c, rfl⟩ := hall w
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.elim0, ?_⟩)
        simp [pMonomial]
      · rw [pow_zero]; exact (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).2 hall
    · push_neg at htop
      obtain ⟨g, hg⟩ := htop
      have hx : IsIntegral F g := IsIntegral.of_finite F g
      obtain ⟨a, ha⟩ := hpow g
      have hirr : Irreducible (X ^ p - C a) := by
        refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hg ?_
        have h1 : frobenius L p (algebraMap F L b) = frobenius L p g := by
          rw [frobenius_def, frobenius_def, ← map_pow, hb, ha]
        rw [IntermediateField.mem_bot]
        exact ⟨b, frobenius_inj L p h1⟩
      have hmin : X ^ p - C a = minpoly F g :=
        minpoly.eq_of_irreducible_of_monic hirr (by simp [ha]) (monic_X_pow_sub_C a hp.out.ne_zero)
      have hdeg : finrank F F⟮g⟯ = p := by
        rw [adjoin.finrank hx, ← hmin, natDegree_X_pow_sub_C]
      have : FiniteDimensional F⟮g⟯ L := FiniteDimensional.right F F⟮g⟯ L
      have htow := Module.finrank_mul_finrank F F⟮g⟯ L
      have hpos := Module.finrank_pos (R := F⟮g⟯) (M := L)
      have h2 : 2 * finrank F⟮g⟯ L ≤ p * finrank F⟮g⟯ L := Nat.mul_le_mul_right _ hp.out.two_le
      have hle : finrank F⟮g⟯ L ≤ n := by rw [hdeg] at htow; omega
      have hpow' : ∀ x : L, ∃ a' : F⟮g⟯, algebraMap F⟮g⟯ L a' = x ^ p := fun x => by
        obtain ⟨c, hc⟩ := hpow x
        exact ⟨algebraMap F F⟮g⟯ c, by rw [← IsScalarTower.algebraMap_apply]; exact hc⟩
      obtain ⟨e, t, hspan, hrank⟩ := ih F⟮g⟯ hle hpow'
      refine ⟨e + 1, Fin.cons g t, ?_, ?_⟩
      · let S : Set F⟮g⟯ := (fun i : ℕ => (AdjoinSimple.gen F g) ^ i) '' Set.Iio p
        have hS : Submodule.span F S = ⊤ := by
          let pb := adjoin.powerBasis hx
          have hdim : pb.dim = p := by
            show (minpoly F g).natDegree = p
            rw [← hmin, natDegree_X_pow_sub_C]
          refine eq_top_iff.2 (pb.basis.span_eq ▸ Submodule.span_mono ?_)
          rintro _ ⟨i, rfl⟩
          refine ⟨i, ?_, ?_⟩
          · exact Set.mem_Iio.2 (by have := i.isLt; omega)
          · rw [PowerBasis.coe_basis]; rfl
        have hST := Submodule.span_smul_of_span_eq_top hS (Set.range (pMonomial p t))
        rw [hspan, Submodule.restrictScalars_top] at hST
        refine eq_top_iff.2 (hST ▸ Submodule.span_mono ?_)
        rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨α, rfl⟩, rfl⟩
        refine ⟨Fin.cons ⟨i, hi⟩ α, ?_⟩
        simp only [pMonomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        simp
      · rw [← htow, hdeg, hrank, pow_succ']

theorem hasFinitePBasis_of_isFiniteOverPthPowers (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (h : QuasiExcellentResolution.IsFiniteOverPthPowers p κ) : QuasiExcellentResolution.HasFinitePBasis p κ := by
  have : FiniteDimensional (pthPowers p κ) κ := h
  obtain ⟨e, s, hsp, hr⟩ := exists_span_pMonomial_eq_top_finrank_eq_pow p κ _ (pthPowers p κ) le_rfl
    fun x => ⟨⟨x ^ p, RingHom.mem_fieldRange.2 ⟨x, by rw [frobenius_def]⟩⟩, rfl⟩
  refine ⟨e, s, linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge ?_, hsp⟩
  rw [hr]; simp

theorem hasFinitePBasis_iff_isFiniteOverPthPowers (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] :
    QuasiExcellentResolution.HasFinitePBasis p κ ↔ QuasiExcellentResolution.IsFiniteOverPthPowers p κ :=
  ⟨isFiniteOverPthPowers_of_hasFinitePBasis p κ, hasFinitePBasis_of_isFiniteOverPthPowers p κ⟩

theorem hasFinitePBasis_iff_isFrobeniusFinite (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] :
    QuasiExcellentResolution.HasFinitePBasis p κ ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p κ :=
  (hasFinitePBasis_iff_isFiniteOverPthPowers p κ).trans (isFrobeniusFinite_iff_isFiniteOverPthPowers p κ).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.EmbeddedResolutionComparison
