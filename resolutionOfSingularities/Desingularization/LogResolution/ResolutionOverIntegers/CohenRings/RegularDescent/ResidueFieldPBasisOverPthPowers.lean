import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ResidueFieldPBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLogChartExistence
open Module IntermediateField Polynomial IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

theorem exists_span_pMonomial_eq_top_finrank_eq_pow (p : ℕ) [hp : Fact p.Prime] (L : Type u) [Field L] [CharP L p] (H : Set L) :
    ∀ (n : ℕ) (F : Type u) [Field F] [Algebra F L] [FiniteDimensional F L],
      finrank F L ≤ n → (∀ x : L, ∃ a : F, algebraMap F L a = x ^ p) → (∀ z : L, z ∈ Algebra.adjoin F H) →
      ∃ (e : ℕ) (s : Fin e → L), Submodule.span F (Set.range (QuasiExcellentResolution.EmbeddedResolutionComparison.pMonomial p s)) = ⊤ ∧
        finrank F L = p ^ e ∧ ∀ i, s i ∈ H := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ h _ _
    have := Module.finrank_pos (R := F) (M := L); omega
  | succ n ih =>
    intro F _ _ _ hn hpow hgen
    by_cases htop : ∀ g ∈ H, g ∈ (⊥ : IntermediateField F L)
    · have hle : Algebra.adjoin F H ≤ (⊥ : IntermediateField F L).toSubalgebra :=
        Algebra.adjoin_le (fun g hg => htop g hg)
      have hall : ∀ w : L, ∃ c : F, c • (1 : L) = w := fun w => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (hle (hgen w))
        exact ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩
      refine ⟨0, Fin.elim0, ?_, ?_, fun i => i.elim0⟩
      · refine eq_top_iff.2 fun w _ => ?_
        obtain ⟨c, rfl⟩ := hall w
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.elim0, ?_⟩)
        simp [QuasiExcellentResolution.EmbeddedResolutionComparison.pMonomial]
      · rw [pow_zero]; exact (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).2 hall
    · push Not at htop
      obtain ⟨g, hgH, hg⟩ := htop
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
      have hgen' : ∀ z : L, z ∈ Algebra.adjoin F⟮g⟯ H := by
        intro z
        have hle' : ∀ y ∈ Algebra.adjoin F H, y ∈ Algebra.adjoin F⟮g⟯ H := by
          intro y hy
          induction hy using Algebra.adjoin_induction with
          | mem x hx => exact Algebra.subset_adjoin hx
          | algebraMap r =>
            rw [IsScalarTower.algebraMap_apply F F⟮g⟯ L]
            exact Subalgebra.algebraMap_mem _ _
          | add x y _ _ hx hy => exact add_mem hx hy
          | mul x y _ _ hx hy => exact mul_mem hx hy
        exact hle' z (hgen z)
      obtain ⟨e, t, hspan, hrank, htH⟩ := ih F⟮g⟯ hle hpow' hgen'
      refine ⟨e + 1, Fin.cons g t, ?_, ?_, ?_⟩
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
        have hST := Submodule.span_smul_of_span_eq_top hS (Set.range (QuasiExcellentResolution.EmbeddedResolutionComparison.pMonomial p t))
        rw [hspan, Submodule.restrictScalars_top] at hST
        refine eq_top_iff.2 (hST ▸ Submodule.span_mono ?_)
        rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨α, rfl⟩, rfl⟩
        refine ⟨Fin.cons ⟨i, hi⟩ α, ?_⟩
        simp only [QuasiExcellentResolution.EmbeddedResolutionComparison.pMonomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        simp
      · rw [← htow, hdeg, hrank, pow_succ']
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hgH
        · simpa using htH i

theorem exists_isPBasis_mem_of_closure_eq (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] (hfin : QuasiExcellentResolution.IsFiniteOverPthPowers p k)
    (H : Set k) (hH : ∀ z : k, z ∈ Subring.closure (Set.range (frobenius k p) ∪ H)) :
    ∃ (d : ℕ) (b : Fin d → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b ∧ ∀ i, b i ∈ H := by
  have : FiniteDimensional (QuasiExcellentResolution.pthPowers p k) k := hfin
  have hgen : ∀ z : k, z ∈ Algebra.adjoin (QuasiExcellentResolution.pthPowers p k) H := by
    intro z
    have hle : Subring.closure (Set.range (frobenius k p) ∪ H) ≤
        (Algebra.adjoin (QuasiExcellentResolution.pthPowers p k) H).toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨y, rfl⟩ | hy)
      · exact (Algebra.adjoin (QuasiExcellentResolution.pthPowers p k) H).algebraMap_mem
          (⟨frobenius k p y, RingHom.mem_fieldRange.2 ⟨y, rfl⟩⟩ : QuasiExcellentResolution.pthPowers p k)
      · exact Algebra.subset_adjoin hy
    exact hle (hH z)
  obtain ⟨e, s, hsp, hr, hsH⟩ := exists_span_pMonomial_eq_top_finrank_eq_pow p k H _ (QuasiExcellentResolution.pthPowers p k) le_rfl
    (fun x => ⟨⟨x ^ p, RingHom.mem_fieldRange.2 ⟨x, by rw [frobenius_def]⟩⟩, rfl⟩) hgen
  refine ⟨e, s, ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge ?_, hsp⟩, hsH⟩
  show Fintype.card (Fin e → Fin p) = finrank (QuasiExcellentResolution.pthPowers p k) k
  rw [hr]; simp

theorem isFiniteOverPthPowers_residueField_of_frobenius_finite (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (hF : (frobenius R p).Finite) (P : Ideal R) [P.IsPrime] (L : Type u) [CommRing L] [Algebra R L]
    [IsLocalization.AtPrime L P] [IsLocalRing L] [CharP (ResidueField L) p] :
    QuasiExcellentResolution.IsFiniteOverPthPowers p (ResidueField L) := by
  classical
  obtain ⟨G, hG⟩ := CompletedCoordinateChart.PBasisLocalization.exists_finset_sum_pow_mul_of_frobenius_finite p hF
  set k := ResidueField L
  let f : R →+* k := (residue L).comp (algebraMap R L)
  refine ⟨⟨G.image f, ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨w, rfl⟩ := residue_surjective z
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl w
  obtain ⟨c, hc⟩ := hG (a * (s : R) ^ (p - 1))
  have hs : f s ≠ 0 := by
    intro h0
    have hu : IsUnit (algebraMap R L s) := IsLocalization.map_units L s
    exact (residue_ne_zero_iff_isUnit _).2 hu h0
  have hkey : residue L (IsLocalization.mk' L a s) * f s ^ p = ∑ g ∈ G, f (c g) ^ p * f g := by
    have h1 : IsLocalization.mk' L a s * algebraMap R L s ^ p =
        algebraMap R L (a * (s : R) ^ (p - 1)) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
      conv_lhs => rw [hp1, pow_succ, ← mul_assoc, mul_comm _ (algebraMap R L s ^ (p - 1)), mul_assoc,
        IsLocalization.mk'_spec]
      rw [map_mul, map_pow, mul_comm]
    have h2 := congrArg (residue L) h1
    rw [map_mul, map_pow] at h2
    have h3 : residue L (IsLocalization.mk' L a s) * f s ^ p = f (a * (s : R) ^ (p - 1)) := h2
    rw [h3, hc]
    simp only [f, RingHom.comp_apply, map_sum, map_mul, map_pow]
  have hz : residue L (IsLocalization.mk' L a s) = ∑ g ∈ G, (f (c g) / f s) ^ p * f g := by
    have hsp : f s ^ p ≠ 0 := pow_ne_zero _ hs
    calc residue L (IsLocalization.mk' L a s)
        = residue L (IsLocalization.mk' L a s) * f s ^ p / f s ^ p := (mul_div_cancel_right₀ _ hsp).symm
      _ = (∑ g ∈ G, f (c g) ^ p * f g) / f s ^ p := by rw [hkey]
      _ = ∑ g ∈ G, (f (c g) / f s) ^ p * f g := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [div_pow]; ring
  rw [hz]
  refine Submodule.sum_mem _ fun g hg => ?_
  have : (f (c g) / f s) ^ p * f g =
      (⟨(f (c g) / f s) ^ p, ⟨f (c g) / f s, by simp [frobenius_def, div_pow]⟩⟩ :
        QuasiExcellentResolution.pthPowers p k) • f g := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simpa using ⟨g, hg, rfl⟩))

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
