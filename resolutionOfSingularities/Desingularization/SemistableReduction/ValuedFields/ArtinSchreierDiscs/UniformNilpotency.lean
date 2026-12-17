import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FiniteFibers
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P}

namespace IntegralBasis
variable (hB : IntegralBasis w d bas)
include hB

lemma span_quotient_basis_eq_top_of_isInDomain {z : Fin j → P} (hz : IsInDomain z) :
    Submodule.span P (Set.range fun i => Ideal.Quotient.mkₐ P (vanishingIdeal w z) (hB.basis i)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : Ideal.Quotient.mk (vanishingIdeal w z) x = Ideal.Quotient.mkₐ P (vanishingIdeal w z)
      (∑ i, evalAt z (coeff hB (x : series j P) i) • hB.basis i) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact hB.exists_decomposition hz x
  rw [hx, _root_.map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma finrank_le {z : Fin j → P} (hz : IsInDomain z) :
    Module.finrank P (bounded (Fin j) P ⧸ vanishingIdeal w z) ≤ d := by
  have := finrank_range_le_card (R := P) (fun i => Ideal.Quotient.mkₐ P (vanishingIdeal w z) (hB.basis i))
  rwa [Set.finrank, hB.span_quotient_basis_eq_top_of_isInDomain hz, finrank_top, Fintype.card_fin] at this

lemma exists_uniform_nilpotency {z : Fin j → P} (hz : IsInDomain z) (y : bounded (Fin j) P ⧸ vanishingIdeal w z) (hy : IsNilpotent y) :
    y ^ d = 0 := by
  obtain ⟨n, hn⟩ := hy
  have := hB.finite_quotient hz (vanishingIdeal w z) le_rfl
  have h1 : LinearMap.ker (LinearMap.mulLeft P y ^ n) = ⊤ := by
    rw [LinearMap.pow_mulLeft, hn, LinearMap.mulLeft_zero_eq_zero, LinearMap.ker_zero]
  have h3 : (1 : bounded (Fin j) P ⧸ vanishingIdeal w z) ∈
      LinearMap.ker (LinearMap.mulLeft P y ^ Module.finrank P (bounded (Fin j) P ⧸ vanishingIdeal w z)) :=
    Module.End.ker_pow_le_ker_pow_finrank _ n (h1 ▸ Submodule.mem_top)
  rw [LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at h3
  rw [← Nat.sub_add_cancel (hB.finrank_le hz), pow_add, h3, mul_zero]

theorem fiber_pow_mem [IsAlgClosed P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hrad : radical p w)
    {f : series j P} (hf : IsBounded f)
    (hconst : ∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (w m) = evalAt a' (w m)) →
      evalAt a f = evalAt a' f)
    {z a : Fin j → P} (hz : IsInDomain z) (ha : IsInDomain a) (haz : ∀ m, evalAt a (w m) = z m) {N : ℕ}
    (hN : d ≤ p ^ N) :
    (⟨f ^ p ^ N - C (evalAt a f ^ p ^ N), hasBoundedCoeffs_sub (hasBoundedCoeffs_pow hf _) (hasBoundedCoeffs_C _)⟩ :
      bounded (Fin j) P) ∈ vanishingIdeal w z := by
  set c := evalAt a f with hc
  have := hB.finite_quotient hz (vanishingIdeal w z) le_rfl
  have : IsArtinianRing (bounded (Fin j) P ⧸ vanishingIdeal w z) := IsArtinianRing.of_finite P _
  set y : bounded (Fin j) P ⧸ vanishingIdeal w z :=
    Ideal.Quotient.mk _ ((⟨f, hf⟩ : bounded (Fin j) P) - algebraMap P _ c) with hy
  have hyJ : y ∈ (⊥ : Ideal (bounded (Fin j) P ⧸ vanishingIdeal w z)).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let M := m.comap (Ideal.Quotient.mk (vanishingIdeal w z))
    have : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hIM : vanishingIdeal w z ≤ M := fun x hx => by
      show Ideal.Quotient.mk (vanishingIdeal w z) x ∈ m
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact m.zero_mem
    obtain ⟨χ, hχ0, hχ⟩ := hB.exists_character hz M hIM
    obtain ⟨a', ha', hχa, ha'z⟩ := exists_point_of_character hB hp.out.pos hrad hz χ hχ
    have h0 : χ ((⟨f, hf⟩ : bounded (Fin j) P) - algebraMap P _ c) = 0 := by
      rw [_root_.map_sub, AlgHom.commutes, hχa, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
      exact hconst a' a ha' ha fun m => by rw [ha'z, haz]
    exact (hχ0 _).1 h0
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := bounded (Fin j) P ⧸ vanishingIdeal w z)
  have hyn : IsNilpotent y := ⟨n, by
    have := Ideal.pow_mem_pow hyJ n
    rw [hn, Ideal.zero_eq_bot] at this
    exact (Submodule.mem_bot _).1 this⟩
  have hyq : y ^ p ^ N = 0 := by
    rw [← Nat.sub_add_cancel hN, pow_add, hB.exists_uniform_nilpotency hz y hyn, mul_zero]
  have hchar : CharP (bounded (Fin j) P) p :=
    charP_of_injective_algebraMap (algebraMap P (bounded (Fin j) P)).injective p
  have heq : ((⟨f, hf⟩ : bounded (Fin j) P) - algebraMap P _ c) ^ p ^ N =
      ⟨f ^ p ^ N - C (c ^ p ^ N), hasBoundedCoeffs_sub (hasBoundedCoeffs_pow hf _) (hasBoundedCoeffs_C _)⟩ := by
    rw [sub_pow_char_pow]
    apply Subtype.ext
    simp [algebraMap_powerSeries, _root_.map_pow]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← heq, _root_.map_pow]
  exact hyq

end IntegralBasis
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber
