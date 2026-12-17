import Desingularization.SemistableReduction.PthRootSeries.FiniteFibers
open MvPowerSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasisOverSubst
variable (hB : IsOrthonormalBasisOverSubst w d bas)
include hB

lemma span_range_mk_boundedBasis_eq_top {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    Submodule.span P (Set.range fun i => Ideal.Quotient.mkₐ P (fiberIdeal w z) (hB.boundedBasis i)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : Ideal.Quotient.mk (fiberIdeal w z) x = Ideal.Quotient.mkₐ P (fiberIdeal w z)
      (∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) • hB.boundedBasis i) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact hB.sub_sum_evalTsum_smul_mem_fiberIdeal hz x
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma finrank_quotient_fiberIdeal_le {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    Module.finrank P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z) ≤ d := by
  have := finrank_range_le_card (R := P) (fun i => Ideal.Quotient.mkₐ P (fiberIdeal w z) (hB.boundedBasis i))
  rwa [Set.finrank, hB.span_range_mk_boundedBasis_eq_top hz, finrank_top, Fintype.card_fin] at this

lemma pow_eq_zero_of_isNilpotent_quotient {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z) (hy : IsNilpotent y) :
    y ^ d = 0 := by
  obtain ⟨n, hn⟩ := hy
  have := hB.finite_quotient_of_fiberIdeal_le hz (fiberIdeal w z) le_rfl
  have h1 : LinearMap.ker (LinearMap.mulLeft P y ^ n) = ⊤ := by
    rw [LinearMap.pow_mulLeft, hn, LinearMap.mulLeft_zero_eq_zero, LinearMap.ker_zero]
  have h3 : (1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z) ∈
      LinearMap.ker (LinearMap.mulLeft P y ^ Module.finrank P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z)) :=
    Module.End.ker_pow_le_ker_pow_finrank _ n (h1 ▸ Submodule.mem_top)
  rw [LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at h3
  rw [← Nat.sub_add_cancel (hB.finrank_quotient_fiberIdeal_le hz), pow_add, h3, mul_zero]

theorem pow_sub_C_mem_fiberIdeal [IsAlgClosed P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hrad : IsRadicialOverSubst p w)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hconst : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) →
      Desingularization.NonarchimedeanAnalysis.evalTsum a f = Desingularization.NonarchimedeanAnalysis.evalTsum a' f)
    {z a : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (haz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m) {N : ℕ}
    (hN : d ≤ p ^ N) :
    (⟨f ^ p ^ N - C (Desingularization.NonarchimedeanAnalysis.evalTsum a f ^ p ^ N), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)⟩ :
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) ∈ fiberIdeal w z := by
  set c := Desingularization.NonarchimedeanAnalysis.evalTsum a f with hc
  have := hB.finite_quotient_of_fiberIdeal_le hz (fiberIdeal w z) le_rfl
  have : IsArtinianRing (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z) := IsArtinianRing.of_finite P _
  set y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z :=
    Ideal.Quotient.mk _ ((⟨f, hf⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) - algebraMap P _ c) with hy
  have hyJ : y ∈ (⊥ : Ideal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z)).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let M := m.comap (Ideal.Quotient.mk (fiberIdeal w z))
    have : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hIM : fiberIdeal w z ≤ M := fun x hx => by
      show Ideal.Quotient.mk (fiberIdeal w z) x ∈ m
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact m.zero_mem
    obtain ⟨χ, hχ0, hχ⟩ := hB.exists_algHom_eq_evalTsum_subst_of_fiberIdeal_le hz M hIM
    obtain ⟨a', ha', hχa, ha'z⟩ := exists_point_of_algHom_eq_evalAt_subst hB hp.out.pos hrad hz χ hχ
    have h0 : χ ((⟨f, hf⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) - algebraMap P _ c) = 0 := by
      rw [map_sub, AlgHom.commutes, hχa, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
      exact hconst a' a ha' ha fun m => by rw [ha'z, haz]
    exact (hχ0 _).1 h0
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z)
  have hyn : IsNilpotent y := ⟨n, by
    have := Ideal.pow_mem_pow hyJ n
    rw [hn, Ideal.zero_eq_bot] at this
    exact (Submodule.mem_bot _).1 this⟩
  have hyq : y ^ p ^ N = 0 := by
    rw [← Nat.sub_add_cancel hN, pow_add, hB.pow_eq_zero_of_isNilpotent_quotient hz y hyn, mul_zero]
  have hchar : CharP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) p :=
    charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).injective p
  have heq : ((⟨f, hf⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) - algebraMap P _ c) ^ p ^ N =
      ⟨f ^ p ^ N - C (c ^ p ^ N), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)⟩ := by
    rw [sub_pow_char_pow]
    apply Subtype.ext
    simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, map_pow]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← heq, map_pow]
  exact hyq

end IsOrthonormalBasisOverSubst
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal
