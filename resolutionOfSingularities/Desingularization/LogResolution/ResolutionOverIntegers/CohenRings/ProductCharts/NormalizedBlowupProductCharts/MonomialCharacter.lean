import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LaurentMonomialCoeffs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem fractionNorm_one : fractionNorm Vp 1 = 1 := by
  rw [← map_one (algebraMap O (FractionRing O)), ExistsChartFormOfTiltPoint.norm_algebraMap, map_one]

theorem fractionNorm_neg (x : FractionRing O) : fractionNorm Vp (-x) = fractionNorm Vp x := by
  rw [show -x = algebraMap O (FractionRing O) (-1) * x by simp, NormFunctionTransfer.fractionNorm_mul, NormFunctionTransfer.fractionNorm_algebraMap,
    Valuation.map_neg, Valuation.map_one, one_mul]

theorem fractionNorm_add_le_max (x y : FractionRing O) : fractionNorm Vp (x + y) ≤ max (fractionNorm Vp x) (fractionNorm Vp y) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_add_le_max Vp x y

theorem fractionNorm_sub_le_max (x y : FractionRing O) : fractionNorm Vp (x - y) ≤ max (fractionNorm Vp x) (fractionNorm Vp y) := by
  rw [sub_eq_add_neg]
  exact (fractionNorm_add_le_max Vp _ _).trans_eq (by rw [fractionNorm_neg])

theorem fractionNorm_eq_of_sub_lt {x y : FractionRing O} (h : fractionNorm Vp (x - y) < fractionNorm Vp y) : fractionNorm Vp x = fractionNorm Vp y := by
  have h1 : fractionNorm Vp x ≤ max (fractionNorm Vp (x - y)) (fractionNorm Vp y) := by
    have := fractionNorm_add_le_max Vp (x - y) y
    rwa [sub_add_cancel] at this
  have h2 : fractionNorm Vp y ≤ max (fractionNorm Vp (x - y)) (fractionNorm Vp x) := by
    have := fractionNorm_sub_le_max Vp x (x - y)
    rwa [sub_sub_cancel, max_comm] at this
  apply le_antisymm (h1.trans (max_le h.le le_rfl))
  rcases le_total (fractionNorm Vp (x - y)) (fractionNorm Vp x) with hh | hh
  · exact h2.trans (max_le hh le_rfl)
  · exact absurd (h2.trans (max_le le_rfl hh)) (not_le.2 h)

theorem fractionNorm_le_one_of_sub_lt_one {x y : FractionRing O} (h : (fractionNorm Vp (x - y) : ℝ) < 1) (hy : (fractionNorm Vp y : ℝ) ≤ 1) :
    fractionNorm Vp x ≤ 1 := by
  have := fractionNorm_add_le_max Vp (x - y) y
  rw [sub_add_cancel] at this
  exact this.trans (max_le (by exact_mod_cast h.le) (by exact_mod_cast hy))

variable [IsDomain O]

def IsOneUnit (x : FractionRing O) : Prop := fractionNorm Vp (x - 1) < 1

theorem IsOneUnit.fractionNorm_eq_one {x : FractionRing O} (h : IsOneUnit Vp x) : fractionNorm Vp x = 1 := by
  rw [← fractionNorm_one Vp]
  apply fractionNorm_eq_of_sub_lt
  rw [fractionNorm_one]
  exact h

theorem IsOneUnit.ne_zero {x : FractionRing O} (h : IsOneUnit Vp x) : x ≠ 0 := by
  intro h0
  have := h.fractionNorm_eq_one
  rw [h0, ← map_zero (algebraMap O (FractionRing O)), ExistsChartFormOfTiltPoint.norm_algebraMap, map_zero] at this
  exact zero_ne_one this

theorem IsOneUnit.mul {x y : FractionRing O} (hx : IsOneUnit Vp x) (hy : IsOneUnit Vp y) : IsOneUnit Vp (x * y) := by
  unfold IsOneUnit
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  refine lt_of_le_of_lt (fractionNorm_add_le_max Vp _ _) (max_lt ?_ hx)
  rw [NormFunctionTransfer.fractionNorm_mul, hx.fractionNorm_eq_one, one_mul]
  exact hy

theorem IsOneUnit.inv {x : FractionRing O} (hx : IsOneUnit Vp x) : IsOneUnit Vp x⁻¹ := by
  unfold IsOneUnit
  rw [show x⁻¹ - 1 = x⁻¹ * -(x - 1) by field_simp [hx.ne_zero]; ring, NormFunctionTransfer.fractionNorm_mul, fractionNorm_neg]
  have : fractionNorm Vp x⁻¹ = 1 := by
    have h := NormFunctionTransfer.fractionNorm_mul Vp x x⁻¹
    rw [mul_inv_cancel₀ hx.ne_zero, fractionNorm_one, hx.fractionNorm_eq_one, one_mul] at h
    exact h.symm
  rw [this, one_mul]
  exact hx

end

section
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {π : IdealSheaf kb K} {R : Subalgebra kb K}
  (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R))

theorem laurentMonomial_add (a b : Fin C.r → ℤ) : laurentMonomial C (a + b) = laurentMonomial C a * laurentMonomial C b := by
  simp [laurentMonomial, zpow_add, Finset.prod_mul_distrib]

theorem laurentMonomial_zero : laurentMonomial C 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_nsmul (n : ℕ) (a : Fin C.r → ℤ) : laurentMonomial C (n • a) = laurentMonomial C a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_mem_boundaryMonoid (hπR : π R ⊆ (R : Set K)) {q : Fin C.r → ℤ} (hq : q ∈ C.Q) : laurentMonomial C q ∈ boundaryMonoid π R := by
  obtain ⟨a0, ha0, hcof, hrad⟩ := C.bdry
  refine ⟨laurentMonomial_mem C hq, Units.ne_zero _, fun x hx => ?_⟩
  have h1 : laurentMonomial C a0 ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R {laurentMonomial C q} := by
    obtain ⟨n, hn⟩ := hcof q hq
    refine ⟨laurentMonomial_mem C ha0, n, ?_⟩
    rw [← laurentMonomial_nsmul, show n • a0 = q + (n • a0 - q) by abel, laurentMonomial_add]
    show _ ∈ (Submodule.span R {laurentMonomial C q} : Set K)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨laurentMonomial C (n • a0 - q), laurentMonomial_mem C hn⟩, by rw [Subalgebra.smul_def]; ring⟩
  have h2 : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R {laurentMonomial C a0} := by
    rw [← hrad]
    exact ⟨hπR hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩
  exact mem_radicalIn_of_subset_radicalIn (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact h1) h2

theorem exists_eq_sub_of_mem_monoid (v : Fin C.r → ℤ) : ∃ q1 ∈ C.Q, ∃ q2 ∈ C.Q, v = q1 - q2 := by
  have hv : v ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by rw [C.gen]; trivial
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, C.Q.zero_mem, by simp⟩
  | zero => exact ⟨0, C.Q.zero_mem, 0, C.Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, C.Q.add_mem ha hc, b + d, C.Q.add_mem hb hd, by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [IsDomain O] {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
  {π : IdealSheaf kb K} {R : Subalgebra kb K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R)) {z : TiltPoint Vp kb K} (hRz : R ≤ z.R)
  (ψ : R →+* FractionRing O)

open Classical in
noncomputable def monomialCharacter (q : Fin C.r → ℤ) : FractionRing O :=
  if hq : q ∈ C.Q then ψ ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ / z.η ⟨laurentMonomial C q, hRz (laurentMonomial_mem C hq)⟩ else 1

theorem monomialCharacter_eq_div {q : Fin C.r → ℤ} (hq : q ∈ C.Q) :
    monomialCharacter Vp C hRz ψ q = ψ ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ / z.η ⟨laurentMonomial C q, hRz (laurentMonomial_mem C hq)⟩ := dif_pos hq

theorem laurentMonomial_add_mk {q q' : Fin C.r → ℤ} (hq : q ∈ C.Q) (hq' : q' ∈ C.Q) :
    (⟨laurentMonomial C (q + q'), laurentMonomial_mem C (C.Q.add_mem hq hq')⟩ : R) = ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ * ⟨laurentMonomial C q', laurentMonomial_mem C hq'⟩ :=
  Subtype.ext (laurentMonomial_add C q q')

theorem monomialCharacter_add {q q' : Fin C.r → ℤ} (hq : q ∈ C.Q) (hq' : q' ∈ C.Q) :
    monomialCharacter Vp C hRz ψ (q + q') = monomialCharacter Vp C hRz ψ q * monomialCharacter Vp C hRz ψ q' := by
  rw [monomialCharacter_eq_div Vp C hRz ψ (C.Q.add_mem hq hq'), monomialCharacter_eq_div Vp C hRz ψ hq, monomialCharacter_eq_div Vp C hRz ψ hq', laurentMonomial_add_mk C hq hq',
    map_mul]
  have hz : z.η ⟨laurentMonomial C (q + q'), hRz (laurentMonomial_mem C (C.Q.add_mem hq hq'))⟩ =
      z.η ⟨laurentMonomial C q, hRz (laurentMonomial_mem C hq)⟩ * z.η ⟨laurentMonomial C q', hRz (laurentMonomial_mem C hq')⟩ := by
    rw [← map_mul]
    exact congrArg z.η (Subtype.ext (laurentMonomial_add C q q'))
  rw [hz, mul_div_mul_comm]

theorem monomialCharacter_zero : monomialCharacter Vp C hRz ψ 0 = 1 := by
  rw [monomialCharacter_eq_div Vp C hRz ψ C.Q.zero_mem]
  have h1 : (⟨laurentMonomial C 0, laurentMonomial_mem C C.Q.zero_mem⟩ : R) = 1 := Subtype.ext (laurentMonomial_zero C)
  have h2 : (⟨laurentMonomial C 0, hRz (laurentMonomial_mem C C.Q.zero_mem)⟩ : z.R) = 1 := Subtype.ext (laurentMonomial_zero C)
  rw [h1, h2, map_one, map_one, div_one]

end

end ResidueExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
