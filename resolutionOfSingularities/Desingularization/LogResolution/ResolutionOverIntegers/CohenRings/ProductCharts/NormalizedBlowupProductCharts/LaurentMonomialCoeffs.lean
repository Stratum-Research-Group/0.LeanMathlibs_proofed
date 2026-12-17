import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ResidueExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal

universe u

variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

section
variable {R : Subalgebra kb K}

def spanComapIdeal (R : Subalgebra kb K) (S : Set K) : Ideal R := (Submodule.span R S).comap (Algebra.linearMap R K)

theorem mem_spanComapIdeal {S : Set K} (r : R) : r ∈ spanComapIdeal R S ↔ (r : K) ∈ Submodule.span R S := Iff.rfl

theorem mem_radicalIn_iff {S : Set K} (y : K) :
    y ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R S ↔ ∃ hy : y ∈ R, (⟨y, hy⟩ : R) ∈ (spanComapIdeal R S).radical := by
  constructor
  · rintro ⟨hy, n, hn⟩
    exact ⟨hy, n, by rw [mem_spanComapIdeal, SubmonoidClass.coe_pow]; exact hn⟩
  · rintro ⟨hy, n, hn⟩
    refine ⟨hy, n, ?_⟩
    rw [mem_spanComapIdeal, SubmonoidClass.coe_pow] at hn; exact hn

theorem mem_radicalIn_of_subset_radicalIn {S : Set K} {m g : K} (hS : S ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R {m}) (hg : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R S) :
    g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R {m} := by
  have key : ∀ x ∈ Submodule.span R S, ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ (spanComapIdeal R {m}).radical := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact (mem_radicalIn_iff x).1 (hS hx)
    | zero => exact ⟨zero_mem R, (spanComapIdeal R {m}).radical.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx, hx'⟩ := hx; obtain ⟨hy, hy'⟩ := hy
      exact ⟨add_mem hx hy, (spanComapIdeal R {m}).radical.add_mem hx' hy'⟩
    | smul r x _ hx =>
      obtain ⟨hx, hx'⟩ := hx
      refine ⟨by rw [Subalgebra.smul_def]; exact mul_mem r.2 hx, ?_⟩
      have := (spanComapIdeal R {m}).radical.mul_mem_left r hx'
      convert this using 1
  obtain ⟨hgR, n, hn⟩ := hg
  obtain ⟨_, h2⟩ := key _ hn
  refine (mem_radicalIn_iff g).2 ⟨hgR, ?_⟩
  rw [← Ideal.radical_idem]
  exact ⟨n, by convert h2 using 1⟩

end

section
variable {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)

noncomputable abbrev laurentMonomial (a : Fin C.r → ℤ) : K := ((∏ i, C.e i ^ a i : Kˣ) : K)

noncomputable def onePlusXUnit (i : Fin C.r) : (MvPowerSeries (TaylorVars C) ℤ)ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + X (Sum.inl i) : MvPowerSeries (TaylorVars C) ℤ)).unit

noncomputable def prodOnePlusXPow (a : Fin C.r → ℤ) : MvPowerSeries (TaylorVars C) ℤ :=
  ((∏ i, onePlusXUnit C i ^ a i : (MvPowerSeries (TaylorVars C) ℤ)ˣ) : MvPowerSeries (TaylorVars C) ℤ)

theorem apply_laurentMonomial_of_isLogTaylorTranslation (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT) (a : Fin C.r → ℤ) :
    τT (laurentMonomial C a) = MvPowerSeries.C (laurentMonomial C a) * MvPowerSeries.map (Int.castRingHom K) (prodOnePlusXPow C a) := by
  let M : MvPowerSeries (TaylorVars C) ℤ →+* MvPowerSeries (TaylorVars C) K := MvPowerSeries.map (Int.castRingHom K)
  let Cm : K →+* MvPowerSeries (TaylorVars C) K := MvPowerSeries.C
  have hU : ∀ i, Units.map τT.toRingHom.toMonoidHom (C.e i) =
      Units.map Cm.toMonoidHom (C.e i) * Units.map M.toMonoidHom (onePlusXUnit C i) := by
    intro i; ext
    simp [hT.1 i, onePlusXUnit, M, Cm]
  have key : Units.map τT.toRingHom.toMonoidHom (∏ i, C.e i ^ a i) =
      Units.map Cm.toMonoidHom (∏ i, C.e i ^ a i) * Units.map M.toMonoidHom (∏ i, onePlusXUnit C i ^ a i) := by
    simp only [map_prod, map_zpow, hU, mul_zpow, Finset.prod_mul_distrib]
  exact congrArg Units.val key

end
end ResidueExpansion

namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal

universe u

variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

section
variable {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)

theorem coeff_apply_laurentMonomial_of_isLogTaylorTranslation (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT) (a : Fin C.r → ℤ)
    (d : TaylorVars C →₀ ℕ) : coeff d (τT (laurentMonomial C a)) = laurentMonomial C a * ((coeff d (prodOnePlusXPow C a) : ℤ) : K) := by
  rw [apply_laurentMonomial_of_isLogTaylorTranslation C τT hT, coeff_C_mul, coeff_map, eq_intCast]

theorem laurentMonomial_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : laurentMonomial C a ∈ R := by
  by_cases h : a = 0
  · subst h; simp
  have : laurentMonomial C a ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R := by
    rw [C.maxl]; exact Submodule.subset_span (Set.mem_union_left _ ⟨a, ha, h, rfl⟩)
  exact this.1

theorem hasCoeffsIn_spanIn_laurentMonomial (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT) (a : Fin C.r → ℤ) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {laurentMonomial C a}) (τT (laurentMonomial C a)) := fun d => by
  rw [coeff_apply_laurentMonomial_of_isLogTaylorTranslation C τT hT]
  show _ ∈ (Submodule.span R {laurentMonomial C a} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨((coeff d (prodOnePlusXPow C a) : ℤ) : R), by rw [Subalgebra.smul_def]; push_cast; ring⟩

end

theorem hasCoeffsIn_spanIn_of_mem_boundaryMonoid (hTaylorMapPreservesMonomialDivisors : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorMapPreservesMonomialDivisors kb) {π : IdealSheaf kb K} {R : Subalgebra kb K}
    (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R)) (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (h0 : ∀ f, constantCoeff (τT f) = f)
    (hco : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) (τT f)) (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT) (hpt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R)
    (m : K) (hm : m ∈ boundaryMonoid π R) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {m}) (τT m) := by
  obtain ⟨a0, ha0, -, hrad⟩ := C.bdry
  have hg : laurentMonomial C a0 ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R {m} := by
    refine mem_radicalIn_of_subset_radicalIn (S := π R) hm.2.2 ?_
    rw [hrad]
    exact ⟨laurentMonomial_mem C ha0, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  exact hTaylorMapPreservesMonomialDivisors K R hpt τT (laurentMonomial C a0) m h0 hco (laurentMonomial_mem C ha0) (Units.ne_zero _) (hasCoeffsIn_spanIn_laurentMonomial C τT hT a0)
    hm.1 hm.2.1 hg

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem isUnitBallPoint_evalResidueExpansion (hTaylorMapPreservesMonomialDivisors : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorMapPreservesMonomialDivisors kb) {π : IdealSheaf kb K} {R : Subalgebra kb K}
    (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R)) (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (h0 : ∀ f, constantCoeff (τT f) = f)
    (hco : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) (τT f)) (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT)
    {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R) (hpt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R)
    (hmz : ∀ m ∈ boundaryMonoid π R, z.seminorm m ≠ 0)
    (hϖ : ∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ f ∈ π R, z.seminorm f ≤ (Vp.v ϖ : ℝ))
    (a : Fin (numVars C) → O) (ha : ∀ i, Vp.v (a i) < 1) (ev : MvPowerSeries (Fin (numVars C)) O →+* O)
    (hev : IsPowerSeriesEval Vp a ev) : IsUnitBallPoint Vp π R z (evalResidueExpansion Vp C τT h0 hco hzζ hc ev) := by
  obtain ⟨ϖ0, hϖ0, hb0⟩ := hϖ
  obtain ⟨ϖ, hϖ1, hϖa, hϖb⟩ : ∃ ϖ : O, Vp.v ϖ < 1 ∧ Vp.v ϖ0 ≤ Vp.v ϖ ∧ (Finset.univ.sup fun i => Vp.v (a i)) ≤ Vp.v ϖ := by
    by_cases h : ∀ i, Vp.v (a i) ≤ Vp.v ϖ0
    · exact ⟨ϖ0, hϖ0, le_rfl, Finset.sup_le fun i _ => h i⟩
    · push Not at h
      obtain ⟨i0, hi0⟩ := h
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => Vp.v (a i)) ⟨i0, Finset.mem_univ _⟩
      exact ⟨a i, ha i, hi0.le.trans (hi i0 (Finset.mem_univ _)), Finset.sup_le fun l _ => hi l (Finset.mem_univ _)⟩
  have hnear : ∀ f : R, fractionNorm Vp (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) ≤ Vp.v ϖ := fun f => by
    have := fractionNorm_evalResidueExpansion_sub_le Vp C τT h0 hco hzζ hc a ev hev f 1 le_rfl (fun _ => Vp.le_one _)
    rw [one_mul] at this
    exact this.trans hϖb
  have hz0 : ∀ f ∈ π R, z.seminorm f ≤ (Vp.v ϖ : ℝ) := fun f hf => (hb0 f hf).trans (by exact_mod_cast hϖa)
  refine ⟨le_support_of_liesOverSeminormPoint Vp hzζ hc, ϖ, hϖ1, hz0, fun f hf => ?_, fun f => by exact_mod_cast hnear f, fun f hf => ?_⟩
  · have h1 := NormFunctionTransfer.fractionNorm_add_le_max Vp (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩)
      (z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩)
    rw [sub_add_cancel] at h1
    have h2 := hz0 f hf
    rw [seminorm_eq_fractionNorm_of_mem Vp _ (le_support_of_liesOverSeminormPoint Vp hzζ hc f.2)] at h2
    exact_mod_cast h1.trans (max_le (hnear f) (by exact_mod_cast h2))
  set s := fractionNorm Vp (z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) with hs
  have hzs : z.seminorm f = s := seminorm_eq_fractionNorm_of_mem Vp _ _
  have hs1 : s ≤ 1 := by
    have := seminorm_le_one_of_mem Vp hzζ hc f f.2; rw [hzs] at this; exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from s.2) with h | h
    · exact absurd (hzs.trans h.symm) (hmz _ hf)
    · exact h
  have hF : ∀ x, Vp.v (coeff x (residueExpansion Vp C τT h0 hco hzζ hc f)) ≤ s := by
    intro x
    obtain ⟨d, hd⟩ := exists_coeff_numberedTaylorMap_eq C τT f x
    have hmem := hasCoeffsIn_spanIn_of_mem_boundaryMonoid hTaylorMapPreservesMonomialDivisors C τT h0 hco hT hpt f hf d
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    have hrf : r • (f : K) ∈ z.R := le_support_of_liesOverSeminormPoint Vp hzζ hc (by rw [Subalgebra.smul_def]; exact mul_mem r.2 f.2)
    rw [← ExistsChartFormOfTiltPoint.norm_algebraMap Vp, algebraMap_coeff_residueExpansion, residueMap_congr Vp z (hd.trans hr.symm) _ hrf]
    have : (⟨r • (f : K), hrf⟩ : z.R) = Subalgebra.inclusion (le_support_of_liesOverSeminormPoint Vp hzζ hc) (r * f) :=
      Subtype.ext (by simp [Subalgebra.smul_def])
    rw [this, map_mul, map_mul, NormFunctionTransfer.fractionNorm_mul]
    have hr1 : fractionNorm Vp (z.η (Subalgebra.inclusion (le_support_of_liesOverSeminormPoint Vp hzζ hc) r)) ≤ 1 := by
      have := seminorm_le_one_of_mem Vp hzζ hc r r.2
      rw [seminorm_eq_fractionNorm_of_mem Vp _ (le_support_of_liesOverSeminormPoint Vp hzζ hc r.2)] at this; exact_mod_cast this
    exact mul_le_of_le_one_left zero_le hr1
  have key := fractionNorm_evalResidueExpansion_sub_le Vp C τT h0 hco hzζ hc a ev hev f s hs1 hF
  rw [hzs]
  have hsup := sup_v_lt_one Vp a ha
  calc (fractionNorm Vp (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) : ℝ)
      ≤ (s : ℝ) * (Finset.univ.sup fun i => Vp.v (a i) : ℝ≥0) := by exact_mod_cast key
    _ < s := mul_lt_of_lt_one_right hs0 (by exact_mod_cast hsup)

end ResidueExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
