import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.VisibleMotion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem preservesCoeffsDescendsToSpecialization (hA : CoeffSpanProperties k) : PreservesCoeffsDescendsToSpecialization k := Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.preservesCoeffsDescendsToSpecialization hA

theorem visibilityDescendsToSpecialization (hA : CoeffSpanProperties k) (hB : SubalgebraSpectrumProperties k) (hCB : TranslationBallCommutes k) : VisibilityDescendsToSpecialization k := by
  intro K _ _ σ σ' _ _ q φ α₀ α x ε ι v Rs z ξ M h u u' hq hα₀ hsep hTr hqv hRs hhR hh hqk hα₀k hqh hqu hqu'
    hα₀u hα₀u' hu0 hφ hα hzpt hRsz huh hu'h hφz hαz hgen hM M' hM' hvis
  by_contra hnot
  have hz : IsLocalSubalgebra z := (hB.pt hzpt).1
  obtain ⟨hξ, hzξ⟩ := hB.spec_iff.mp hgen.1
  have hαm : IsDeformation α := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, hα, coeff_rescaleSeries_const, map_zero, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hα₀]
  have hφm : IsDeformation φ := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, hφ, coeff_rescaleSeries_const, map_zero, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hq]
  have hαu : α u = C u := by rw [hα]; show rescale _ (α₀ u) = _; rw [hα₀u, rescale_C]
  have hnv1 : ∀ a : σ' →₀ ℕ, a ≠ 0 → ∀ f ∈ z, coeff a (α f) ∈ Desingularization.LogRegularModels.nonUnits z :=
    fun a ha f hf => ⟨hαz f hf a, fun hU => hnot ⟨a, ha, Or.inl ⟨f, hf, hU⟩⟩⟩
  have hbot : HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (1 : MvPowerSeries σ' K) := by
    classical
    intro d; rw [coeff_one]; split_ifs
    · exact (⊥ : Subalgebra k K).one_mem
    · exact (⊥ : Subalgebra k K).zero_mem
  obtain ⟨g, -, hg2, hgid⟩ := hCB ⊤ ⊤ α φ x ε v u hαm hφm le_rfl hsep (fun i => apply_coord_eq_of_translatesCoords hTr hφ i)
    (fun b => by rw [hφ]; show rescale _ (q (v b)) = _; rw [(hqv b).1, rescale_C])
    Algebra.mem_top hu0
    (fun f _ d hd => ⟨u ^ (Finsupp.degree d - 1) * coeff d (q f), Algebra.mem_top, by
      rw [hφ, coeff_rescaleSeries_const, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ((Finsupp.degree_eq_zero_iff d).not.mpr hd))]⟩)
    (fun i => by
      split_ifs with hε
      · exact ⟨C (x i)⁻¹ * α (x i), fun _ => Algebra.mem_top,
          by rw [map_mul, constantCoeff_C, hαm, inv_mul_cancel₀ ((hRs i).2 hε).1],
          by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ((hRs i).2 hε).1, map_one, one_mul]⟩
      · exact fun _ => Algebra.mem_top)
    (fun b => ⟨1, hbot, map_one _, by rw [mul_one, hα]; show rescale _ (α₀ (v b)) = _; rw [(hqv b).2, rescale_C]⟩)
    ⟨1, fun _ => Algebra.mem_top, map_one _, by rw [mul_one, hαu]⟩
  have hg0 : ∀ i, constantCoeff (g i) = 0 := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hg2 i 0 (congrArg Prod.snd (splitMonomial_zero (α := σ') (β := σ)))
  have hid : ∀ f, mapCoeffsSwapRingHom (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f) =
      subst (sumElimX g) (mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f)) := fun f => by
    rw [← compExpand_sumComm_eq_mapCoeffsSwapRingHom, ← compExpand_eq_mapCoeffsRingHom]; exact hgid f
  have hE : ∀ i, ∀ a, a ≠ 0 → ∃ r ∈ Rs, (if ε i then (x i)⁻¹ else 1) * coeff a (α (x i)) =
      u' ^ Finsupp.degree a * r / h ^ (Finsupp.degree a + 1) := by
    intro i a ha
    have hr0 : h ^ Finsupp.degree a * coeff a (α₀ (x i)) ∈ Rs := by
      have := hα₀k (x i) (hRs i).1 a; rwa [coeff_rescaleSeries_const] at this
    have hαx : coeff a (α (x i)) = u' ^ Finsupp.degree a * coeff a (α₀ (x i)) := by rw [hα, coeff_rescaleSeries_const]
    split_ifs with hε
    · obtain ⟨hx0, hhx⟩ := (hRs i).2 hε
      refine ⟨h / x i * (h ^ Finsupp.degree a * coeff a (α₀ (x i))), Rs.mul_mem hhx hr0, ?_⟩
      rw [hαx]; field_simp; ring
    · refine ⟨h * (h ^ Finsupp.degree a * coeff a (α₀ (x i))), Rs.mul_mem hhR hr0, ?_⟩
      rw [hαx]; field_simp; ring
  have hgN : ∀ i, HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (g i - X (Sum.inr i)) := fun i =>
    hasCoeffsIn_nonUnits_sub_X_inr hA hB hz hq hTr hφ hαm hαu hu0 (fun i hε => ((hRs i).2 hε).1) hh hqk hqh hqu' hhR hRsz huh hu'h
      hE g hg0 hid i
  have h1ξ : ∀ f ∈ z, ∀ a, a ≠ 0 → coeff a (α f) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
    intro f hf a ha
    have hy : coeff a (α f) ∈ z := hαz f hf a
    refine ⟨hzξ.1 hy, fun hU => ?_⟩
    obtain ⟨e, he⟩ := (hgen.2 _ hy).mp hU
    exact (coeff_apply_coeff_apply_mem_nonUnits hB hz hφz hαz hg0 hgN hid hnv1 hf a ha e).2 he
  have hMξ : ∀ m ∈ M, m ≠ 0 ∧ ∃ V : MvPowerSeries σ' K, HasCoeffsIn (z : Set K) V ∧ α m = C m * V ∧
      ∀ a, a ≠ 0 → coeff a V ∈ Desingularization.LogRegularModels.nonUnits ξ := by
    intro m hm
    obtain ⟨hm0, ⟨W, hW, hW0, hφm'⟩, ⟨V, hV, _, hαm'⟩⟩ := hM m hm
    have hVn : ∀ a, a ≠ 0 → coeff a V ∈ Desingularization.LogRegularModels.nonUnits z := fun a ha => ⟨hV a, fun hU => hnot ⟨a, ha, Or.inr ⟨m, hm, by
      rw [hαm', coeff_C_mul, mul_div_cancel_left₀ _ hm0]; exact hU⟩⟩⟩
    refine ⟨hm0, V, hV, hαm', fun a ha => ?_⟩
    have hy : coeff a V ∈ z := hV a
    refine ⟨hzξ.1 hy, fun hU => ?_⟩
    obtain ⟨e, he⟩ := (hgen.2 _ hy).mp hU
    exact (coeff_apply_coeff_mem_nonUnits_of_eq_C_mul hA hB hz hαz hg0 hgN hid hnv1 hm0 hV hαm' hW hW0 hφm' hVn a ha e).2 he
  exact not_movesVisibly_of_isUnitIn_div hA hB hξ hzξ hαm hαz h1ξ hMξ hM' hvis

end Desingularization.SemistableReduction.CubeTranslations
