import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.UnitriangularFlag
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

set_option maxHeartbeats 1600000 in
theorem existsGenericCoordinatesOfDenseOrbit_of_hullSupNormAttained {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hAtt : HullSupNormAttained k) (hU : UnipotentDenseOrbitIsPolynomialRing.{u} p) : ExistsGenericCoordinatesOfDenseOrbit k := by
  intro L P _ _ _ _ _ m B y η Ψ hBig hsep hfib hess hJ hDense
  classical
  have hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h) := fun h => ⟨‖η h‖, hfib.ctr.contr h⟩
  have hAttΨ : SupNormAttained Ψ := hAtt L P m B y η Ψ hBig hsep hfib hJ
  have hc : ∀ h, constantCoeff (Ψ h) = η h := hfib.ctr.const
  have hcst : ∀ b ∈ B, Ψ b = C (η b) := hfib.ctr.cst
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField P) p := charP_residueField p
  have : IsAlgClosed P := hBig.ac
  have : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := isAlgClosed_residueField
  have : IsDomain (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (reductionSubalgebra Ψ) := inferInstance
  obtain ⟨ξ, hξS, hcw⟩ := hJ
  let ξA : Fin m → reductionSubalgebra Ψ := fun i => ⟨reduction (ξ i), reduction_mem_reductionSubalgebra Ψ (hξS i) (hcw.1 i)⟩
  have hξA : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ξA :=
    AlgebraicIndependent.of_comp (reductionSubalgebra Ψ).val (algebraicIndependent_reduction_of_norm_coeff_le hcw.1 hcw.2)
  obtain ⟨D, hD⟩ := exists_bound_linearIndependentOverPolynomials_reductionSubalgebra hcst hsep hess ξ hξS hcw
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range ξA)) (reductionSubalgebra Ψ) :=
    ⟨isAlgebraic_adjoin_of_bounded_independent ξA hξA D hD⟩
  obtain ⟨r0, b, -, hmax⟩ := exists_finite_family_spanning_over_polynomials (F := Desingularization.NonarchimedeanAnalysis.NormResidueField P) ξA Set.univ D
    (fun r z _ h => hD r z h)
  choose zb hzbS hzbI hzbr using fun i => (b i).2
  obtain ⟨h0, N, hN⟩ := exists_seq_mem_spanOfFirst Ψ (m + r0) (Fin.append ξ zb) (fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hξS j
    · rw [Fin.append_right]; exact hzbS j)
  obtain ⟨a, htri, hspan⟩ := exists_unitriangular_flag_reductionSubalgebra hb hAttΨ h0
  set Γ := (reducedActionHom hb hAttΨ).range with hΓ
  set Ah := Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio N) with hAhdef
  have hspAh : ∀ w ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio N), w ∈ Ah := fun w hw =>
    Algebra.span_le_adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) _ hw
  have hξAh : ∀ i, ξA i ∈ Ah := fun i => hspAh _ (hspan N (ξA i)
    ⟨ξ i, by simpa using hN (Fin.castAdd r0 i), hcw.1 i, rfl⟩)
  have hbAh : ∀ i, b i ∈ Ah := fun i => hspAh _ (hspan N (b i)
    ⟨zb i, by simpa using hN (Fin.natAdd m i), hzbI i, hzbr i⟩)
  have hle : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range ξA) ≤ Ah :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hξAh i)
  have haev : ∀ q, MvPolynomial.aeval ξA q ∈ Ah := fun q =>
    hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩)
  have hfrac : ∀ f : reductionSubalgebra Ψ, ∃ q ∈ Ah, q ≠ 0 ∧ q * f ∈ Ah := by
    intro f
    obtain ⟨q, hq0, c, hqc⟩ := hmax f trivial
    refine ⟨MvPolynomial.aeval ξA q, haev q,
      fun h => hq0 ((injective_iff_map_eq_zero _).1 hξA q h), ?_⟩
    rw [hqc]
    exact Subalgebra.sum_mem _ fun i _ => Ah.mul_mem (haev _) (hbAh i)
  have hstab : ∀ g ∈ Γ, ∀ d ∈ Ah, g d ∈ Ah := by
    intro g hg d hd
    induction hd using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact hspAh _ (apply_mem_span_of_unitriangular Γ a htri N g hg (Submodule.subset_span ⟨s, hs, rfl⟩))
    | algebraMap c => rw [AlgEquiv.commutes]; exact Ah.algebraMap_mem c
    | add x y _ _ h1 h2 => rw [map_add]; exact Ah.add_mem h1 h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact Ah.mul_mem h1 h2
  have hfam : ∀ f : reductionSubalgebra Ψ, ∃ (a' : ℕ → reductionSubalgebra Ψ) (N' : ℕ),
      (∀ g ∈ Γ, ∀ s, g (a' s) - a' s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a' '' Set.Iio s)) ∧
        f ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a' '' Set.Iio N') := by
    intro f
    obtain ⟨x, hx, hxi, hxf⟩ := f.2
    obtain ⟨h', N', hN'⟩ := exists_seq_mem_spanOfFirst Ψ 1 (fun _ => x) (fun _ => hx)
    obtain ⟨a', htri', hspan'⟩ := exists_unitriangular_flag_reductionSubalgebra hb hAttΨ h'
    exact ⟨a', N', htri', hspan' N' f ⟨x, hN' 0, hxi, hxf⟩⟩
  have hden := eq_zero_of_constantCoeff_orbit_eq_zero hb hAttΨ hc hDense
  have hAh : Ah = ⊤ := eq_top_of_stable_of_unitriangular Γ (constantCoeffAlgHom Ψ) hden Ah hstab hfam hfrac
  let aF : Fin N → reductionSubalgebra Ψ := fun s => a s
  have hrange : Set.range aF = a '' Set.Iio N := by
    ext w; constructor
    · rintro ⟨s, rfl⟩; exact ⟨s, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
  have hadj : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range aF) = ⊤ := by rw [hrange]; exact hAh
  have htriF : ∀ g ∈ Γ, ∀ s : Fin N,
      g (aF s) - aF s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (aF '' {s' | s' < s}) := by
    intro g hg s
    have e : aF '' {s' | s' < s} = a '' Set.Iio (s : ℕ) := by
      ext w; constructor
      · rintro ⟨s', hs', rfl⟩; exact ⟨s', hs', rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, lt_trans ht s.2⟩, show (⟨t, lt_trans ht s.2⟩ : Fin N) < s from ht, rfl⟩
    rw [e]; exact htri g hg s
  obtain ⟨m', x, hxind, hxadj⟩ := hU (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reductionSubalgebra Ψ) Γ N aF (constantCoeffAlgHom Ψ) hadj htriF hden
  obtain rfl : m = m' := card_eq_of_algebraicIndependent_of_adjoin_eq_top ξA hξA halg x hxind hxadj
  let x'' : Fin m → reductionSubalgebra Ψ := fun l => x l - algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reductionSubalgebra Ψ) (constantCoeffAlgHom Ψ (x l))
  have hadj'' : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range x'') = ⊤ := by
    rw [eq_top_iff, ← hxadj]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l, rfl⟩
    have : x l = x'' l + algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reductionSubalgebra Ψ) (constantCoeffAlgHom Ψ (x l)) := by simp [x'']
    rw [this]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨l, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  have hx''ind : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) x'' := algebraicIndependent_of_adjoin_range_eq_top ξA hξA halg x'' hadj''
  have hx''o : ∀ l, constantCoeffAlgHom Ψ (x'' l) = 0 := fun l => by
    simp only [x'', map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  choose zl hzlS hzlI hzlr using fun l => (x'' l).2
  let hv : Fin m → MvPowerSeries (Fin m) P := fun l => zl l - C (constantCoeff (zl l))
  have hcc : ∀ l, ‖constantCoeff (zl l)‖ ≤ 1 := fun l => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hzlI l 0
  have hvS : ∀ l, hv l ∈ tensorSpan Ψ := fun l => Submodule.sub_mem _ (hzlS l) (C_mem_tensorSpan Ψ _)
  have hv0 : ∀ l, constantCoeff (hv l) = 0 := fun l => by
    simp only [hv, map_sub, constantCoeff_C, sub_self]
  have hvI : ∀ l, CoeffsNormLeOne (hv l) := fun l => coeffsNormLeOne_sub (hzlI l) (coeffsNormLeOne_C (hcc l))
  have hvred : ∀ l, reduction (hv l) = (x'' l : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := by
    intro l
    have h1 := coeff_reduction (hzlI l) 0
    rw [hzlr l, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← constantCoeffAlgHom_apply, hx''o l] at h1
    have h2 : IsLocalRing.residue (normValuationSubring P) ⟨constantCoeff (zl l), mem_normValuationSubring_iff.2 (hcc l)⟩ = 0 := by
      rw [h1]; congr 1
    simp only [hv]
    rw [reduction_sub (hzlI l) (coeffsNormLeOne_C (hcc l)), reduction_C (hcc l), h2, map_zero, sub_zero, hzlr l]
  have hind' : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun l => reduction (hv l)) := by
    have e : (fun l => reduction (hv l)) = (reductionSubalgebra Ψ).val ∘ x'' := funext hvred
    rw [e]; exact hx''ind.map' Subtype.val_injective
  refine ⟨hv, fun l => ⟨hvS l, hv0 l⟩, ⟨hvI, exists_norm_coeff_le_of_algebraicIndependent_reduction hvI hind'⟩, fun z hz hz0 => ?_⟩
  obtain ⟨I, hI⟩ := hAttΨ z hz
  have hzb := isBdd_of_mem_tensorSpan Ψ hb hz
  have hpos := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hzb hz0
  set c := coeff I z with hcdef
  have hcn : ‖c‖ = Desingularization.NonarchimedeanAnalysis.supNorm z := hI
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hcn; linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hz'S : c⁻¹ • z ∈ tensorSpan Ψ := Submodule.smul_mem _ _ hz
  have hz'I : CoeffsNormLeOne (c⁻¹ • z) := fun J => by
    rw [coeff_smul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hcn ▸ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hzb J) (norm_nonneg _)
  have hw : (⟨reduction (c⁻¹ • z), reduction_mem_reductionSubalgebra Ψ hz'S hz'I⟩ : reductionSubalgebra Ψ) ∈
      Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range x'') := by rw [hadj'']; trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at hw
  obtain ⟨Gb, hGb⟩ := hw
  obtain ⟨G0, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Gb
  obtain ⟨hGI, hGred⟩ := reduction_aeval hvI G0
  set G1 := G0.map (normValuationSubring P).subtype
  have hred1 : reduction (MvPolynomial.aeval hv G1) = reduction (c⁻¹ • z) := by
    rw [hGred]
    have e : (fun l => reduction (hv l)) = fun l => ((x'' l : reductionSubalgebra Ψ) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
      funext hvred
    have h3 : ((MvPolynomial.aeval x'' (G0.map (IsLocalRing.residue (normValuationSubring P))) : reductionSubalgebra Ψ) :
        MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = reduction (c⁻¹ • z) := congrArg Subtype.val hGb
    rw [e, ← h3]
    exact (map_aeval_eq_aeval_comp (reductionSubalgebra Ψ).val x'' _).symm
  have hdS : c⁻¹ • z - MvPolynomial.aeval hv G1 ∈ tensorSpan Ψ :=
    Submodule.sub_mem _ hz'S (aeval_mem_tensorSpan Ψ hvS G1)
  have hlt : Desingularization.NonarchimedeanAnalysis.supNorm (c⁻¹ • z - MvPolynomial.aeval hv G1) < 1 :=
    supNorm_lt_one_of_forall_norm_coeff_lt_one hAttΨ hdS ((reduction_eq_reduction_iff hz'I hGI).1 hred1.symm)
  refine ⟨c • G1, ?_⟩
  have e2 : z - MvPolynomial.aeval hv (c • G1) = c • (c⁻¹ • z - MvPolynomial.aeval hv G1) := by
    rw [map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [e2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul c (isBdd_of_mem_tensorSpan Ψ hb hdS), ← hcn]
  calc ‖c‖ * Desingularization.NonarchimedeanAnalysis.supNorm (c⁻¹ • z - MvPolynomial.aeval hv G1) < ‖c‖ * 1 :=
        mul_lt_mul_of_pos_left hlt hcpos
    _ = ‖c‖ := mul_one _

end Desingularization.SemistableReduction.UniversalPolydiscs
