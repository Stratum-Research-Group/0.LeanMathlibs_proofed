import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.CompleteFlags
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

set_option maxHeartbeats 1600000 in
theorem hullGeneratesAlgebra_of_hullAttracting {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hAtt : HullAttracting k) (hU : unipotentDatum.{u} p) : HullGeneratesAlgebra k := by
  intro L P _ _ _ _ _ m B y η Ψ hBig hsep hfib hess hJ hDense
  classical
  have hb : ∀ h, IsBounded (Ψ h) := fun h => ⟨‖η h‖, hfib.ctr.contr h⟩
  have hAttΨ : IsAttracting Ψ := hAtt L P m B y η Ψ hBig hsep hfib hJ
  have hc : ∀ h, constantCoeff (Ψ h) = η h := hfib.ctr.const
  have hcst : ∀ b ∈ B, Ψ b = C (η b) := hfib.ctr.cst
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP (residue P) p := charP_residueField p
  have : IsAlgClosed P := hBig.ac
  have : IsAlgClosed (residue P) := isAlgClosed_residueField
  have : IsDomain (MvPowerSeries (Fin m) (residue P)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (AdmissibleSet Ψ) := inferInstance
  obtain ⟨ξ, hξS, hcw⟩ := hJ
  let ξA : Fin m → AdmissibleSet Ψ := fun i => ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (ξ i), reduction_mem_stableSet Ψ (hξS i) (hcw.1 i)⟩
  have hξA : AlgebraicIndependent (residue P) ξA :=
    AlgebraicIndependent.of_comp (AdmissibleSet Ψ).val (algebraicIndependent_reduction hcw.1 hcw.2)
  obtain ⟨D, hD⟩ := exists_bound hcst hsep hess ξ hξS hcw
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (residue P) (Set.range ξA)) (AdmissibleSet Ψ) :=
    ⟨isAlgebraic_of_bounded ξA hξA D hD⟩
  obtain ⟨r0, b, -, hmax⟩ := Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.exists_maximal_algebraicIndependent (F := residue P) ξA Set.univ D
    (fun r z _ h => hD r z h)
  choose zb hzbS hzbI hzbr using fun i => (b i).2
  obtain ⟨h0, N, hN⟩ := exists_sequence Ψ (m + r0) (Fin.append ξ zb) (fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hξS j
    · rw [Fin.append_right]; exact hzbS j)
  obtain ⟨a, htri, hspan⟩ := exists_complete_flag hb hAttΨ h0
  set Γ := (actionHom hb hAttΨ).range with hΓ
  set Ah := Algebra.adjoin (residue P) (a '' Set.Iio N) with hAhdef
  have hspAh : ∀ w ∈ Submodule.span (residue P) (a '' Set.Iio N), w ∈ Ah := fun w hw =>
    Algebra.span_le_adjoin (residue P) _ hw
  have hξAh : ∀ i, ξA i ∈ Ah := fun i => hspAh _ (hspan N (ξA i)
    ⟨ξ i, by simpa using hN (Fin.castAdd r0 i), hcw.1 i, rfl⟩)
  have hbAh : ∀ i, b i ∈ Ah := fun i => hspAh _ (hspan N (b i)
    ⟨zb i, by simpa using hN (Fin.natAdd m i), hzbI i, hzbr i⟩)
  have hle : Algebra.adjoin (residue P) (Set.range ξA) ≤ Ah :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hξAh i)
  have haev : ∀ q, MvPolynomial.aeval ξA q ∈ Ah := fun q =>
    hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩)
  have hfrac : ∀ f : AdmissibleSet Ψ, ∃ q ∈ Ah, q ≠ 0 ∧ q * f ∈ Ah := by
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
      exact hspAh _ (span_stable_under_action Γ a htri N g hg (Submodule.subset_span ⟨s, hs, rfl⟩))
    | algebraMap c => rw [AlgEquiv.commutes]; exact Ah.algebraMap_mem c
    | add x y _ _ h1 h2 => rw [map_add]; exact Ah.add_mem h1 h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact Ah.mul_mem h1 h2
  have hfam : ∀ f : AdmissibleSet Ψ, ∃ (a' : ℕ → AdmissibleSet Ψ) (N' : ℕ),
      (∀ g ∈ Γ, ∀ s, g (a' s) - a' s ∈ Submodule.span (residue P) (a' '' Set.Iio s)) ∧
        f ∈ Submodule.span (residue P) (a' '' Set.Iio N') := by
    intro f
    obtain ⟨x, hx, hxi, hxf⟩ := f.2
    obtain ⟨h', N', hN'⟩ := exists_sequence Ψ 1 (fun _ => x) (fun _ => hx)
    obtain ⟨a', htri', hspan'⟩ := exists_complete_flag hb hAttΨ h'
    exact ⟨a', N', htri', hspan' N' f ⟨x, hN' 0, hxi, hxf⟩⟩
  have hden := dense_range hb hAttΨ hc hDense
  have hAh : Ah = ⊤ := eq_top_of_stable Γ (algebraOrder Ψ) hden Ah hstab hfam hfrac
  let aF : Fin N → AdmissibleSet Ψ := fun s => a s
  have hrange : Set.range aF = a '' Set.Iio N := by
    ext w; constructor
    · rintro ⟨s, rfl⟩; exact ⟨s, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
  have hadj : Algebra.adjoin (residue P) (Set.range aF) = ⊤ := by rw [hrange]; exact hAh
  have htriF : ∀ g ∈ Γ, ∀ s : Fin N,
      g (aF s) - aF s ∈ Submodule.span (residue P) (aF '' {s' | s' < s}) := by
    intro g hg s
    have e : aF '' {s' | s' < s} = a '' Set.Iio (s : ℕ) := by
      ext w; constructor
      · rintro ⟨s', hs', rfl⟩; exact ⟨s', hs', rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, lt_trans ht s.2⟩, show (⟨t, lt_trans ht s.2⟩ : Fin N) < s from ht, rfl⟩
    rw [e]; exact htri g hg s
  obtain ⟨m', x, hxind, hxadj⟩ := hU (residue P) (AdmissibleSet Ψ) Γ N aF (algebraOrder Ψ) hadj htriF hden
  obtain rfl : m = m' := card_eq_of_isTranscendenceBasis ξA hξA halg x hxind hxadj
  let x'' : Fin m → AdmissibleSet Ψ := fun l => x l - algebraMap (residue P) (AdmissibleSet Ψ) (algebraOrder Ψ (x l))
  have hadj'' : Algebra.adjoin (residue P) (Set.range x'') = ⊤ := by
    rw [eq_top_iff, ← hxadj]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l, rfl⟩
    have : x l = x'' l + algebraMap (residue P) (AdmissibleSet Ψ) (algebraOrder Ψ (x l)) := by simp [x'']
    rw [this]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨l, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  have hx''ind : AlgebraicIndependent (residue P) x'' := algebraicIndependent_of_generates ξA hξA halg x'' hadj''
  have hx''o : ∀ l, algebraOrder Ψ (x'' l) = 0 := fun l => by
    simp only [x'', map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  choose zl hzlS hzlI hzlr using fun l => (x'' l).2
  let hv : Fin m → MvPowerSeries (Fin m) P := fun l => zl l - C (constantCoeff (zl l))
  have hcc : ∀ l, ‖constantCoeff (zl l)‖ ≤ 1 := fun l => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hzlI l 0
  have hvS : ∀ l, hv l ∈ specialization Ψ := fun l => Submodule.sub_mem _ (hzlS l) (C_mem_span Ψ _)
  have hv0 : ∀ l, constantCoeff (hv l) = 0 := fun l => by
    simp only [hv, map_sub, constantCoeff_C, sub_self]
  have hvI : ∀ l, IntegralityCondition (hv l) := fun l => isIntegral_sub (hzlI l) (isIntegral_C (hcc l))
  have hvred : ∀ l, Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (hv l) = (x'' l : MvPowerSeries (Fin m) (residue P)) := by
    intro l
    have h1 := coeff_reduction (hzlI l) 0
    rw [hzlr l, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← action_apply, hx''o l] at h1
    have h2 : IsLocalRing.residue (divisorRing P) ⟨constantCoeff (zl l), mem_valuationRing.2 (hcc l)⟩ = 0 := by
      rw [h1]; congr 1
    simp only [hv]
    rw [reduction_sub (hzlI l) (isIntegral_C (hcc l)), reduction_C (hcc l), h2, map_zero, sub_zero, hzlr l]
  have hind' : AlgebraicIndependent (residue P) (fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (hv l)) := by
    have e : (fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (hv l)) = (AdmissibleSet Ψ).val ∘ x'' := funext hvred
    rw [e]; exact hx''ind.map' Subtype.val_injective
  refine ⟨hv, fun l => ⟨hvS l, hv0 l⟩, ⟨hvI, valuation_inequality_of_reduction hvI hind'⟩, fun z hz hz0 => ?_⟩
  obtain ⟨I, hI⟩ := hAttΨ z hz
  have hzb := isBounded_of_mem Ψ hb hz
  have hpos := supNorm_pos hzb hz0
  set c := coeff I z with hcdef
  have hcn : ‖c‖ = supNorm z := hI
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hcn; linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hz'S : c⁻¹ • z ∈ specialization Ψ := Submodule.smul_mem _ _ hz
  have hz'I : IntegralityCondition (c⁻¹ • z) := fun J => by
    rw [coeff_smul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hcn ▸ norm_coeff_le_supNorm hzb J) (norm_nonneg _)
  have hw : (⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (c⁻¹ • z), reduction_mem_stableSet Ψ hz'S hz'I⟩ : AdmissibleSet Ψ) ∈
      Algebra.adjoin (residue P) (Set.range x'') := by rw [hadj'']; trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at hw
  obtain ⟨Gb, hGb⟩ := hw
  obtain ⟨G0, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Gb
  obtain ⟨hGI, hGred⟩ := reduction_aeval hvI G0
  set G1 := G0.map (divisorRing P).subtype
  have hred1 : Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (MvPolynomial.aeval hv G1) = Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (c⁻¹ • z) := by
    rw [hGred]
    have e : (fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (hv l)) = fun l => ((x'' l : AdmissibleSet Ψ) : MvPowerSeries (Fin m) (residue P)) :=
      funext hvred
    have h3 : ((MvPolynomial.aeval x'' (G0.map (IsLocalRing.residue (divisorRing P))) : AdmissibleSet Ψ) :
        MvPowerSeries (Fin m) (residue P)) = Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (c⁻¹ • z) := congrArg Subtype.val hGb
    rw [e, ← h3]
    exact (aeval_map_eq (AdmissibleSet Ψ).val x'' _).symm
  have hdS : c⁻¹ • z - MvPolynomial.aeval hv G1 ∈ specialization Ψ :=
    Submodule.sub_mem _ hz'S (aeval_mem_span Ψ hvS G1)
  have hlt : supNorm (c⁻¹ • z - MvPolynomial.aeval hv G1) < 1 :=
    norm_attained_lt hAttΨ hdS ((reduction_eq_iff hz'I hGI).1 hred1.symm)
  refine ⟨c • G1, ?_⟩
  have e2 : z - MvPolynomial.aeval hv (c • G1) = c • (c⁻¹ • z - MvPolynomial.aeval hv G1) := by
    rw [map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [e2, supNorm_smul c (isBounded_of_mem Ψ hb hdS), ← hcn]
  calc ‖c‖ * supNorm (c⁻¹ • z - MvPolynomial.aeval hv G1) < ‖c‖ * 1 :=
        mul_lt_mul_of_pos_left hlt hcpos
    _ = ‖c‖ := mul_one _

end Desingularization.SemistableReduction.RegularModels.HullDynamics
