import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.ScaledBallPresentation
import Desingularization.SemistableReduction.SncBlowups.GaussExtensionRegularity
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.SingularLocusIdeals

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations

universe u

theorem existsGaussExtensionLiftOfRadiusPow {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hBC : ScaledBallCarried k) (hPE : PushedGaussPointExists k)
    (hG : GaussExtensionProperties k) (hRS : RegularChartLogCoordCorrespondence k) (hBallGaussPointProperties : BallGaussPointProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hDeformationExtension : DeformationExtensionProperties k) : ExistsGaussExtensionLiftOfRadiusPow k := by
  intro K _ _ j K₀ χ η A P Ψ A' R₀' Am C N x B h hP t ht0 ht1
  set i := IsScalarTower.toAlgHom k K (RatFunc K) with hi
  set u : RatFunc K := RatFunc.X with hu
  have hV : IsPureTranscendentalExtension i ![u] := ExistsGaussExtensionLift.isPureTranscendentalExtension_ratFuncX
  have hu0 : u ≠ 0 := RatFunc.X_ne_zero
  have hinj : ∀ f : K, f ≠ 0 → i f ≠ 0 := fun f hf => (map_ne_zero_iff i i.toRingHom.injective).2 hf
  have hηtop : η.R = ⊤ := hP.setup.val
  have hAm_le : Am ≤ C.R := (hB.spec_iff.1 hP.mem).2.1
  have hAmC : IsLocalizationOf Am C.R := (hB.spec_iff.1 hP.mem).2
  have hh0 : h ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, hne, _⟩ := hP.std
    exact hne
  have hAmFrac : SpansFractionField Am := fun y => hP.ch.2.1 y
  obtain ⟨N₀, hN₀⟩ := hBC B x (fun _ => false) Am h hP.ball hP.ch.1 hP.std
  obtain ⟨hkeep, hcar⟩ := hN₀ (N₀ + 1) (Nat.le_succ N₀)
  set H := h ^ (N₀ + 1) with hH
  have hH0 : H ≠ 0 := pow_ne_zero _ hh0
  have hHmem : H ∈ Am := Am.pow_mem hP.h_mem _
  have hvH : 0 < η.v H := ExistsGaussExtensionLift.map_pos_of_ne_zero η hηtop H hH0
  have hvH1 : η.v H ≤ 1 := (C.cen.2 H (hAm_le hHmem)).1
  obtain ⟨m₀, hm₀, hpush⟩ := hP.push H hH0 hkeep
  have hMpos : 0 < min m₀ (min (η.v H ^ 2) 1) := lt_min hm₀ (lt_min (pow_pos hvH 2) one_pos)
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hMpos ht1
  set N' := n₁ + 1 with hN'
  set m := t ^ N' with hmdef
  have hm0 : 0 < m := pow_pos ht0 _
  have hmM : m < min m₀ (min (η.v H ^ 2) 1) := by
    have : t ^ (n₁ + 1) ≤ t ^ n₁ := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg ht0.le _) ht1.le
    exact this.trans_lt hn₁
  have hm_le : m ≤ m₀ := hmM.le.trans (min_le_left _ _)
  have hm_H : m < η.v H ^ 2 := hmM.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hm1 : m < 1 := hmM.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η₁, hpush₁, hcen₁, hfix₁, -, hsame⟩ :=
    hPE B x (fun _ => false) η Am C.R H hP.ball hηtop hAmFrac hP.mem C.cen hHmem hkeep m hm0 hm_H
  have hη₁top : η₁.R = ⊤ := hpush₁.1
  have hvH₁ : η₁.v H = η.v H := hsame H hHmem hH0 (by rw [div_self hH0]; exact Am.one_mem)
  have hfixP := hpush m hm0 hm_le η₁ hpush₁
  have hc : ∀ a, 0 < (![m] : Fin 1 → ℝ) a := fun a => by
    rw [Fin.fin_one_eq_zero a]
    exact hm0
  have hfr : ∀ w : Desingularization.LogRegularModels.SeminormPoint k K, w.R = ⊤ → SpansFractionField w.R := fun w hw => by
    rw [hw]
    exact fun y => ⟨y, trivial, 1, trivial, one_ne_zero, (div_one y).symm⟩
  obtain ⟨η', hη', -⟩ := hG.ex i ![u] ![m] η hV (hfr η hηtop) hc
  obtain ⟨η₁', hη₁', -⟩ := hG.ex i ![u] ![m] η₁ hV (hfr η₁ hη₁top) hc
  have hη'top : η'.R = ⊤ := (hG.top hV hη' hc).1.2 hηtop
  have hη₁'top : η₁'.R = ⊤ := (hG.top hV hη₁' hc).1.2 hη₁top
  have hvu : η'.v u = m := hη'.2.2.1 0
  have hvu₁ : η₁'.v u = m := hη₁'.2.2.1 0
  set u' := u / i H with hu'
  have hiH : i H ≠ 0 := hinj H hH0
  have hu'0 : u' ≠ 0 := div_ne_zero hu0 hiH
  have hV' : IsPureTranscendentalExtension i ![u'] := ExistsGaussExtensionLift.isPureTranscendentalExtension_div i u H hV hH0
  have hmH : m / η.v H < 1 := by
    rw [div_lt_one hvH]
    calc m < η.v H ^ 2 := hm_H
      _ ≤ η.v H := by nlinarith
  have hvu' : η'.v u' < 1 := by
    rw [hu', ExistsGaussExtensionLift.map_div η' hη'top _ _ hiH, hvu, ← hη'.1.2 H]
    exact hmH
  have hvu₁' : η₁'.v u' < 1 := by
    rw [hu', ExistsGaussExtensionLift.map_div η₁' hη₁'top _ _ hiH, hvu₁, ← hη₁'.1.2 H, hvH₁]
    exact hmH
  obtain ⟨C', -, -, -, hloc, -, -, -⟩ := hRS.adj C i ![u'] hV' hη'.1
    (fun a => by
      rw [Fin.fin_one_eq_zero a]
      exact ⟨ExistsGaussExtensionLift.isUnitIn_ring_of_ne_zero η' hη'top _ hu'0, hvu'⟩)
  set R' := C'.R with hR'
  set S1 := Algebra.adjoin k (i '' (C.R : Set K) ∪ Set.range ![u'])
  set S := Algebra.adjoin k (i '' (Am : Set K) ∪ {u / i H})
  have hSS1 : S ≤ S1 := by
    refine Algebra.adjoin_mono (Set.union_subset_union (Set.image_mono hAm_le) ?_)
    rintro _ rfl
    exact ⟨0, rfl⟩
  have hS1R : S1 ≤ R' := hloc.1
  have hSR : S ≤ R' := hSS1.trans hS1R
  have hu'S : u' ∈ S := Algebra.subset_adjoin (Or.inr rfl)
  have hiS : ∀ f ∈ Am, i f ∈ S := fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)
  have hiS1 : ∀ f ∈ C.R, i f ∈ S1 := fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)
  have hLoc' : IsLocalSubalgebra R' := (hB.pt C'.pt).1
  have hu'Non : u' ∈ Desingularization.LogRegularModels.nonUnits R' := ⟨hSR hu'S, (C'.cen.2 u' (hSR hu'S)).2.1 hvu'⟩
  have hpow : i H = i h ^ (N₀ + 1) := by rw [hH, map_pow]
  have e : u / i h ^ (N₀ + 1) = u' := by rw [hu', hpow]
  obtain ⟨-, hψall⟩ := hcar (RatFunc K) i u R' hV hLoc' (by rw [e]; exact hSR) (by rw [e]; exact hu'Non)
  rw [e] at hψall
  obtain ⟨q', hq'm, hq'E⟩ := (hG.extM hV).1 B hP.ball.1
  obtain ⟨ψτ, hψm, hψeq⟩ := hWeightedBoundProperties.exists_deformation_eq_rescale q' (fun _ => u) hq'm
  have hScl : IsScaledExtension i u B ψτ := ExistsGaussExtensionLift.isScaledExtension_of_extendsFixing i u B q' ψτ hq'm hq'E hψeq
  obtain ⟨hCar, -, hScu, hScf⟩ := hψall ψτ hScl
  have hψu : ψτ u = MvPowerSeries.C u := hScl.2.2
  have hSfrac : SpansFractionField S := ExistsGaussExtensionLift.spansFractionField_of_isPureTranscendentalExtension i ![u] hV Am hAmFrac S hiS (fun a => by
    rw [Fin.fin_one_eq_zero a]
    show u ∈ S
    have e2 : u = u' * i H := by
      rw [hu']
      field_simp
    rw [e2]
    exact S.mul_mem hu'S (hiS H hHmem))
  have hgrp : (ExistsGaussExtensionLift.scaledBallPresentation ψτ hψm u hψu).IsGroupLaw :=
    hDeformationExtension.grp (ExistsGaussExtensionLift.scaledBallPresentation ψτ hψm u hψu) (fun l => i (x l)) ![u] (ExistsGaussExtensionLift.isSeparablyGenerated_sumElim_vars i ![u] x hV hP.ball.2.1)
      (fun l => by
        simp only [ExistsGaussExtensionLift.scaledBallPresentation, Bool.false_eq_true, if_false]
        exact ExistsGaussExtensionLift.apply_coord_eq_add_C_mul_X_of_translatesCoords i u B x ψτ hP.ball.2.2.2.1 hScl l)
      (fun b => by
        rw [Fin.fin_one_eq_zero b]
        exact hψu)
  have hUu : ∀ _ : Fin N, Desingularization.LogRegularModels.IsUnitIn η₁'.R u := fun _ => ExistsGaussExtensionLift.isUnitIn_ring_of_ne_zero η₁' hη₁'top u hu0
  have hfixq' : IsInvariantUnderPolydisc η₁' (fun _ => m) q' :=
    (hG.invariantRadius_iff B q' hV hη₁' (fun a => (hc a).le) (fun _ => hm0.le) hP.ball.1 hq'E).2 hfix₁
  have hfixψ : CubeTranslations.IsInvariantUnderUnitPolydisc η₁' ψτ := by
    intro f hf
    rw [hψeq f]
    exact (hWeightedBoundProperties.scl_iff hUu).2 (by simpa only [hvu₁, mul_one] using hfixq' f hf)
  have hscal : MapsToUnitMultiple (R' : Set (RatFunc K)) ψτ (i h * u') := by
    have h1 := hScf h hP.h_mem hh0 (by rw [div_self hh0]; exact Am.one_mem)
    exact ExistsGaussExtensionLift.mapsToUnitMultiple_mono (fun _ hy => hSR hy) (ExistsGaussExtensionLift.mapsToUnitMultiple_mul S ψτ h1 hScu)
  have hloc_spec : R' ∈ Desingularization.LogRegularModels.spec S := by
    obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := hB.centre (A := S) (S := R') hLoc' hSR
    have hSR0 : S ≤ R0 := (hB.spec_iff.1 hR0).2.1
    have hS1R0 : S1 ≤ R0 := by
      rw [Algebra.adjoin_le_iff]
      rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
      · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hAmC.2 f hf
        have hib : Desingularization.LogRegularModels.IsUnitIn R' (i b) :=
          ⟨hSR (hiS b hb), hinj b hbU.2.1, by rw [← map_inv₀]; exact hS1R (hiS1 _ hbU.2.2)⟩
        have hib0 : Desingularization.LogRegularModels.IsUnitIn R0 (i b) := by
          by_contra hn
          exact (hdom.2 ⟨hSR0 (hiS b hb), hn⟩).2 hib
        show i (a / b) ∈ R0
        rw [map_div₀, div_eq_mul_inv]
        exact R0.mul_mem (hSR0 (hiS a ha)) hib0.2.2
      · rw [Fin.fin_one_eq_zero a]
        exact hSR0 hu'S
    have hR'S1 : R' ∈ Desingularization.LogRegularModels.spec S1 := hB.spec_iff.2 ⟨hLoc', hloc⟩
    exact hB.trans hR0 (hB.mid hR'S1 hS1R0 hdom.1)
  have hdomC : Desingularization.LogRegularModels.Dominates R' (C.R.map i) := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy
      exact hS1R (hiS1 f hf)
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy.1
      refine ⟨hS1R (hiS1 f hf), fun hU => hy.2 ?_⟩
      have h1 : ¬ η'.v (i f) < 1 := fun hlt => (C'.cen.2 _ (hS1R (hiS1 f hf))).2.1 hlt hU
      rw [← hη'.1.2 f, (C.cen.2 f hf).2] at h1
      have hfU : Desingularization.LogRegularModels.IsUnitIn C.R f := not_not.1 h1
      exact ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, hinj f hfU.2.1,
        Subalgebra.mem_map.2 ⟨f⁻¹, hfU.2.2, map_inv₀ i f⟩⟩
  have hxval : ∀ l, η₁'.v (i (C.x l)) = η.v (C.x l) := by
    intro l
    have hdivH : H / C.x l ∈ Am := by
      rw [hH, pow_succ, mul_div_assoc]
      exact Am.mul_mem (Am.pow_mem hP.h_mem _) (hP.div l).2
    rw [← hη₁'.1.2 (C.x l)]
    exact hsame (C.x l) (hP.div l).1 (C.x_ne l) hdivH
  refine ⟨N', H, η₁, η', η₁', R', ExistsGaussExtensionLift.scaledBallPresentation ψτ hψm u hψu, Nat.succ_pos _, ?_⟩
  exact
    { vars := hV
      m_pos := hm0
      m_lt := hm1
      xval := hxval
      gext := hη'
      gext₁ := hη₁'
      top := ⟨hη₁top, hη'top, hη₁'top⟩
      invariant_of_mem := hfixP
      H_pow := ⟨N₀ + 1, rfl⟩
      pt := C'.pt
      cen := C'.cen
      cen₁ := ExistsGaussExtensionLift.hasCenter_of_isRestriction i C.R u' R' η η₁ η' η₁' hloc C.cen hcen₁ hη'top hη₁'top hη'.1 hη₁'.1
        hvu' hvu₁' C'.cen
      loc := hloc_spec
      dom := hdomC
      u_mem := hu'Non
      fam := ⟨hgrp, by show η₁'.v u ≤ 1; rw [hvu₁]; exact hm1.le, hfixψ, hSfrac, hCar⟩
      scales := hscal
      gauss := fun R'' hcen'' hnoeth hkeeps => hBallGaussPointProperties.gauss i ![u] ![m] 0 η η₁ η' η₁' B q' ψτ Am R''
        hV hc hη' hη₁' hP.ball.1 hAmFrac (by rw [hηtop]; exact le_top) hpush₁ hq'E hψeq hcen''
        hnoeth hkeeps
      ball := hBallGaussPointProperties.ballExt i ![u] ![m] η₁ η₁' hV hc hη₁' hη₁top
        ⟨N, B, x, fun _ => false, m, hm0, hP.ball, hfix₁⟩ }

end Desingularization.SemistableReduction.SingularLocusIdeals
