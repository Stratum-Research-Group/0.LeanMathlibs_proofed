import Mathlib
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra

universe u

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

set_option linter.style.haveILetI false

theorem normE_adjoin_etale_over_rootChart (hE1 : RootChartEtaleBaseChange.{u}) (hE2 : AdjoinUnitRootEtaleNormal.{u}) {k E : Type u} [Field k] [CharZero k] [Field E]
    [Algebra k E] (B B2 B1 X2 C D : Subalgebra k E) (J J2 : Set E) (ph ph2 s s2 : E) (e : ℕ)
    (hB : IsNormalDomE B) (hI : ∃ I : Ideal B, J = idealSet I) (hJ2 : J2 ⊆ B2)
    (hph : ph ∈ J) (hph0 : ph ≠ 0) (hph2 : ph2 ∈ J2) (hph20 : ph2 ≠ 0) (he : 0 < e) (hs : s ^ e = ph)
    (hs2 : s2 ^ e = ph2)
    (hB1def : B1 = rootChart B J ph s) (hX2def : X2 = rootChart B2 J2 ph2 s2)
    (hCdef : C = normE (Algebra.adjoin k ((B : Set E) ∪ B2)))
    (hDdef : D = normE (Algebra.adjoin k ((B1 : Set E) ∪ X2)))
    (hC : IsNormalDomE C) (hB1FG : B1.FG)
    (hIH : ∀ P : Ideal C, P.IsPrime → IsEtaleOverAt B C (idealSet P))
    (hspan : spanIn C J = spanIn C J2)
    (P'' : Ideal D) (hP : P''.IsPrime) : IsEtaleOverAt B1 D (idealSet P'') := by
  have hJB : J ⊆ B := by obtain ⟨I, rfl⟩ := hI; rintro _ ⟨y, _, rfl⟩; exact y.2
  set A0 := Algebra.adjoin k ((B : Set E) ∪ B2) with hA0
  set A1 := Algebra.adjoin k ((B1 : Set E) ∪ X2) with hA1
  set R := rootChart C (spanIn C J) ph s with hRd
  have hphB : ph ∈ B := hJB hph
  have hph2B : ph2 ∈ B2 := hJ2 hph2
  have hBC : B ≤ C := by
    rw [hCdef]; exact le_trans (fun x hx => Algebra.subset_adjoin (Or.inl hx)) (subalgebra_le_normE A0)
  have hB2C : B2 ≤ C := by
    rw [hCdef]; exact le_trans (fun x hx => Algebra.subset_adjoin (Or.inr hx)) (subalgebra_le_normE A0)
  have hB1A1 : B1 ≤ A1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hX2A1 : X2 ≤ A1 := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hB1D : B1 ≤ D := by rw [hDdef]; exact le_trans hB1A1 (subalgebra_le_normE A1)
  have hX2D : X2 ≤ D := by rw [hDdef]; exact le_trans hX2A1 (subalgebra_le_normE A1)
  have hBB1 : B ≤ B1 := by rw [hB1def]; exact base_le_rootChart B J ph s
  have hB2X2 : B2 ≤ X2 := by rw [hX2def]; exact base_le_rootChart B2 J2 ph2 s2
  have hA0A1 : A0 ≤ A1 := Algebra.adjoin_mono
    (Set.union_subset_union (fun x hx => hBB1 hx) (fun x hx => hB2X2 hx))

  have hCD : C ≤ D := by rw [hCdef, hDdef]; exact normE_mono hA0A1
  have hDice : IsIntClosedInFracE D := by rw [hDdef]; exact isIntClosedInFracE_normE A1
  have hspanC : spanIn C J ⊆ C := spanIn_subset_of_subset (fun x hx => hBC (hJB hx))
  have hphC : ph ∈ C := hBC hphB
  have hRice : IsIntClosedInFracE R := isIntClosedInFracE_rootChart _ _ _ _
  have hsB1 : s ∈ B1 := by rw [hB1def]; exact root_mem_rootChart B J ph s e he hs hphB
  have hs2X2 : s2 ∈ X2 := by rw [hX2def]; exact root_mem_rootChart B2 J2 ph2 s2 e he hs2 hph2B
  have hdivB1 : ∀ y ∈ J, y / ph ∈ B1 := by
    rw [hB1def]; exact fun y hy => div_mem_rootChart B J ph s hJB hphB hy
  have hdivX2 : ∀ y ∈ J2, y / ph2 ∈ X2 := by
    rw [hX2def]; exact fun y hy => div_mem_rootChart B2 J2 ph2 s2 hJ2 hph2B hy

  have hRD : R ≤ D := rootChart_le_of_closed (spanIn C J) ph s hDice hCD
    (fun x hx => div_mem_of_mem_spanIn hCD hx (fun y hy => hB1D (hdivB1 y hy))) (hB1D hsB1)
  have hCR : C ≤ R := base_le_rootChart _ _ _ _
  have hB1R : B1 ≤ R := by
    rw [hB1def]
    exact rootChart_le_of_closed J ph s hRice (le_trans hBC hCR)
      (fun x hx => div_mem_rootChart C (spanIn C J) ph s hspanC hphC (subset_spanIn_self C J hx))
      (root_mem_rootChart C _ ph s e he hs hphC)

  have hph2span : ph2 ∈ spanIn C J := by rw [hspan]; exact subset_spanIn_self C J2 hph2
  have huR : ph2 / ph ∈ R := div_mem_rootChart C (spanIn C J) ph s hspanC hphC hph2span
  have hphspan2 : ph ∈ spanIn C J2 := by rw [← hspan]; exact subset_spanIn_self C J hph
  have huinvD : (ph2 / ph)⁻¹ ∈ D := by
    rw [inv_div]
    exact div_mem_of_mem_spanIn hCD hphspan2 (fun y hy => hX2D (hdivX2 y hy))
  have hu0 : ph2 / ph ≠ 0 := div_ne_zero hph20 hph0
  set u := ph2 / ph with hud

  haveI := hP
  let PR : Ideal R := P''.comap (Subalgebra.inclusion hRD)
  have hPR : PR.IsPrime := Ideal.comap_isPrime _ _
  let PC : Ideal C := PR.comap (Subalgebra.inclusion hCR)
  have hPC : PC.IsPrime := by haveI := hPR; exact Ideal.comap_isPrime _ _
  have hpsetPC : idealSet PC = idealSet PR ∩ (C : Set E) := idealSet_comap_inclusion_eq_inter hCR PR

  have hEt := hE1 k E B C J ph s e hB hC hI hph hph0 he hs PR hPR (by rw [← hpsetPC]; exact hIH PC hPC)
  obtain ⟨-, g1, hg1R, hg1P, hEt1⟩ := hEt
  rw [← hB1def] at hEt1
  have hg10 : g1 ≠ 0 := by rintro rfl; exact hg1P (zero_mem_idealSet PR)
  have hg1P'' : g1 ∉ idealSet P'' := fun h => hg1P (by rw [idealSet_comap_inclusion_eq_inter hRD]; exact ⟨h, hg1R⟩)
  set R1 := awayE R g1 with hR1d
  have huR1 : u ∈ R1 := subalgebra_le_awayE R g1 huR
  set Rg := awayE R1 u with hRgd
  have hR1g : IsEtaleOver R1 Rg := isEtaleOver_awayE R1 u huR1 hu0
  have hR1FG : R1.FG := fg_of_isEtaleOver hB1FG hEt1
  have hRgFG : Rg.FG := fg_of_isEtaleOver hR1FG hR1g
  have hRgN : IsNormalDomE Rg := ⟨hRgFG, isIntClosedInFracE_awayE (isIntClosedInFracE_awayE hRice hg1R hg10) huR1 hu0⟩

  have hs0 : s ≠ 0 := by rintro rfl; exact hph0 (by rw [← hs, zero_pow he.ne'])
  have hl : (s2 / s) ^ e = u := by rw [div_pow, hs, hs2]
  have huRg : u ∈ Rg := subalgebra_le_awayE R1 u huR1
  have huinvRg : u⁻¹ ∈ Rg := inv_mem_awayE_self R1 u

  obtain ⟨hEt2, hTN⟩ := hE2 k E Rg u (s2 / s) e hRgN huRg huinvRg he hl
  set T := Algebra.adjoin k ((Rg : Set E) ∪ {s2 / s}) with hTd
  have hRgT : Rg ≤ T := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hlT : s2 / s ∈ T := Algebra.subset_adjoin (Or.inr rfl)
  have hR1Rg : R1 ≤ Rg := subalgebra_le_awayE R1 u
  have hRR1 : R ≤ R1 := subalgebra_le_awayE R g1
  have hRT : R ≤ T := le_trans hRR1 (le_trans hR1Rg hRgT)
  have hlD : s2 / s ∈ D := by
    rw [hDdef]
    have huD : u ∈ D := hRD huR
    rw [hDdef] at huD
    refine mem_normE_of_isIntegral_of_mem_adjoin ?_ ?_
    · have hu : IsIntegral A1 u := huD.1
      rw [← hl] at hu
      exact IsIntegral.of_pow he hu
    · exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin k _ (hX2A1 hs2X2))
        (IntermediateField.subset_adjoin k _ (hB1A1 hsB1))

  have hgD : g1 * u ∈ D := D.mul_mem (hRD hg1R) (hRD huR)
  have hgP : g1 * u ∉ idealSet P'' := by
    rintro ⟨y, hy, hyg⟩
    have hy' : (⟨g1, hRD hg1R⟩ : D) * ⟨u, hRD huR⟩ ∈ P'' := by
      have : y = (⟨g1, hRD hg1R⟩ : D) * ⟨u, hRD huR⟩ := Subtype.ext hyg
      rw [← this]; exact hy
    rcases hP.mem_or_mem hy' with h | h
    · exact hg1P'' ⟨_, h, rfl⟩
    · have h2 : (⟨u, hRD huR⟩ : D) * ⟨u⁻¹, huinvD⟩ ∈ P'' := P''.mul_mem_right _ h
      have h1 : (⟨u, hRD huR⟩ : D) * ⟨u⁻¹, huinvD⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hu0)
      rw [h1] at h2
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  have hB1T : B1 ≤ T := le_trans hB1R hRT
  have hX2T : X2 ≤ T := by
    rw [hX2def]
    refine rootChart_le_of_closed J2 ph2 s2 hTN.2 (le_trans hB2C (le_trans hCR hRT)) (fun x hx => ?_) ?_
    · have hxR : x / ph ∈ R := div_mem_rootChart C (spanIn C J) ph s hspanC hphC
        (by rw [hspan]; exact subset_spanIn_self C J2 hx)
      have heq : x / ph2 = x / ph * u⁻¹ := by rw [hud]; field_simp
      rw [heq]
      exact T.mul_mem (hRT hxR) (hRgT huinvRg)
    · have heq : s2 = s2 / s * s := (div_mul_cancel₀ s2 hs0).symm
      rw [heq]
      exact T.mul_mem hlT (hB1T hsB1)
  have hA1T : A1 ≤ T := Algebra.adjoin_le (Set.union_subset (fun x hx => hB1T hx) (fun x hx => hX2T hx))
  have hDT : D ≤ T := by rw [hDdef]; exact normE_le_of_closed hA1T hTN.2
  have hginvT : (g1 * u)⁻¹ ∈ T := by
    rw [mul_inv]
    exact T.mul_mem (hRgT (hR1Rg (inv_mem_awayE_self R g1))) (hRgT huinvRg)
  have hDDg : D ≤ awayE D (g1 * u) := subalgebra_le_awayE D (g1 * u)
  have hgiDg : (g1 * u)⁻¹ ∈ awayE D (g1 * u) := inv_mem_awayE_self D (g1 * u)
  have hR1Dg : R1 ≤ awayE D (g1 * u) := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hDDg (hRD hx)) ?_)
    rw [Set.singleton_subset_iff]
    have heq : g1⁻¹ = u * (g1 * u)⁻¹ := by field_simp
    rw [heq]
    exact (awayE D (g1 * u)).mul_mem (hDDg (hRD huR)) hgiDg
  have hRgDg : Rg ≤ awayE D (g1 * u) := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hR1Dg hx) ?_)
    rw [Set.singleton_subset_iff]
    have heq : u⁻¹ = g1 * (g1 * u)⁻¹ := by field_simp
    rw [heq]
    exact (awayE D (g1 * u)).mul_mem (hDDg (hRD hg1R)) hgiDg
  have hDgT : awayE D (g1 * u) = T := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => hDT hx) (Set.singleton_subset_iff.2 hginvT))
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => hRgDg hx)
        (Set.singleton_subset_iff.2 (hDDg hlD)))

  refine ⟨hB1D, g1 * u, hgD, hgP, ?_⟩
  rw [hDgT]
  exact isEtaleOver_trans (isEtaleOver_trans hEt1 hR1g) hEt2

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

theorem rootChartFibreEtale_of_rootChartEtaleBaseChange (hE1 : RootChartEtaleBaseChange.{u}) (hE2 : AdjoinUnitRootEtaleNormal.{u}) : RootChartFibreEtale.{u} := by
  intro k E _ _ _ _ K B B' σ J J' ph ph' s s' e hB hB' hI hI' hph hph0 hph' hph'0 he hs hs' hC hB1 hB1' hIH hspan
    P'' hP
  have hJ'B' : J' ⊆ B' := by obtain ⟨I', rfl⟩ := hI'; rintro _ ⟨y, _, rfl⟩; exact y.2
  have hJB : J ⊆ B := by obtain ⟨I, rfl⟩ := hI; rintro _ ⟨y, _, rfl⟩; exact y.2
  have hX := autImage_rootChart K σ B' J' ph' s' e he hs' hJ'B' (hJ'B' hph')
  have hσph0 : σ ph' ≠ 0 := (map_ne_zero σ).2 hph'0
  have hσs : (σ s') ^ e = σ ph' := by rw [← map_pow, hs']
  have hJσ : σ '' J' ⊆ autImage K σ B' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hJ'B' hx, rfl⟩
  constructor
  · exact normE_adjoin_etale_over_rootChart hE1 hE2 B (autImage K σ B') (rootChart B J ph s) (autImage K σ (rootChart B' J' ph' s'))
      (fibreProductNormalization K B B' σ) (fibreProductNormalization K (rootChart B J ph s) (rootChart B' J' ph' s') σ) J (σ '' J') ph (σ ph') s (σ s') e
      hB hI hJσ hph hph0 ⟨ph', hph', rfl⟩ hσph0 he hs hσs rfl hX rfl rfl hC hB1.1
      (fun P hPp => (hIH P hPp).1) hspan P'' hP
  · exact normE_adjoin_etale_over_rootChart hE1 hE2 (autImage K σ B') B (autImage K σ (rootChart B' J' ph' s')) (rootChart B J ph s)
      (fibreProductNormalization K B B' σ) (fibreProductNormalization K (rootChart B J ph s) (rootChart B' J' ph' s') σ) (σ '' J') J (σ ph') ph (σ s') s e
      (isNormalDomE_autImage K σ hB') (exists_ideal_autImage_image K σ B' J' hI') hJB ⟨ph', hph', rfl⟩ hσph0 hph hph0 he hσs hs
      hX rfl (by unfold fibreProductNormalization; rw [Set.union_comm]) (by unfold fibreProductNormalization; rw [Set.union_comm]) hC (hB1'.1.map _)
      (fun P hPp => (hIH P hPp).2) hspan.symm P'' hP

end Foliation.AllRanks.Global.Stages
