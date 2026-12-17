import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedCaseAbsoluteCoordinates
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RefinedChartWithMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitTimesMonomialCharts

variable (p : ℕ) [Fact p.Prime]

theorem existsRefiningChartMonomial : ExistsRefiningChartMonomial.{u} p := by
  intro Ω _ _ _ w hc κ l hκ hvff hth hE C S1 G Ml Mh hRef hG hMl hMh
  classical
  have coe_ne : ∀ {a : l}, a ≠ 0 → (a : Ω) ≠ 0 := fun {a} h h' => h (Subtype.ext (by simpa using h'))
  obtain ⟨⟨hCS1, hDen1, hx1⟩, hy1⟩ := hRef
  have hCHC : RegularChartData.IsRegularChartData (Desingularization.restrict w l) C.S C.x := ⟨C.chart.1, C.chart.2.1⟩
  have hCBC : ∀ f : l, f ∈ C.B → f ∈ C.S := fun f hf =>
    (C.loc f).2 ⟨f, hf, 1, C.B.one_mem, by simp, by simp⟩
  have hCBS1 : C.B ≤ S1.S := fun f hf => hCS1 (hCBC f hf)
  obtain ⟨S0, x0, hch0, hS10, hDen0, hmono0⟩ := exists_refinement_monomial_completion p Ω w hc κ l hκ hvff hth hE C.B S1.S S1.x
    S1.chart C.fg hCBS1 hDen1 Mh.card (fun i => ((Mh.equivFin.symm i : Mh) : Ω))
    (fun i => ⟨(hMh _ (Mh.equivFin.symm i).2).2, (hMh _ (Mh.equivFin.symm i).2).1⟩)
  have hCH0 : RegularChartData.IsRegularChartData (Desingularization.restrict w l) S0 x0 := ⟨hch0.1, hch0.2.1⟩
  have hx00 : ∀ i, ((x0 i : S0) : l) ≠ 0 := hch0.2.1.1
  obtain ⟨s0, b0, hs0, hb0B, hb0m, hB0le, hloc0⟩ := hDen0
  set B0 : Subalgebra κ l := C.B ⊔ Algebra.adjoin κ ((fun a => a / b0) '' (s0 : Set l)) with hB0
  have hb00 : b0 ≠ 0 := ne_zero_of_isUnitTimesMonomial hx00 hb0m
  have fracB : ∀ f : l, ∃ a b : l, a ∈ C.B ∧ b ∈ C.B ∧ b ≠ 0 ∧ f = a / b := by
    intro f
    obtain ⟨_, _, hfr, _⟩ := C.regm
    obtain ⟨s1, s2, hs2, hf⟩ := IsFractionRing.div_surjective (A := C.S) f
    have hs20 : (s2 : l) ≠ 0 := by
      intro h0; exact nonZeroDivisors.ne_zero hs2 (Subtype.ext h0)
    obtain ⟨g1, hg1, h1, hh1, hv1, he1⟩ := (C.loc s1).1 s1.2
    obtain ⟨g2, hg2, h2, hh2, hv2, he2⟩ := (C.loc s2).1 s2.2
    have hh10 : h1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    have hh20 : h2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hv2; exact zero_ne_one hv2
    have hg20 : g2 ≠ 0 := fun h0 => hs20 (by rw [he2, h0, zero_div])
    refine ⟨g1 * h2, h1 * g2, C.B.mul_mem hg1 hh2, C.B.mul_mem hh1 hg2, mul_ne_zero hh10 hg20, ?_⟩
    rw [← hf]
    show (s1 : l) / (s2 : l) = _
    rw [he1, he2]
    field_simp
  have fracB' : ∀ g ∈ l, ∃ a b : l, a ∈ C.B ∧ b ∈ C.B ∧ b ≠ 0 ∧ g = (a : Ω) / (b : Ω) := by
    intro g hg
    obtain ⟨a, b, ha, hb, hb0, he⟩ := fracB ⟨g, hg⟩
    exact ⟨a, b, ha, hb, hb0, by rw [← IntermediateField.coe_div, ← he]⟩
  choose! al bl hal hbl hbl0 heq using fun g (hg : g ∈ G) => fracB' g (hG g hg).1
  obtain ⟨tB, htB⟩ := C.fg
  set Bm : Subalgebra κ Ω := C.B.map l.val with hBmdef
  have hBm : Bm = Algebra.adjoin κ ((tB.image (fun t : l => (t : Ω)) : Finset Ω) : Set Ω) := by
    rw [hBmdef, ← htB, AlgHom.map_adjoin, Finset.coe_image]; rfl
  set T : Finset Ω := (tB.image (fun t : l => (t : Ω)) ∪ s0.image (fun a => ((a / b0 : l) : Ω))) ∪ G with hT
  set A : Subalgebra κ Ω := Algebra.adjoin κ (T : Set Ω) with hAdef
  have hBmA : Bm ≤ A := by
    rw [hBm]; exact Algebra.adjoin_mono (by
      rw [hT, Finset.coe_union, Finset.coe_union]
      exact Set.subset_union_left.trans Set.subset_union_left)
  have hsA : ∀ a ∈ s0, ((a / b0 : l) : Ω) ∈ A := fun a ha => Algebra.subset_adjoin (by
    rw [hT, Finset.coe_union, Finset.coe_union]
    exact Or.inl (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))))
  have hGA : ∀ g ∈ G, g ∈ A := fun g hg =>
    Algebra.subset_adjoin (by rw [hT, Finset.coe_union]; exact Set.mem_union_right _ hg)
  have hAfg : A.FG := ⟨_, rfl⟩
  have hAl : ∀ a ∈ A, a ∈ l ∧ w a ≤ 1 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [hT, Finset.mem_coe, Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
      rcases hx with (⟨t, ht, rfl⟩ | ⟨a, ha, rfl⟩) | hx
      · have htB' : t ∈ C.B := htB ▸ Algebra.subset_adjoin ht
        exact ⟨t.2, hCHC.valuation_le_one ⟨t, hCBC t htB'⟩⟩
      · refine ⟨(a / b0 : l).2, ?_⟩
        have hmem : a / b0 ∈ B0 := le_sup_right (a := C.B) (Algebra.subset_adjoin ⟨a, ha, rfl⟩)
        exact hB0le _ hmem
      · exact hG x hx
    | algebraMap c =>
      refine ⟨l.algebraMap_mem c, ?_⟩
      by_cases hc0 : c = 0
      · simp [hc0]
      · exact le_of_eq (hvff.2.1 c hc0)
    | add x y _ _ hx hy =>
      exact ⟨l.add_mem hx.1 hy.1, (w.map_add x y).trans (max_le hx.2 hy.2)⟩
    | mul x y _ _ hx hy =>
      exact ⟨l.mul_mem hx.1 hy.1, by rw [map_mul]; exact mul_le_one' hx.2 hy.2⟩
  have hfr : ∀ f ∈ l, ∃ a ∈ A, ∃ b ∈ A, f = a / b := by
    intro f hf
    obtain ⟨a, b, ha, hb, -, he⟩ := fracB' f hf
    exact ⟨a, hBmA (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩), b, hBmA (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩), he⟩
  set Ψ : Finset Ω := (((((Ml ∪ Finset.univ.image (C.boundary p w)) ∪
    Finset.univ.image (fun i => ((C.y i : C.S) : Ω))) ∪ G.image (fun g => (bl g : Ω))) ∪
    Finset.univ.image (fun i => (((x0 i : S0) : l) : Ω))) ∪ {(b0 : Ω)}) with hΨdef
  have hyne : ∀ i, ((C.y i : C.S) : Ω) ≠ 0 := by
    intro i
    have h := ne_zero_of_isRegularLocalModel C.regm (Fin.natAdd _ i)
    rw [Fin.append_right] at h
    exact coe_ne (fun h0 => h (Subtype.ext h0))
  have hΨ : ∀ g ∈ Ψ, g ∈ l ∧ g ≠ 0 := by
    intro g hg
    simp only [hΨdef, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hg
    rcases hg with (((((hm | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨g', hg', rfl⟩) | ⟨i, rfl⟩) | rfl)
    · exact hMl g hm
    · exact ⟨(C.x i : C.S).1.2, coe_ne (C.chart.2.1.1 i)⟩
    · exact ⟨(C.y i : C.S).1.2, hyne i⟩
    · exact ⟨(bl g').2, coe_ne (hbl0 g' hg')⟩
    · exact ⟨(x0 i : S0).1.2, coe_ne (hx00 i)⟩
    · exact ⟨b0.2, coe_ne hb00⟩
  obtain ⟨C', hD3, hAC, hMono⟩ := existsChartOverAlgebraWithMonomials p Ω w κ l hκ hvff hth hE A Ψ hAfg hAl hfr hΨ
  have hCHC' : RegularChartData.IsRegularChartData (Desingularization.restrict w l) C'.S C'.x := ⟨C'.chart.1, C'.chart.2.1⟩
  have hxC0 : ∀ i, ((C'.x i : C'.S) : l) ≠ 0 := C'.chart.2.1.1
  have monoL : ∀ g ∈ Ψ, ∀ gl : l, (gl : Ω) = g → Desingularization.IsUnitTimesMonomial C'.S C'.x gl := by
    intro g hg gl hgl
    obtain ⟨gl', hgl', hm⟩ := hMono g hg
    have : gl' = gl := Subtype.ext (hgl'.trans hgl.symm)
    exact this ▸ hm
  have memC : ∀ f : l, (f : Ω) ∈ C'.ambientSubring → f ∈ C'.S := by
    intro f hf
    obtain ⟨s, hs, hsf⟩ := Subalgebra.mem_map.1 hf
    have : s = f := Subtype.ext hsf
    exact this ▸ hs
  have hBC : ∀ f : l, f ∈ C.B → f ∈ C'.S := fun f hf =>
    memC f (hAC _ (hBmA (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)))
  have hB0C : B0 ≤ C'.S := by
    refine sup_le (fun f hf => hBC f hf) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact memC _ (hAC _ (hsA a ha))
  have hS0C : S0 ≤ C'.S := by
    intro f hf
    obtain ⟨g, hg, h, hh, hv, rfl⟩ := (hloc0 f).1 hf
    exact hCHC'.div_mem_of_valuation_eq_one (hB0C hg) (hB0C hh) hv
  have hSC : C.S ≤ C'.S := hCS1.trans (hS10.trans hS0C)
  have hCBC' : ∀ f : l, f ∈ C'.B → f ∈ C'.S := fun f hf =>
    (C'.loc f).2 ⟨f, hf, 1, C'.B.one_mem, by simp, by simp⟩
  set Pl : l := ∏ g ∈ G, bl g with hPl
  have hPB : Pl ∈ C.B := Subalgebra.prod_mem _ fun g hg => hbl g hg
  have hP0 : Pl ≠ 0 := Finset.prod_ne_zero_iff.2 hbl0
  have hPm : Desingularization.IsUnitTimesMonomial C'.S C'.x Pl :=
    Finset.prod_induction _ _ (fun a b ha hb => isUnitTimesMonomial_mul hxC0 ha hb) isUnitTimesMonomial_one fun g hg =>
      monoL _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))) (bl g) rfl
  have hb0m' : Desingularization.IsUnitTimesMonomial C'.S C'.x b0 := monoL _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) b0 rfl
  set βl : l := b0 * Pl with hβl
  have hβB : βl ∈ C.B := C.B.mul_mem hb0B hPB
  have hβ0 : βl ≠ 0 := mul_ne_zero hb00 hP0
  have hβm : Desingularization.IsUnitTimesMonomial C'.S C'.x βl := isUnitTimesMonomial_mul hxC0 hb0m' hPm
  have hβBm : (βl : Ω) ∈ Bm := Subalgebra.mem_map.2 ⟨βl, hβB, rfl⟩
  set L1 := awaySubalgebra Bm (βl : Ω) hβBm (coe_ne hβ0) with hL1
  have hAL1 : A ≤ L1 := by
    rw [hAdef, Algebra.adjoin_le_iff]
    intro x hx
    rw [hT, Finset.mem_coe, Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with (⟨t, ht, rfl⟩ | ⟨a, ha, rfl⟩) | hx
    · have htB' : t ∈ C.B := htB ▸ Algebra.subset_adjoin ht
      exact ⟨0, (t : Ω), Subalgebra.mem_map.2 ⟨t, htB', rfl⟩, by simp⟩
    · refine ⟨1, ((a * Pl : l) : Ω), Subalgebra.mem_map.2 ⟨_, C.B.mul_mem (hs0 a ha) hPB, rfl⟩, ?_⟩
      have h1 : (b0 : Ω) ≠ 0 := coe_ne hb00
      have h2 : (Pl : Ω) ≠ 0 := coe_ne hP0
      rw [pow_one, hβl]; push_cast
      field_simp
    · set P : l := ∏ g ∈ G.erase x, bl g
      have hPB' : P ∈ C.B := Subalgebra.prod_mem _ fun g hg => hbl g (Finset.mem_of_mem_erase hg)
      have hP0' : (P : Ω) ≠ 0 := coe_ne (Finset.prod_ne_zero_iff.2 fun g hg => hbl0 g (Finset.mem_of_mem_erase hg))
      have hb : ((bl x : l) : Ω) ≠ 0 := coe_ne (hbl0 x hx)
      have h1 : (b0 : Ω) ≠ 0 := coe_ne hb00
      refine ⟨1, ((al x * (b0 * P) : l) : Ω),
        Subalgebra.mem_map.2 ⟨_, C.B.mul_mem (hal x hx) (C.B.mul_mem hb0B hPB'), rfl⟩, ?_⟩
      have hβ : ((βl : l) : Ω) = (b0 : Ω) * ((bl x : Ω) * (P : Ω)) := by
        rw [hβl, hPl, ← Finset.mul_prod_erase G bl hx]; rfl
      rw [pow_one, hβ]
      push_cast
      rw [show (al x : Ω) * ((b0 : Ω) * (P : Ω)) / ((b0 : Ω) * ((bl x : Ω) * (P : Ω))) = (al x : Ω) / (bl x : Ω) by
        field_simp]
      exact heq x hx
  have hclA : ∀ y ∈ Subring.closure (A : Set Ω), y ∈ A := fun y hy =>
    (Subring.closure_le (t := A.toSubring)).2 (fun z hz => hz) hy
  obtain ⟨s, b1, hs, hb1A, ⟨b1l, hb1l, hb1m⟩, hCB⟩ := hD3
  obtain ⟨n0, e0, he0, hb1e⟩ := hAL1 (hclA _ hb1A)
  obtain ⟨e0l, he0l, rfl⟩ := Subalgebra.mem_map.1 he0
  have he0c : l.val e0l = (e0l : Ω) := rfl
  rw [he0c] at hb1e
  have hb1l0 : b1l ≠ 0 := ne_zero_of_isUnitTimesMonomial hxC0 hb1m
  have he0eq : e0l = b1l * βl ^ n0 := by
    apply Subtype.ext
    have hβn : ((βl : Ω)) ^ n0 ≠ 0 := pow_ne_zero _ (coe_ne hβ0)
    push_cast
    rw [hb1l, hb1e]
    field_simp
  have he0m : Desingularization.IsUnitTimesMonomial C'.S C'.x e0l := he0eq ▸ isUnitTimesMonomial_mul hxC0 hb1m (MonomialFractionClosure.isUnitTimesMonomial_pow hβm n0)
  have he00 : e0l ≠ 0 := ne_zero_of_isUnitTimesMonomial hxC0 he0m
  set Dl : l := βl * e0l with hDl
  have hDB : Dl ∈ C.B := C.B.mul_mem hβB he0l
  have hD0 : Dl ≠ 0 := mul_ne_zero hβ0 he00
  have hDm : Desingularization.IsUnitTimesMonomial C'.S C'.x Dl := isUnitTimesMonomial_mul hxC0 hβm he0m
  have hDBm : (Dl : Ω) ∈ Bm := Subalgebra.mem_map.2 ⟨Dl, hDB, rfl⟩
  set L2 := awaySubalgebra Bm (Dl : Ω) hDBm (coe_ne hD0) with hL2
  have hL12 : ∀ f ∈ L1, f ∈ L2 := by
    rintro _ ⟨n, e, he, rfl⟩
    refine ⟨n, e * (e0l : Ω) ^ n, Bm.mul_mem he (Bm.pow_mem (Subalgebra.mem_map.2 ⟨e0l, he0l, rfl⟩) _), ?_⟩
    have h1 : (βl : Ω) ≠ 0 := coe_ne hβ0
    have h2 : (e0l : Ω) ≠ 0 := coe_ne he00
    rw [hDl]; push_cast
    rw [mul_pow]; field_simp
  have hinv : b1⁻¹ ∈ L2 := by
    refine ⟨1, (βl : Ω) ^ (n0 + 1), Bm.pow_mem hβBm _, ?_⟩
    have h1 : (βl : Ω) ≠ 0 := coe_ne hβ0
    have h2 : (e0l : Ω) ≠ 0 := coe_ne he00
    rw [hb1e, hDl]; push_cast
    field_simp
    ring
  have hclos : ∀ y ∈ Subring.closure ((A : Set Ω) ∪ (fun a => a / b1) '' (s : Set Ω)), y ∈ L2 := by
    intro y hy
    refine (Subring.closure_le (t := L2.toSubring)).2 ?_ hy
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact hL12 _ (hAL1 hz)
    · show a / b1 ∈ L2
      rw [div_eq_mul_inv]
      exact L2.mul_mem (hL12 _ (hAL1 (hclA _ (hs a ha)))) hinv
  obtain ⟨tC, htC⟩ := C'.fg
  set A' : Subalgebra κ l := Algebra.adjoin κ ((tB ∪ tC : Finset l) : Set l) with hA'
  have hBA' : C.B ≤ A' := by
    rw [← htB]; exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  have hCA' : C'.B ≤ A' := by
    rw [← htC]; exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_right)
  have hA'C : A' ≤ C'.S := by
    rw [hA', Algebra.adjoin_le_iff]
    intro f hf
    rw [Finset.coe_union] at hf
    rcases hf with hf | hf
    · exact hBC f (htB ▸ Algebra.subset_adjoin hf)
    · exact hCBC' f (htC ▸ Algebra.subset_adjoin hf)
  have hA'L2 : A' ≤ L2.comap l.val := by
    rw [hA', Algebra.adjoin_le_iff]
    intro f hf
    rw [Finset.coe_union] at hf
    rcases hf with hf | hf
    · exact ⟨0, (f : Ω), Subalgebra.mem_map.2 ⟨f, htB ▸ Algebra.subset_adjoin hf, rfl⟩, by simp⟩
    · exact hclos _ (hCB (Subalgebra.mem_map.2 ⟨f, htC ▸ Algebra.subset_adjoin hf, rfl⟩))
  have hDen : Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w l) C.B C'.S C'.x := by
    refine MonomialFractionClosure.isLocalizationOfMonomialQuotientAlgebra_of_localization w C.B A' C'.S C'.x Dl hDB hD0 hDm ⟨_, hA'.symm⟩ hBA' ?_ ?_ ?_
    · intro f hf
      obtain ⟨n, e, he, hfe⟩ := hA'L2 hf
      obtain ⟨el, hel, rfl⟩ := Subalgebra.mem_map.1 he
      refine ⟨n, el, hel, Subtype.ext ?_⟩
      push_cast
      exact hfe
    · intro f hf
      exact hCHC'.valuation_le_one ⟨f, hA'C hf⟩
    · intro f
      constructor
      · intro hf
        obtain ⟨g, hg, h, hh, hv, he⟩ := (C'.loc f).1 hf
        exact ⟨g, hCA' hg, h, hCA' hh, hv, he⟩
      · rintro ⟨g, hg, h, hh, hv, rfl⟩
        exact hCHC'.div_mem_of_valuation_eq_one (hA'C hg) (hA'C hh) hv
  have hringS0 : (S0.map l.val).toSubring ≤ C'.ambientSubring := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact Subalgebra.mem_map.mpr ⟨x, hS0C hx, rfl⟩
  have hx0C : ∀ i, IsMonomialInCompletion w C'.ambientSubring (C'.boundary p w) (((x0 i : S0) : l) : Ω) := fun i =>
    StepCompletionInclusions.isMonomialInCompletion_of_isMonomialInChart C' le_rfl ⟨_, rfl, monoL _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) _ rfl⟩
  refine ⟨C', ⟨⟨hSC, hDen, fun i => ?_⟩, fun i => ?_⟩, ?_, fun g hg => hAC g (hGA g hg), fun m hm => ?_, fun m hm => ?_⟩
  · exact monoL _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))) _ rfl
  · exact monoL _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))) _ rfl
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact Subalgebra.mem_map.mpr ⟨x, hS0C (hS10 hx), rfl⟩
  · exact hMono m (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))))
  · have h := hmono0 (Mh.equivFin ⟨m, hm⟩)
    simp only [Equiv.symm_apply_apply] at h
    exact monomialTransfersOfHatSubset Ω w _ _ _ _ (ClosedBallIdeal.adicCompletion_mono w hringS0) hx0C m h

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
