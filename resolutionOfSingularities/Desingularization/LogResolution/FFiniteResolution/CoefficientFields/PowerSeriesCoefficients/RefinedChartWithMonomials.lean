import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialChartUniformization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.IntersectCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitTimesMonomialCharts

theorem ne_zero_of_isRegularLocalModel {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
    {R : Subalgebra k K} {m : ℕ} {z : Fin m → R} (h : Desingularization.IsRegularLocalModel v R z) (j : Fin m) : z j ≠ 0 := by
  classical
  obtain ⟨hreg, -, -, -, -, hspan, hdim⟩ := h
  have := hreg
  intro hz
  set T : Finset R := (Finset.univ.erase j).image z with hT
  have h1 : IsLocalRing.maximalIdeal R = Ideal.span (T : Set R) := by
    rw [← hspan]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hij : i = j
      · subst hij; rw [hz]; exact zero_mem _
      · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩, rfl⟩))
    · apply Ideal.span_mono
      intro x hx
      simp only [hT, Finset.coe_image, Set.mem_image] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨i, rfl⟩
  have h2 := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [h1, hdim] at h2
  have h3 : (Ideal.span (T : Set R)).spanFinrank ≤ T.card := by
    have := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (T.finite_toSet)
    rwa [Set.ncard_coe_finset] at this
  have h4 : T.card ≤ m - 1 := Finset.card_image_le.trans (by simp)
  have h5 : m ≤ (Ideal.span (T : Set R)).spanFinrank := by exact_mod_cast h2
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  omega

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {R : Subalgebra k K} {r : ℕ} {x : Fin r → R}

theorem ne_zero_of_isUnitTimesMonomial (hx : ∀ i, (x i : K) ≠ 0) {b : K} (hb : Desingularization.IsUnitTimesMonomial R x b) : b ≠ 0 := by
  obtain ⟨e, a, rfl⟩ := hb
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i))
  intro h0
  have : ((e : R) : K) * (((e⁻¹ : Rˣ) : R) : K) = 1 := by
    show (((e : R) * ((e⁻¹ : Rˣ) : R) : R) : K) = 1
    rw [Units.mul_inv]; rfl
  rw [h0, zero_mul] at this
  exact zero_ne_one this

theorem isUnitTimesMonomial_mul (hx : ∀ i, (x i : K) ≠ 0) {a b : K} (ha : Desingularization.IsUnitTimesMonomial R x a) (hb : Desingularization.IsUnitTimesMonomial R x b) :
    Desingularization.IsUnitTimesMonomial R x (a * b) := by
  obtain ⟨e1, a1, rfl⟩ := ha
  obtain ⟨e2, a2, rfl⟩ := hb
  refine ⟨e1 * e2, a1 + a2, ?_⟩
  simp only [Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib, Units.val_mul, Subalgebra.coe_mul]
  ring

theorem isUnitTimesMonomial_one : Desingularization.IsUnitTimesMonomial R x 1 := ⟨1, 0, by simp⟩

def awaySubalgebra {κ Ω : Type u} [Field κ] [Field Ω] [Algebra κ Ω] (Bm : Subalgebra κ Ω) (D : Ω) (hD : D ∈ Bm)
    (hD0 : D ≠ 0) : Subalgebra κ Ω where
  carrier := {f | ∃ n : ℕ, ∃ e ∈ Bm, f = e / D ^ n}
  mul_mem' := by
    rintro _ _ ⟨n1, e1, he1, rfl⟩ ⟨n2, e2, he2, rfl⟩
    exact ⟨n1 + n2, e1 * e2, Bm.mul_mem he1 he2, by rw [pow_add, div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨n1, e1, he1, rfl⟩ ⟨n2, e2, he2, rfl⟩
    refine ⟨n1 + n2, e1 * D ^ n2 + e2 * D ^ n1,
      Bm.add_mem (Bm.mul_mem he1 (Bm.pow_mem hD _)) (Bm.mul_mem he2 (Bm.pow_mem hD _)), ?_⟩
    have h1 : D ^ n1 ≠ 0 := pow_ne_zero _ hD0
    have h2 : D ^ n2 ≠ 0 := pow_ne_zero _ hD0
    rw [pow_add]; field_simp
  algebraMap_mem' := fun c => ⟨0, algebraMap κ Ω c, Bm.algebraMap_mem c, by simp⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitTimesMonomialCharts

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitTimesMonomialCharts

variable (p : ℕ) [Fact p.Prime]

theorem existsRefinedChartWithMonomials_of_existsChartOverAlgebra (hN : ExistsChartOverAlgebraWithMonomials.{u} p) : ExistsRefinedChartWithMonomials.{u} p := by
  intro Ω _ _ _ w hc κ l hκ hvff hth hE S G M hG hM
  classical
  have coe_ne : ∀ {a : l}, a ≠ 0 → (a : Ω) ≠ 0 := fun {a} h h' => h (Subtype.ext (by simpa using h'))
  have hCHS : RegularChartData.IsRegularChartData (Desingularization.restrict w l) S.S S.x := ⟨S.chart.1, S.chart.2.1⟩
  have hBS : ∀ f : l, f ∈ S.B → f ∈ S.S := fun f hf =>
    (S.loc f).2 ⟨f, hf, 1, S.B.one_mem, by simp, by simp⟩
  have fracB : ∀ f : l, ∃ a b : l, a ∈ S.B ∧ b ∈ S.B ∧ b ≠ 0 ∧ f = a / b := by
    intro f
    obtain ⟨_, _, hfr, _⟩ := S.regm
    obtain ⟨s1, s2, hs2, hf⟩ := IsFractionRing.div_surjective (A := S.S) f
    have hs20 : (s2 : l) ≠ 0 := by
      intro h0; exact nonZeroDivisors.ne_zero hs2 (Subtype.ext h0)
    obtain ⟨g1, hg1, h1, hh1, hv1, he1⟩ := (S.loc s1).1 s1.2
    obtain ⟨g2, hg2, h2, hh2, hv2, he2⟩ := (S.loc s2).1 s2.2
    have hh10 : h1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    have hh20 : h2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hv2; exact zero_ne_one hv2
    have hg20 : g2 ≠ 0 := fun h0 => hs20 (by rw [he2, h0, zero_div])
    refine ⟨g1 * h2, h1 * g2, S.B.mul_mem hg1 hh2, S.B.mul_mem hh1 hg2, mul_ne_zero hh10 hg20, ?_⟩
    rw [← hf]
    show (s1 : l) / (s2 : l) = _
    rw [he1, he2]
    field_simp
  have fracB' : ∀ g ∈ l, ∃ a b : l, a ∈ S.B ∧ b ∈ S.B ∧ b ≠ 0 ∧ g = (a : Ω) / (b : Ω) := by
    intro g hg
    obtain ⟨a, b, ha, hb, hb0, he⟩ := fracB ⟨g, hg⟩
    exact ⟨a, b, ha, hb, hb0, by rw [← IntermediateField.coe_div, ← he]⟩
  choose! al bl hal hbl hb0 heq using fun g (hg : g ∈ G) => fracB' g (hG g hg).1
  obtain ⟨tB, htB⟩ := S.fg
  set Bm : Subalgebra κ Ω := S.B.map l.val with hBmdef
  have hBm : Bm = Algebra.adjoin κ ((tB.image (fun t : l => (t : Ω)) : Finset Ω) : Set Ω) := by
    rw [hBmdef, ← htB, AlgHom.map_adjoin, Finset.coe_image]; rfl
  set A : Subalgebra κ Ω := Algebra.adjoin κ (((tB.image (fun t : l => (t : Ω))) ∪ G : Finset Ω) : Set Ω) with hAdef
  have hBmA : Bm ≤ A := by
    rw [hBm]; exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  have hGA : ∀ g ∈ G, g ∈ A := fun g hg =>
    Algebra.subset_adjoin (by rw [Finset.coe_union]; exact Set.mem_union_right _ hg)
  have hAfg : A.FG := ⟨_, rfl⟩
  have hAl : ∀ a ∈ A, a ∈ l ∧ w a ≤ 1 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨t, ht, rfl⟩ | hx
      · have htB' : t ∈ S.B := htB ▸ Algebra.subset_adjoin ht
        exact ⟨t.2, hCHS.valuation_le_one ⟨t, hBS t htB'⟩⟩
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
  set Ψ : Finset Ω := ((M ∪ Finset.univ.image (S.boundary p w)) ∪
    Finset.univ.image (fun i => ((S.y i : S.S) : Ω))) ∪ G.image (fun g => (bl g : Ω)) with hΨdef
  have hyne : ∀ i, ((S.y i : S.S) : Ω) ≠ 0 := by
    intro i
    have h := ne_zero_of_isRegularLocalModel S.regm (Fin.natAdd _ i)
    rw [Fin.append_right] at h
    exact coe_ne (fun h0 => h (Subtype.ext h0))
  have hΨ : ∀ g ∈ Ψ, g ∈ l ∧ g ≠ 0 := by
    intro g hg
    simp only [hΨdef, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ((hm | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨g', hg', rfl⟩
    · exact hM g hm
    · exact ⟨(S.x i : S.S).1.2, coe_ne (S.chart.2.1.1 i)⟩
    · exact ⟨(S.y i : S.S).1.2, hyne i⟩
    · exact ⟨(bl g').2, coe_ne (hb0 g' hg')⟩
  obtain ⟨C, hD3, hAC, hMono⟩ := hN Ω w κ l hκ hvff hth hE A Ψ hAfg hAl hfr hΨ
  have hCHC : RegularChartData.IsRegularChartData (Desingularization.restrict w l) C.S C.x := ⟨C.chart.1, C.chart.2.1⟩
  have hxC0 : ∀ i, ((C.x i : C.S) : l) ≠ 0 := C.chart.2.1.1
  have monoL : ∀ g ∈ Ψ, ∀ gl : l, (gl : Ω) = g → Desingularization.IsUnitTimesMonomial C.S C.x gl := by
    intro g hg gl hgl
    obtain ⟨gl', hgl', hm⟩ := hMono g hg
    have : gl' = gl := Subtype.ext (hgl'.trans hgl.symm)
    exact this ▸ hm
  have memC : ∀ f : l, (f : Ω) ∈ C.ambientSubring → f ∈ C.S := by
    intro f hf
    obtain ⟨s, hs, hsf⟩ := Subalgebra.mem_map.1 hf
    have : s = f := Subtype.ext hsf
    exact this ▸ hs
  have hBC : ∀ f : l, f ∈ S.B → f ∈ C.S := fun f hf =>
    memC f (hAC _ (hBmA (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)))
  have hSC : S.S ≤ C.S := by
    intro f hf
    obtain ⟨g, hg, h, hh, hv, rfl⟩ := (S.loc f).1 hf
    exact hCHC.div_mem_of_valuation_eq_one (hBC g hg) (hBC h hh) hv
  have hCBC : ∀ f : l, f ∈ C.B → f ∈ C.S := fun f hf =>
    (C.loc f).2 ⟨f, hf, 1, C.B.one_mem, by simp, by simp⟩
  set βl : l := ∏ g ∈ G, bl g with hβl
  have hβB : βl ∈ S.B := Subalgebra.prod_mem _ fun g hg => hbl g hg
  have hβ0 : βl ≠ 0 := Finset.prod_ne_zero_iff.2 hb0
  have hβm : Desingularization.IsUnitTimesMonomial C.S C.x βl :=
    Finset.prod_induction _ _ (fun a b ha hb => isUnitTimesMonomial_mul hxC0 ha hb) isUnitTimesMonomial_one fun g hg =>
      monoL _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)) (bl g) rfl
  have hβBm : (βl : Ω) ∈ Bm := Subalgebra.mem_map.2 ⟨βl, hβB, rfl⟩
  set L1 := awaySubalgebra Bm (βl : Ω) hβBm (coe_ne hβ0) with hL1
  have hAL1 : A ≤ L1 := by
    rw [hAdef, Algebra.adjoin_le_iff]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨t, ht, rfl⟩ | hx
    · have htB' : t ∈ S.B := htB ▸ Algebra.subset_adjoin ht
      exact ⟨0, (t : Ω), Subalgebra.mem_map.2 ⟨t, htB', rfl⟩, by simp⟩
    · set P : l := ∏ g ∈ G.erase x, bl g
      have hPB : P ∈ S.B := Subalgebra.prod_mem _ fun g hg => hbl g (Finset.mem_of_mem_erase hg)
      have hP0 : (P : Ω) ≠ 0 := coe_ne (Finset.prod_ne_zero_iff.2 fun g hg => hb0 g (Finset.mem_of_mem_erase hg))
      have hb : ((bl x : l) : Ω) ≠ 0 := coe_ne (hb0 x hx)
      refine ⟨1, ((al x * P : l) : Ω), Subalgebra.mem_map.2 ⟨_, S.B.mul_mem (hal x hx) hPB, rfl⟩, ?_⟩
      have hβ : ((βl : l) : Ω) = (bl x : Ω) * (P : Ω) := by
        rw [hβl, ← Finset.mul_prod_erase G bl hx]; rfl
      rw [pow_one, hβ, IntermediateField.coe_mul, mul_div_mul_right _ _ hP0]
      exact heq x hx
  have hclA : ∀ y ∈ Subring.closure (A : Set Ω), y ∈ A := fun y hy =>
    (Subring.closure_le (t := A.toSubring)).2 (fun z hz => hz) hy
  obtain ⟨s, b0, hs, hb0A, ⟨b0l, hb0l, hb0m⟩, hCB⟩ := hD3
  obtain ⟨n0, e0, he0, hb0e⟩ := hAL1 (hclA _ hb0A)
  obtain ⟨e0l, he0l, rfl⟩ := Subalgebra.mem_map.1 he0
  have he0c : l.val e0l = (e0l : Ω) := rfl
  rw [he0c] at hb0e
  have hb0l0 : b0l ≠ 0 := ne_zero_of_isUnitTimesMonomial hxC0 hb0m
  have he0eq : e0l = b0l * βl ^ n0 := by
    apply Subtype.ext
    have hβn : ((βl : Ω)) ^ n0 ≠ 0 := pow_ne_zero _ (coe_ne hβ0)
    push_cast
    rw [hb0l, hb0e]
    field_simp
  have he0m : Desingularization.IsUnitTimesMonomial C.S C.x e0l := he0eq ▸ isUnitTimesMonomial_mul hxC0 hb0m (MonomialFractionClosure.isUnitTimesMonomial_pow hβm n0)
  have he00 : e0l ≠ 0 := ne_zero_of_isUnitTimesMonomial hxC0 he0m
  set Dl : l := βl * e0l with hDl
  have hDB : Dl ∈ S.B := S.B.mul_mem hβB he0l
  have hD0 : Dl ≠ 0 := mul_ne_zero hβ0 he00
  have hDm : Desingularization.IsUnitTimesMonomial C.S C.x Dl := isUnitTimesMonomial_mul hxC0 hβm he0m
  have hDBm : (Dl : Ω) ∈ Bm := Subalgebra.mem_map.2 ⟨Dl, hDB, rfl⟩
  set L2 := awaySubalgebra Bm (Dl : Ω) hDBm (coe_ne hD0) with hL2
  have hL12 : ∀ f ∈ L1, f ∈ L2 := by
    rintro _ ⟨n, e, he, rfl⟩
    refine ⟨n, e * (e0l : Ω) ^ n, Bm.mul_mem he (Bm.pow_mem (Subalgebra.mem_map.2 ⟨e0l, he0l, rfl⟩) _), ?_⟩
    have h1 : (βl : Ω) ≠ 0 := coe_ne hβ0
    have h2 : (e0l : Ω) ≠ 0 := coe_ne he00
    rw [hDl]; push_cast
    rw [mul_pow]; field_simp
  have hinv : b0⁻¹ ∈ L2 := by
    refine ⟨1, (βl : Ω) ^ (n0 + 1), Bm.pow_mem hβBm _, ?_⟩
    have h1 : (βl : Ω) ≠ 0 := coe_ne hβ0
    have h2 : (e0l : Ω) ≠ 0 := coe_ne he00
    rw [hb0e, hDl]; push_cast
    field_simp
    ring
  have hclos : ∀ y ∈ Subring.closure ((A : Set Ω) ∪ (fun a => a / b0) '' (s : Set Ω)), y ∈ L2 := by
    intro y hy
    refine (Subring.closure_le (t := L2.toSubring)).2 ?_ hy
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact hL12 _ (hAL1 hz)
    · show a / b0 ∈ L2
      rw [div_eq_mul_inv]
      exact L2.mul_mem (hL12 _ (hAL1 (hclA _ (hs a ha)))) hinv
  obtain ⟨tC, htC⟩ := C.fg
  set A' : Subalgebra κ l := Algebra.adjoin κ ((tB ∪ tC : Finset l) : Set l) with hA'
  have hBA' : S.B ≤ A' := by
    rw [← htB]; exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  have hCA' : C.B ≤ A' := by
    rw [← htC]; exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_right)
  have hA'C : A' ≤ C.S := by
    rw [hA', Algebra.adjoin_le_iff]
    intro f hf
    rw [Finset.coe_union] at hf
    rcases hf with hf | hf
    · exact hBC f (htB ▸ Algebra.subset_adjoin hf)
    · exact hCBC f (htC ▸ Algebra.subset_adjoin hf)
  have hA'L2 : A' ≤ L2.comap l.val := by
    rw [hA', Algebra.adjoin_le_iff]
    intro f hf
    rw [Finset.coe_union] at hf
    rcases hf with hf | hf
    · exact ⟨0, (f : Ω), Subalgebra.mem_map.2 ⟨f, htB ▸ Algebra.subset_adjoin hf, rfl⟩, by simp⟩
    · exact hclos _ (hCB (Subalgebra.mem_map.2 ⟨f, htC ▸ Algebra.subset_adjoin hf, rfl⟩))
  have hDen : Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w l) S.B C.S C.x := by
    refine MonomialFractionClosure.isLocalizationOfMonomialQuotientAlgebra_of_localization w S.B A' C.S C.x Dl hDB hD0 hDm ⟨_, hA'.symm⟩ hBA' ?_ ?_ ?_
    · intro f hf
      obtain ⟨n, e, he, hfe⟩ := hA'L2 hf
      obtain ⟨el, hel, rfl⟩ := Subalgebra.mem_map.1 he
      refine ⟨n, el, hel, Subtype.ext ?_⟩
      push_cast
      exact hfe
    · intro f hf
      exact hCHC.valuation_le_one ⟨f, hA'C hf⟩
    · intro f
      constructor
      · intro hf
        obtain ⟨g, hg, h, hh, hv, he⟩ := (C.loc f).1 hf
        exact ⟨g, hCA' hg, h, hCA' hh, hv, he⟩
      · rintro ⟨g, hg, h, hh, hv, rfl⟩
        exact hCHC.div_mem_of_valuation_eq_one (hA'C hg) (hA'C hh) hv
  refine ⟨C, ⟨⟨hSC, hDen, fun i => ?_⟩, fun i => ?_⟩, fun g hg => hAC g (hGA g hg), fun m hm => ?_⟩
  · exact monoL _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))) _ rfl
  · exact monoL _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) _ rfl
  · exact hMono m (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))

theorem existsRefinedChartWithMonomials : ExistsRefinedChartWithMonomials.{u} p := existsRefinedChartWithMonomials_of_existsChartOverAlgebra p (existsChartOverAlgebraWithMonomials p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
