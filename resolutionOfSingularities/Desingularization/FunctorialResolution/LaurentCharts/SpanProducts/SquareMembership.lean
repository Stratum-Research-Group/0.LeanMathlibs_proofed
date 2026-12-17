import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IntegralClosureFormula
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.LinkedProducts
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedChartPairs.AdmissibleElements
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.SquareMembership
universe u

section

open AddMonoidAlgebra

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_monomialInv_mem_normalizedGradedBlowup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (c : FractionRing A)
    (n : Fin r → ℤ) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hz : z ∈ Submodule.span R G) : z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_monomialInverse_mem_normalizedGradedBlowup R c n hy
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Subalgebra.add_mem _ ha hb
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup R G c n a.2) hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_of_mem_span_of_subset {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hS : S ⊆ R) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hz : z ∈ Submodule.span R S) : z ∈ R := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul a y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hy

private theorem laurentIntegralClosure_le_of_integrallyClosed {S T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} (hT : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn T)
    (h : S ≤ T) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent S ≤ T := fun x hx =>
  hT x (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.isIntegral_of_isIntegral_of_subset S T (fun y hy => h hy) hx)

private theorem degreeZeroPart_mono {S T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} (h : S ≤ T) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart T :=
  inf_le_inf_right _ h

private theorem constant_square_mem_span_mul_of_fractionRing (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A)
    {Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {n : Fin r → ℤ} {c : FractionRing A} (hg : single n c ∈ Gn) :
    (single 0 (c ^ 2 * ∏ D, (l D)⁻¹ ^ (-(n D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn) := by
  have hτ : ∀ D ∈ (Finset.univ : Finset (Fin r)),
      (single (2 • Pi.single D (1 : ℤ)) ((fun D => (l D)⁻¹) D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
      (single (-(2 • Pi.single D (1 : ℤ))) ((fun D => (l D)⁻¹) D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
    fun D _ => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.squareMonomial_mem_normalizedLaurentChart O l D, by simp only [inv_inv]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inverseSquareMonomial_mem_normalizedLaurentChart O l D⟩
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_prod_weightTwo_mem hτ (-n) (fun D hD => absurd (Finset.mem_univ D) hD)
  have e : (single 0 (c ^ 2 * ∏ D, (l D)⁻¹ ^ (-(n D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      (⟨_, ht⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) • (single n c * single n c) := by
    rw [Subalgebra.smul_def, smul_eq_mul, single_mul_single, single_mul_single]
    congr 1
    · ext D; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply]; ring
    · simp only [Pi.neg_apply]; ring
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hg, _, hg, rfl⟩)

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.constant_part_mem_normalizedChart (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A) (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (hOic : ∀ x : FractionRing A, IsIntegral O x → x ∈ O)
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hfin : Gn.Finite)
    (hmon : ∀ g ∈ Gn, ∃ (n : Fin r → ℤ) (c : FractionRing A), c ≠ 0 ∧ g = single n c) (hGY : Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    {cn : FractionRing A} (hcn : cn ≠ 0)
    (hm : (single 0 cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn))
    (X : Subalgebra A (FractionRing A)) (Ls : Set (FractionRing A)) (g0 : FractionRing A)
    (hk : ∀ c : k, algebraMap k (FractionRing A) c ∈ X) (hXO : ∀ x ∈ X, x ∈ O)
    (hOC : ∀ x ∈ O, x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) Ls g0)
    (hJC : ∀ z : FractionRing A, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn) → z * cn⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) Ls g0)
    (hLJ : ∀ s ∈ Ls, (single 0 (s * g0⁻¹ * cn) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) Gn Gn)) :
    (fun x => single 0 x) '' (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) Ls g0 : Set (FractionRing A)) =
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (insert (single 0 cn) (Set.image2 (· * ·) Gn Gn)) cn 0) :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
  classical
  set Y := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l with hYdef
  set Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := insert (single 0 cn) (Set.image2 (· * ·) Gn Gn) with hGn'def
  set C3 := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X : Set (FractionRing A)) Ls g0 with hC3def
  have HT := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.image_normalizedBlowup_eq_degreeZeroPart_of_mem k A r X Ls g0 hk
  rw [← hC3def] at HT
  set T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((fun x =>
    (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' ((X : Set (FractionRing A)) ∪ (fun y => y * g0⁻¹) '' Ls))) with hTdef
  have hTic : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn T := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integrallyClosedIn_integralClosure _
  have hC3T : ∀ x ∈ C3, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ T := by
    intro x hx
    have h1 : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (fun x => single 0 x) '' (C3 : Set (FractionRing A)) :=
      ⟨x, hx, rfl⟩
    rw [HT] at h1
    exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 h1).1
  have hspan' : ∀ z ∈ Submodule.span Y (Set.image2 (· * ·) Gn Gn), z ∈ Submodule.span Y Gn' := by
    intro z hz
    refine Submodule.span_le.2 ?_ hz
    intro x hx
    exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)
  have hNic : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn' cn 0) := fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedGradedBlowup_integrally_closed hz
  rw [HT]
  refine Set.Subset.antisymm (degreeZeroPart_mono (laurentIntegralClosure_le_of_integrallyClosed hNic (Algebra.adjoin_le ?_))) ?_
  · rintro _ ⟨x, hx | ⟨s, hs, rfl⟩, rfl⟩
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup Y Gn' cn 0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l (isIntegral_algebraMap (x := (⟨x, hXO x hx⟩ : O))))
    · show (single 0 (s * g0⁻¹) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _
      have e : (single 0 (s * g0⁻¹) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 (s * g0⁻¹ * cn) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn 0 := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero, single_mul_single, add_zero]; congr 1; field_simp
      rw [e]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_monomialInv_mem_normalizedGradedBlowup Y Gn' cn 0 (hspan' _ (hLJ s hs))
  · obtain ⟨N, e, he⟩ := hfin.fin_embedding
    have hmemG : ∀ a : Fin N, e a ∈ Gn := fun a => he ▸ ⟨a, rfl⟩
    choose na ca hca using fun a => hmon (e a) (hmemG a)
    let pr : Fin (N * N) → Fin N × Fin N := finProdFinEquiv.symm
    let c : Fin (N * N + 1) → FractionRing A := Fin.cons cn (fun p => ca (pr p).1 * ca (pr p).2)
    let wt : Fin (N * N + 1) → Fin r → ℤ := Fin.cons 0 (fun p => na (pr p).1 + na (pr p).2)
    have hc0 : ∀ i, c i ≠ 0 := fun i => Fin.cases hcn (fun p => mul_ne_zero (hca _).1 (hca _).1) i
    have hprod : ∀ p : Fin (N * N), (single (wt p.succ) (c p.succ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
        e (pr p).1 * e (pr p).2 := fun p => by
      show single (na (pr p).1 + na (pr p).2) (ca (pr p).1 * ca (pr p).2) = _
      rw [(hca _).2, (hca _).2, single_mul_single]
    have hrange : Set.range (fun i => (single (wt i) (c i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = Gn' := by
      ext g
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases ?_ (fun p => ?_) i
        · exact Set.mem_insert _ _
        · show single (wt p.succ) (c p.succ) ∈ Gn'
          rw [hprod p]; exact Set.mem_insert_of_mem _ ⟨_, hmemG _, _, hmemG _, rfl⟩
      · rintro (hg | ⟨x, hx, y, hy, rfl⟩)
        · exact ⟨0, by rw [hg]; rfl⟩
        · rw [← he] at hx hy
          obtain ⟨a, rfl⟩ := hx
          obtain ⟨b, rfl⟩ := hy
          refine ⟨(finProdFinEquiv (a, b)).succ, ?_⟩
          show single (wt (finProdFinEquiv (a, b)).succ) (c (finProdFinEquiv (a, b)).succ) = e a * e b
          rw [hprod]
          simp only [pr, Equiv.symm_apply_apply]
    have hmemY : ∀ i, (single (wt i) (c i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y := fun i => by
      have : (single (wt i) (c i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Gn' := hrange ▸ ⟨i, rfl⟩
      rcases this with h0 | ⟨x, hx, y, hy, hxy⟩
      · rw [h0]
        refine _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_of_mem_span_of_subset ?_ hm
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact Y.mul_mem (hGY hx) (hGY hy)
      · rw [← hxy]; exact Y.mul_mem (hGY hx) (hGY hy)
    have HQ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZero_integralClosure_blowup_eq_masked k (FractionRing A) r Y (fun D => (l D)⁻¹) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O l) (fun D => inv_ne_zero (hl D))
      (fun D => Or.inl ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.squareMonomial_mem_normalizedLaurentChart O l D, by simp only [inv_inv]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inverseSquareMonomial_mem_normalizedLaurentChart O l D⟩)
      (N * N) c wt hc0 hmemY
    have hset : (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn 0) '' Gn' =
        Set.range (fun i => (single (wt i) (c i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (wt 0)) := by
      rw [← hrange, ← Set.range_comp]; rfl
    have hN : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn' cn 0 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
        Set.range (fun i => (single (wt i) (c i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (wt 0)))) := by
      show (integralClosure (Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
        (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn 0) '' Gn')) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)).restrictScalars k = _
      rw [hset]; rfl
    rw [hN, HQ]
    refine degreeZeroPart_mono (laurentIntegralClosure_le_of_integrallyClosed hTic (Algebra.adjoin_le ?_))
    have hOicIn : IsIntegrallyClosedIn O (FractionRing A) :=
      isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, hOic x hx⟩, rfl⟩⟩
    have hspec := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_properties k (FractionRing A) r O l hl hlO
    have hsq : ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm (fun D => (l D)⁻¹) (c i) (wt i) *
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0 ^ 2 * ∏ D : Fin r, (l D)⁻¹ ^ (-(wt 0 D))) 0 =
        single 0 (c i ^ 2 * (∏ D : Fin r, (l D)⁻¹ ^ (-(wt i D))) * cn⁻¹ * cn⁻¹) := by
      intro i
      have h0 : c 0 = cn := rfl
      have hw0 : wt 0 = 0 := rfl
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
      rw [single_mul_single, neg_zero, add_zero, h0, hw0]
      congr 1
      simp only [Pi.zero_apply, neg_zero, zpow_zero, Finset.prod_const_one, mul_one]
      rw [sq cn, mul_inv]; ring
    rintro f (hf | ⟨i, rfl⟩)
    · have hf2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hf
      have hf' := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.eq_single_coeff_zero_of_mem_degreeZeroSubalgebra (k := k) hf2.2
      have hx : f.coeff 0 ∈ O := (hspec.2.2 hOicIn _).1 (hf' ▸ hf2.1)
      rw [hf']
      exact hC3T _ (hOC _ hx)
    · beta_reduce
      rw [hsq i]
      refine hC3T _ ?_
      refine Fin.cases ?_ (fun p => ?_) i
      · have e : c 0 ^ 2 * (∏ D : Fin r, (l D)⁻¹ ^ (-(wt 0 D))) * cn⁻¹ * cn⁻¹ = 1 := by
          show cn ^ 2 * (∏ D : Fin r, (l D)⁻¹ ^ (-((0 : Fin r → ℤ) D))) * cn⁻¹ * cn⁻¹ = 1
          simp only [Pi.zero_apply, neg_zero, zpow_zero, Finset.prod_const_one, mul_one]
          field_simp
        rw [e]; exact Subalgebra.one_mem _
      · have ha := hJC _ (constant_square_mem_span_mul_of_fractionRing O l ((hca (pr p).1).2 ▸ hmemG (pr p).1))
        have hb := hJC _ (constant_square_mem_span_mul_of_fractionRing O l ((hca (pr p).2).2 ▸ hmemG (pr p).2))
        have e : c p.succ ^ 2 * (∏ D : Fin r, (l D)⁻¹ ^ (-(wt p.succ D))) * cn⁻¹ * cn⁻¹ =
            (ca (pr p).1 ^ 2 * (∏ D, (l D)⁻¹ ^ (-(na (pr p).1 D))) * cn⁻¹) *
            (ca (pr p).2 ^ 2 * (∏ D, (l D)⁻¹ ^ (-(na (pr p).2 D))) * cn⁻¹) := by
          show (ca (pr p).1 * ca (pr p).2) ^ 2 *
            (∏ D : Fin r, (l D)⁻¹ ^ (-((na (pr p).1 + na (pr p).2) D))) * cn⁻¹ * cn⁻¹ = _
          have hp : ∏ D : Fin r, (l D)⁻¹ ^ (-((na (pr p).1 + na (pr p).2) D)) =
              (∏ D, (l D)⁻¹ ^ (-(na (pr p).1 D))) * ∏ D, (l D)⁻¹ ^ (-(na (pr p).2 D)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun D _ => ?_
            rw [Pi.add_apply, neg_add, zpow_add₀ (inv_ne_zero (hl D))]
          rw [hp]; ring
        rw [e]; exact Subalgebra.mul_mem _ ha hb

end

end Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.SquareMembership
