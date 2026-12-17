import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ComponentHoms
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.SecondGeneratorComponents
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

section

variable {K : Type u} [Field K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.component_mem_span_of_isHomogeneous {k : Type u} [Field k] [Algebra k K] {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {H : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hh : h ∈ H) {m : Fin r → ℤ} (hm : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree h m) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n h ∈ Submodule.span R H := by
  have hsm : h = single m (h.coeff m) := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff h m).1 hm
  by_cases e : n = m
  · subst e
    rw [hsm, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_single_self, ← hsm]
    exact Submodule.subset_span hh
  · rw [hsm, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_single_of_ne e]
    exact Submodule.zero_mem _

end

section

variable {B L : Type u} [CommRing B] [Field L] [Algebra B L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.mul_mem_span_range_mul {R : Subalgebra B L} {ι : Type*} (g : ι → L) (c : L) {z : L}
    (hz : z ∈ Submodule.span R (Set.range g)) : c * z ∈ Submodule.span R (Set.range fun l => c * g l) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl⟩ := hy
    exact Submodule.subset_span ⟨l, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul a y _ hy =>
    have e : c * (a • y) = a • (c * y) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    exact Submodule.smul_mem _ _ hy

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.laurentToMonomialFractionField_ne_zero {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hx : x ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ≠ 0 :=
  fun h => hx (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective (h.trans (map_zero _).symm))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.eq_single_of_quotient_monomials {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {n m : Fin r → ℤ} {c g : FractionRing A} (hg : g ≠ 0)
    (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n c) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single m g))⁻¹) : y = single (n - m) (c * g⁻¹) := by
  apply _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective
  rw [hy, mul_inv_eq_iff_eq_mul₀ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.laurentToMonomialFractionField_ne_zero (single_ne_zero.2 hg)), ← map_mul, single_mul_single,
    sub_add_cancel, inv_mul_cancel_right₀ hg]

end

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_secondGeneratorSet {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hC : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C) (hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i)
    (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hY : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra Y) (hYc : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn Y)
    (hB : ∀ a : A, (AddMonoidAlgebra.single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y)
    (G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (a : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ≠ 0)
    (hGh : ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree G m) (ha : ∀ i, a i ∈ Y)
    (hy : ∀ i, ∃ y ∈ Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹)
    (hsum : ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹) = 1) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y := by
  classical
  intro x hx n
  choose y hyY hye using hy
  have hm := hGh
  refine hm.elim fun m hmG => ?_
  have hG : G = single m (G.coeff m) := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff G m).1 hmG
  have hg0 : G.coeff m ≠ 0 := fun h0 => hG0 (by rw [hG, h0, single_zero, map_zero])
  have hcc0 : ∀ i, C.chartGenerator i ≠ 0 := fun i => by
    have h := hC.1 i
    refine h.elim fun d hd => hd.elim fun c hc => ?_
    rw [hc.2]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.laurentToMonomialFractionField_ne_zero (single_ne_zero.2 hc.1)
  have hy0 : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y i) ≠ 0 := fun i => by
    rw [hye i]; exact mul_ne_zero (hcc0 i) (inv_ne_zero hG0)
  have hyhom : ∀ i, ∃ d c, y i = single d c := fun i => by
    have h := hC.1 i
    refine h.elim fun d hd => hd.elim fun c hc => ⟨d - m, c * (G.coeff m)⁻¹, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.eq_single_of_quotient_monomials hg0 ?_⟩
    rw [hye i, hc.2, ← hG]
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB with hRdef
  have hyR : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y i) ∈ R := fun i => ⟨y i, hyY i, rfl⟩
  refine ⟨hY _ hx.1 n, fun j => ?_⟩
  set U := Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ (C.chartAlgebra j : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) with hUdef
  have hXj : ∀ z ∈ C.chartAlgebra j, z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j)) := by
    intro z hz
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_integralClosureOfBlowupAlgebra_le (A := A) C.chartGenerator j (RingHom.id _) R (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_imageSubalgebra_of_isIntegral Y hB hYc) (hyR j) (hy0 j)
      (fun b => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ (R.algebraMap_mem b)) (fun i => ?_) z hz
    have e1 : C.chartGenerator i * (C.chartGenerator j)⁻¹ = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y i) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j))⁻¹ := by
      rw [hye i, hye j, mul_inv, inv_inv,
        show C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹ * ((C.chartGenerator j)⁻¹ * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G) =
          C.chartGenerator i * (C.chartGenerator j)⁻¹ * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹ * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G) by ring, inv_mul_cancel₀ hG0, mul_one]
    show C.chartGenerator i * (C.chartGenerator j)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j))
    rw [e1]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ (hyR i))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv R _)
  have hUle : U ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j)) :=
    Algebra.adjoin_le (Set.union_subset (fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ hz)
      (fun z hz => hXj z hz))
  have hN : ∃ N : ℕ, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ N * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ Submodule.span R (Set.range (C.centerGenerator j)) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse (hyR j) (hy0 j) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le hUle (hx.2 j))
  have hM : ∃ M : ℕ, ∀ l, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ M * C.centerGenerator j l ∈ R := by
    have h1 : ∀ l, ∃ w ∈ R, ∃ q : ℕ, C.centerGenerator j l = w * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j))⁻¹ ^ q := fun l =>
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff (hyR j) (hy0 j)).1 (hXj _ (hnnX j l))
    choose w hw q hq using h1
    refine ⟨∑ l, q l, fun l => ?_⟩
    have hle : q l ≤ ∑ l, q l := Finset.single_le_sum (fun l' _ => Nat.zero_le (q l')) (Finset.mem_univ l)
    have e1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ (∑ l, q l) * C.centerGenerator j l = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ (∑ l, q l - q l) * w l := by
      rw [hq l, inv_pow]
      calc _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ (∑ l, q l) * (w l * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ q l)⁻¹)
          = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ (∑ l, q l - q l) * w l * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ q l * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ q l)⁻¹) := by
            rw [← Nat.sub_add_cancel hle, pow_add, Nat.add_sub_cancel]; ring
        _ = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ (∑ l, q l - q l) * w l := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ (hy0 j)), mul_one]
    rw [e1]
    exact R.mul_mem (R.pow_mem (hyR j) _) (hw l)
  refine hN.elim fun N hN => hM.elim fun M hM => ?_
  choose h hhY hhe using fun l => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_imageSubalgebra.1 (hM l))
  have hrange : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' Set.range h = Set.range (fun l => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ M * C.centerGenerator j l) := by
    rw [← Set.range_comp]; exact congrArg Set.range (funext hhe)
  have h2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ (N + M) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ Submodule.span R (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' Set.range h) := by
    rw [hrange, pow_add, mul_comm (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ^ N), mul_assoc]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.mul_mem_span_range_mul _ _ hN
  have h3 : y j ^ (N + M) * x ∈ Submodule.span Y (Set.range h) := by
    apply _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_laurentToMonomialFractionField_mem Y hB
    rw [map_mul, map_pow]; exact h2
  refine (hyhom j).elim fun d hd => hd.elim fun c hdc => ?_
  have hhom : ∀ l, ∃ q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (h l) q := fun l => by
    have h0 := hC.2.1 j l
    refine h0.elim fun d' hd' => hd'.elim fun c' hc' => ⟨M • d + d', ?_⟩
    have e1 : h l = single (M • d + d') (c ^ M * c') := by
      apply _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective
      rw [hhe l, hc'.2, hdc, ← map_pow, ← map_mul, single_pow, single_mul_single]
    rw [e1]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _
  have hH : ∀ z ∈ Set.range h, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n z ∈ Submodule.span Y (Set.range h) := by
    intro z hz n'
    refine hz.elim fun l hl => ?_
    refine (hhom l).elim fun q hq => ?_
    rw [← hl]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.component_mem_span_of_isHomogeneous (R := Y) (Set.mem_range_self l) hq n'
  have hyp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (y j ^ (N + M)) ((N + M) • d) := by
    rw [hdc, single_pow]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _
  have h4 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_span hY hH _ h3 (n + (N + M) • d)
  rw [mul_comm (y j ^ (N + M)) x, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous _ _ hyp, add_sub_cancel_right] at h4
  have h5 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image Y U (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)) (Set.range h) _ h4
  rw [hrange] at h5
  have hyU : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j) ∈ U := Algebra.subset_adjoin (Or.inl ⟨y j, hyY j, rfl⟩)
  have h6 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x * y j ^ (N + M)) ∈ Submodule.span U (Set.range (C.centerGenerator j)) := by
    refine (Submodule.span_le.2 ?_) h5
    rintro _ ⟨l, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (U.pow_mem hyU _) (Submodule.subset_span ⟨l, rfl⟩)
  have hccX : ∀ i, C.chartGenerator i * (C.chartGenerator j)⁻¹ ∈ C.chartAlgebra j := fun i => by
    have hmem : C.chartGenerator i * (C.chartGenerator j)⁻¹ ∈ Algebra.adjoin A (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        (fun n => n * Ring.inverse (C.chartGenerator j)) '' Set.range C.chartGenerator) :=
      Algebra.subset_adjoin (Or.inr ⟨C.chartGenerator i, ⟨i, rfl⟩, by rw [Ring.inverse_eq_inv']⟩)
    exact (isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin A (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        (fun n => n * Ring.inverse (C.chartGenerator j)) '' Set.range C.chartGenerator))) : IsIntegral _ (C.chartGenerator i * (C.chartGenerator j)⁻¹))
  have hinv : (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j))⁻¹ = ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (C.chartGenerator i * (C.chartGenerator j)⁻¹) := by
    have e1 : ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (C.chartGenerator i * (C.chartGenerator j)⁻¹) =
        (∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹)) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G * (C.chartGenerator j)⁻¹) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G * (C.chartGenerator j)⁻¹) =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (C.chartGenerator i * (C.chartGenerator j)⁻¹) * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹ * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G) by ring, inv_mul_cancel₀ hG0, mul_one]
    rw [e1, hsum, one_mul, hye j, mul_inv, inv_inv, mul_comm]
  have hinvU : (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j))⁻¹ ∈ U := by
    rw [hinv]
    exact U.sum_mem fun i _ => U.mul_mem (Algebra.subset_adjoin (Or.inl ⟨a i, ha i, rfl⟩))
      (Algebra.subset_adjoin (Or.inr (hccX i)))
  have e7 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x) =
      ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (y j))⁻¹) ^ (N + M) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x * y j ^ (N + M)) := by
    rw [map_mul, map_pow, ← mul_assoc, mul_comm _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x)), mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (hy0 j), one_pow, mul_one]
  show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x) ∈ Submodule.span U (Set.range (C.centerGenerator j))
  rw [e7]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (U.pow_mem hinvU _) h6

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.SecondGeneratorComponents
