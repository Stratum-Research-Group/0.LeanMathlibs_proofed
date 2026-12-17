import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.IntegralClosureMembership
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MonomialClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.WeightedCentrePolynomials
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.HomogeneousGenerators
universe u

section

open MvPolynomial
open scoped Pointwise

noncomputable section

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.isHomogeneous_mul {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction y) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (x * y) := by
  refine hx.elim fun n hn => hn.elim fun c hc => ?_
  refine hy.elim fun m hm => hm.elim fun c' hc' => ?_
  refine ⟨n + m, c * c', mul_ne_zero hc.1 hc'.1, ?_⟩
  rw [hc.2, hc'.2, ← map_mul, AddMonoidAlgebra.single_mul_single]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.isHomogeneous_monomial (a : Fin r →₀ ℕ) (c : A) (hc : c ≠ 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r (monomial a c)) := by
  refine ⟨fun D => -((a D : ℕ) : ℤ), algebraMap A (FractionRing A) c,
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hc, ?_⟩
  have hg : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r (Multiplicative.ofAdd (fun D => -((a D : ℕ) : ℤ))) = ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ a D := by
    show ∏ D, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ^ (-((a D : ℕ) : ℤ)) = _
    simp only [inv_zpow', neg_neg, zpow_natCast]
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField, IsFractionRing.lift_algebraMap, hg, IsScalarTower.toAlgHom_apply, monomial_eq, map_mul,
    map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp only [map_pow, RingHom.comp_apply]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.exists_homogeneous_generators (P : Submodule A (MvPolynomial (Fin r) A)) (hP : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed P)
    (hfg : (Submodule.mapHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r) P).FG) :
    ∃ s : Finset (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), Submodule.span A (↑s : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = Submodule.mapHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r) P ∧
      ∀ x ∈ s, x ≠ 0 → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x := by
  classical
  have hmap : Submodule.mapHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r) P = Submodule.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r).toLinearMap P := rfl
  rw [hmap] at hfg ⊢
  refine hfg.elim fun t ht => ?_
  have hpre : ∀ x ∈ t, ∃ g ∈ P, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r g = x := fun x hx => by
    have hx' : x ∈ Submodule.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r).toLinearMap P := ht ▸ Submodule.subset_span hx
    exact Submodule.mem_map.1 hx'
  choose! g hgP hgx using hpre
  let mon : MvPolynomial (Fin r) A → Finset (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := fun q =>
    q.support.image fun a => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r (monomial a (q.coeff a))
  refine ⟨t.biUnion fun x => mon (g x), le_antisymm ?_ ?_, ?_⟩
  · refine Submodule.span_le.2 fun y hy => ?_
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    exact Submodule.mem_map_of_mem (hP _ (hgP x hx) a)
  · rw [← ht, Submodule.span_le]
    intro x hx
    have hs := (g x).as_sum
    rw [← hgx x hx, hs, map_sum]
    exact Submodule.sum_mem _ fun a ha =>
      Submodule.subset_span (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨a, ha, rfl⟩⟩)
  · intro y hy hy0
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.isHomogeneous_monomial a _ fun h => hy0 ?_
    rw [h, monomial_zero, map_zero]

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.exists_unit_generators {A K : Type u} [CommRing A] [Field K] [Algebra A K] (𝔞 : Ideal A) (U V : Submodule A K)
    (Pr : K → Prop) (hPr : ∀ x y, Pr x → Pr y → Pr (x * y))
    (s : Finset K) (hs : Submodule.span A (↑s : Set K) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) 𝔞) (hsP : ∀ x ∈ s, x ≠ 0 → Pr x)
    (u0 : Finset K) (hu : Submodule.span A (↑u0 : Set K) = U) (huP : ∀ x ∈ u0, x ≠ 0 → Pr x)
    (v0 : Finset K) (hv : Submodule.span A (↑v0 : Set K) = V) (hvP : ∀ x ∈ v0, x ≠ 0 → Pr x) :
    ∃ (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal 𝔞 * U * V ∧ (∀ i, IsUnit (cc i)) ∧
      (∀ i, ∃ c ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal 𝔞 * U, ∃ c' ∈ V, cc i = c * c') ∧ (∀ i, Pr (cc i)) ∧
      ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K) (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → K),
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts 𝔞 (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) := by
  classical
  let T : Finset (K × K × K) := (s.erase 0) ×ˢ ((u0.erase 0) ×ˢ (v0.erase 0))
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let f : K × K × K → K := fun p => p.1 * p.2.1 * p.2.2
  have hmem : ∀ p ∈ T, p.1 ∈ s.erase 0 ∧ p.2.1 ∈ u0.erase 0 ∧ p.2.2 ∈ v0.erase 0 := fun p hp => by
    simp only [T, Finset.mem_product] at hp
    exact hp
  have hT : ∀ x ∈ s.erase 0, ∀ y ∈ u0.erase 0, ∀ z ∈ v0.erase 0, ((x, y, z) : K × K × K) ∈ T :=
    fun x hx y hy z hz => Finset.mem_product.2 ⟨hx, Finset.mem_product.2 ⟨hy, hz⟩⟩
  have hcc : ∀ q (hq : q ∈ T), f (e.symm (e ⟨q, hq⟩)).1 = f q := fun q hq => by rw [Equiv.symm_apply_apply]
  have hsF : ∀ x ∈ s.erase 0, x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) 𝔞 := fun x hx => by
    rw [← hs]; exact Submodule.subset_span (Finset.mem_of_mem_erase hx)
  have huU : ∀ x ∈ u0.erase 0, x ∈ U := fun x hx => by
    rw [← hu]; exact Submodule.subset_span (Finset.mem_of_mem_erase hx)
  have hvV : ∀ x ∈ v0.erase 0, x ∈ V := fun x hx => by
    rw [← hv]; exact Submodule.subset_span (Finset.mem_of_mem_erase hx)
  refine ⟨Fintype.card T, fun i => f (e.symm i).1, ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun mn nnG mJ JG i => ?_⟩
  · have hr : Set.range (fun i => f (e.symm i).1) =
        ((↑(s.erase 0) : Set K) * (↑(u0.erase 0) : Set K)) * (↑(v0.erase 0) : Set K) := by
      ext x
      rw [Set.mem_range]
      constructor
      · intro ⟨i, hi⟩
        have hm := hmem _ (e.symm i).2
        exact Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨_, hm.1, _, hm.2.1, rfl⟩, _, hm.2.2, hi⟩
      · intro hx
        refine (Set.mem_mul.1 hx).elim fun ab hab => ?_
        refine (Set.mem_mul.1 hab.1).elim fun a ha => ?_
        refine ha.2.elim fun b hb => ?_
        refine hab.2.elim fun c hc => ?_
        refine ⟨e ⟨(a, b, c), hT a ha.1 b hb.1 c hc.1⟩, ?_⟩
        rw [hcc]
        show a * b * c = x
        rw [hb.2]; exact hc.2
    rw [hr, ← Submodule.span_mul_span, ← Submodule.span_mul_span, Finset.coe_erase, Finset.coe_erase,
      Finset.coe_erase, Submodule.span_sdiff_singleton_zero, Submodule.span_sdiff_singleton_zero,
      Submodule.span_sdiff_singleton_zero, hs, hu, hv]
  · have hm := hmem _ (e.symm i).2
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (Finset.ne_of_mem_erase hm.1)
      (Finset.ne_of_mem_erase hm.2.1)) (Finset.ne_of_mem_erase hm.2.2))
  · have hm := hmem _ (e.symm i).2
    exact ⟨_, Submodule.mul_mem_mul (hsF _ hm.1) (huU _ hm.2.1), _, hvV _ hm.2.2, rfl⟩
  · have hm := hmem _ (e.symm i).2
    exact hPr _ _ (hPr _ _ (hsP _ (Finset.mem_of_mem_erase hm.1) (Finset.ne_of_mem_erase hm.1))
      (huP _ (Finset.mem_of_mem_erase hm.2.1) (Finset.ne_of_mem_erase hm.2.1)))
      (hvP _ (Finset.mem_of_mem_erase hm.2.2) (Finset.ne_of_mem_erase hm.2.2))
  · have hm := hmem _ (e.symm i).2
    let X := (⟨Fintype.card T, fun i => f (e.symm i).1, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K).chartAlgebra i
    have h1 : (e.symm i).1.1 ≠ 0 := Finset.ne_of_mem_erase hm.1
    refine (Submodule.mem_map.1 (hsF _ hm.1)).elim fun a ha => ?_
    have hta : algebraMap A K a = (e.symm i).1.1 := ha.2
    have htX : (e.symm i).1.1 ∈ X := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.mem_integralClosureOfBlowupAlgebra_of_mem_adjoin (Algebra.subset_adjoin (Or.inl ⟨a, hta⟩))
    have hdiv : ∀ x ∈ s.erase 0, x ∈ Submodule.span X {(e.symm i).1.1} := by
      intro x hx
      have hq := hT x hx _ hm.2.1 _ hm.2.2
      have hrX : f (x, (e.symm i).1.2.1, (e.symm i).1.2.2) * Ring.inverse (f (e.symm i).1) ∈ X :=
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.mem_integralClosureOfBlowupAlgebra_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨_, ⟨e ⟨_, hq⟩, hcc _ hq⟩, rfl⟩))
      refine Submodule.mem_span_singleton.2 ⟨⟨_, hrX⟩, ?_⟩
      show f (x, (e.symm i).1.2.1, (e.symm i).1.2.2) * Ring.inverse (f (e.symm i).1) * (e.symm i).1.1 = x
      have h2 : (e.symm i).1.2.1 ≠ 0 := Finset.ne_of_mem_erase hm.2.1
      have h3 : (e.symm i).1.2.2 ≠ 0 := Finset.ne_of_mem_erase hm.2.2
      simp only [f]
      rw [Ring.inverse_eq_inv']
      field_simp
    refine ⟨(e.symm i).1.1, htX, isUnit_iff_ne_zero.2 h1, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro z hz
      refine hz.elim fun b hb => ?_
      have hbF : algebraMap A K b ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) 𝔞 := Submodule.mem_map_of_mem hb.1
      rw [← hs, ← Submodule.span_sdiff_singleton_zero, ← Finset.coe_erase] at hbF
      have hle : Submodule.span A (↑(s.erase 0) : Set K) ≤ (Submodule.span X {(e.symm i).1.1}).restrictScalars A :=
        Submodule.span_le.2 fun x hx => hdiv x hx
      rw [← hb.2]
      exact hle hbF
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨a, ha.1, hta⟩

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.HomogeneousGenerators
