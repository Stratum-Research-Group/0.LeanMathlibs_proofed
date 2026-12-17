import Desingularization.FunctorialResolution.NormalizedChartCompatibility.WeightedFittingIdeals
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.NormalizedChartCompatibility

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.ChainConstruction AddMonoidAlgebra

noncomputable section

def castPairHom : ℕ × ℕ →+ ℤ × ℤ := (Nat.castAddMonoidHom ℤ).prodMap (Nat.castAddMonoidHom ℤ)

lemma castPairHom_apply (ν : ℕ × ℕ) : castPairHom ν = ((ν.1 : ℤ), (ν.2 : ℤ)) := rfl

lemma castPairHom_injective : Function.Injective castPairHom := by
  intro a b h
  rw [castPairHom_apply, castPairHom_apply, Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

def toLaurent : Q.bigradedAlgebra →+* AddMonoidAlgebra K (ℤ × ℤ) :=
  (AddMonoidAlgebra.mapDomainRingHom K castPairHom).comp (Q.bigradedAlgebra.val : Q.bigradedAlgebra →ₐ[A] AddMonoidAlgebra K (ℕ × ℕ)).toRingHom

lemma toLaurent_elem {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : toLaurent Q (Q.generator hx) = single (castPairHom ν) x := by
  simp only [toLaurent, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.val_apply, AddMonoidAlgebra.mapDomainRingHom_apply, BigradedData.generator, bigradedMonomial,
    AddMonoidAlgebra.mapDomain_single]

lemma toLaurent_coeff (s : Q.bigradedAlgebra) (ν : ℕ × ℕ) :
    (toLaurent Q s).coeff (castPairHom ν) = (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν := by
  simp only [toLaurent, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.val_apply, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain]
  exact Finsupp.mapDomain_apply_of_injective castPairHom_injective _ _

section

variable {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))

lemma toLaurent_elem_mul : toLaurent Q (Q.generator hc * Q.generator hc') = single (1, 1) (algebraMap A K (c * c')) := by
  rw [map_mul, toLaurent_elem, toLaurent_elem, AddMonoidAlgebra.single_mul_single, map_mul]
  rfl

lemma isUnit_toLaurent_elem_mul (hu : IsUnit (algebraMap A K (c * c'))) : IsUnit (toLaurent Q (Q.generator hc * Q.generator hc')) := by
  rw [toLaurent_elem_mul]
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-(1, 1)) (↑hu.unit⁻¹ : K)) ?_
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, IsUnit.mul_val_inv]
  rfl

def chartToLaurent (hu : IsUnit (algebraMap A K (c * c'))) : Q.Chart hc hc' →+* AddMonoidAlgebra K (ℤ × ℤ) :=
  IsLocalization.Away.lift (Q.generator hc * Q.generator hc') (isUnit_toLaurent_elem_mul Q hc hc' hu)

lemma chartToLaurent_algebraMap (hu : IsUnit (algebraMap A K (c * c'))) (s : Q.bigradedAlgebra) :
    chartToLaurent Q hc hc' hu (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') s) = toLaurent Q s := by
  exact IsLocalization.Away.lift_eq _ _ s

variable {b b' : A} (hb : algebraMap A K b ∈ Q.piece (0 + 1, 0)) (hb' : algebraMap A K b' ∈ Q.piece (0, 0 + 1))

def overlapToLaurent (hu : IsUnit (algebraMap A K (c * c'))) (hub : IsUnit (algebraMap A K (b * b'))) :
    ChartOverlap Q hc hc' hb hb' →+* AddMonoidAlgebra K (ℤ × ℤ) :=
  IsLocalization.Away.lift (g := chartToLaurent Q hb hb' hub) (algebraMap Q.bigradedAlgebra (Q.Chart hb hb') (Q.generator hc * Q.generator hc'))
    (by rw [chartToLaurent_algebraMap]; exact isUnit_toLaurent_elem_mul Q hc hc' hu)

lemma overlapToLaurent_algebraMap (hu : IsUnit (algebraMap A K (c * c'))) (hub : IsUnit (algebraMap A K (b * b'))) (z : Q.Chart hb hb') :
    overlapToLaurent Q hc hc' hb hb' hu hub (algebraMap (Q.Chart hb hb') (ChartOverlap Q hc hc' hb hb') z) = chartToLaurent Q hb hb' hub z := by
  exact IsLocalization.Away.lift_eq _ _ z

lemma overlapToLaurent_toChartOverlap (hu : IsUnit (algebraMap A K (c * c'))) (hub : IsUnit (algebraMap A K (b * b'))) (z : Q.Chart hc hc') :
    overlapToLaurent Q hc hc' hb hb' hu hub (toChartOverlap Q hc hc' hb hb' z) = chartToLaurent Q hc hc' hu z := by
  suffices h : (overlapToLaurent Q hc hc' hb hb' hu hub).comp (toChartOverlap Q hc hc' hb hb') =
      chartToLaurent Q hc hc' hu from RingHom.congr_fun h z
  refine IsLocalization.ringHom_ext (Submonoid.powers (Q.generator hc * Q.generator hc')) ?_
  ext s
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [toChartOverlap_algebraMap, overlapToLaurent_algebraMap, chartToLaurent_algebraMap, chartToLaurent_algebraMap]

end

section

variable [IsLocalization (nonZeroDivisors A) K]

lemma mem_diagonal_iff_integralOver_pow (𝔠 IS : Ideal A) (hQ : IsReesData Q 𝔠 IS) (k : ℕ) (x : K) :
    x ∈ Q.piece (k, k) ↔ IsIntegralOverIdeal ((𝔠 * (𝔠 * IS)) ^ k) x := by
  have h := Set.ext_iff.mp (hQ.2 (k, k)) x
  have hI : (𝔠 * (𝔠 * IS)) ^ k = 𝔠 ^ ((k, k).1 + (k, k).2) * IS ^ (k, k).2 := by
    simp only [mul_pow, pow_add, mul_assoc]
  rw [hI]
  exact h

lemma toFractionRing_algebraMap (f : A) (hf : f ∈ nonZeroDivisors A) (z : K) :
    awayToFraction f hf (algebraMap K (Localization.Away (algebraMap A K f)) z) = z := by
  rw [awayToFraction]
  exact IsLocalization.Away.lift_eq _ _ z

lemma toFractionRing_algebraMap_base (f : A) (hf : f ∈ nonZeroDivisors A) (a : A) :
    awayToFraction f hf (algebraMap A (Localization.Away (algebraMap A K f)) a) = algebraMap A K a := by
  rw [IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K f)), toFractionRing_algebraMap]

lemma toFractionRing_invSelf (f : A) (hf : f ∈ nonZeroDivisors A) :
    awayToFraction f hf (IsLocalization.Away.invSelf (algebraMap A K f)) = Ring.inverse (algebraMap A K f) := by
  have hu : IsUnit (algebraMap A K f) := IsLocalization.map_units K ⟨f, hf⟩
  have h1 := congrArg (awayToFraction f hf)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (algebraMap A K f)) (algebraMap A K f))
  rw [map_mul, map_one, toFractionRing_algebraMap] at h1
  calc awayToFraction f hf (IsLocalization.Away.invSelf (algebraMap A K f))
      = Ring.inverse (algebraMap A K f) * (algebraMap A K f *
          awayToFraction f hf (IsLocalization.Away.invSelf (algebraMap A K f))) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (algebraMap A K f) := by rw [h1, mul_one]

lemma mul_inverse_mem_adjoin_of_mem_span {mc : ℕ} (cc : Fin mc → A) (f : A) {g : A} (hg : g ∈ Ideal.span (Set.range cc)) :
    algebraMap A K g * Ring.inverse (algebraMap A K f) ∈
      Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K f)) '' Set.range (algebraMap A K ∘ cc)) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Algebra.subset_adjoin (Or.inr ⟨algebraMap A K (cc i), ⟨i, rfl⟩, rfl⟩)
  | zero => rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
  | add y z _ _ hy hz => rw [map_add, add_mul]; exact Subalgebra.add_mem _ hy hz
  | smul a y _ hy =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) hy

lemma mem_blowupChartAlgebra_of_mem_adjoin {mc : ℕ} (cc : Fin mc → A) (f : A) {z : K}
    (hz : z ∈ Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K f)) '' Set.range (algebraMap A K ∘ cc))) :
    z ∈ centerChart (K := K) cc f := by
  rw [centerChart, normalizedBlowupSubalgebra, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨z, hz⟩ : Algebra.adjoin A _))

lemma toFractionRing_mem_blowupChartAlgebra {mc : ℕ} (cc : Fin mc → A) (f : A) (hf : f ∈ nonZeroDivisors A)
    (y : Localization.Away (algebraMap A K f)) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (Ideal.span (Set.range cc)) f) :
    awayToFraction f hf y ∈ centerChart (K := K) cc f := by
  have hmem : ∀ b ∈ Algebra.adjoin A {x : Localization.Away (algebraMap A K f) | ∃ g ∈ Ideal.span (Set.range cc),
      x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)},
      awayToFraction (K := K) f hf b ∈ Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K f)) '' Set.range (algebraMap A K ∘ cc)) := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [map_mul, toFractionRing_algebraMap_base, toFractionRing_invSelf]
      exact mul_inverse_mem_adjoin_of_mem_span cc f hg
    | algebraMap a =>
      rw [toFractionRing_algebraMap_base]
      exact Subalgebra.algebraMap_mem _ a
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart,
    Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hy
  rw [centerChart, normalizedBlowupSubalgebra, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((awayToFraction (K := K) f hf).comp
      (algebraMap (Algebra.adjoin A {x : Localization.Away (algebraMap A K f) | ∃ g ∈ Ideal.span (Set.range cc),
        x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)})
        (Localization.Away (algebraMap A K f))))
      (Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K f)) '' Set.range (algebraMap A K ∘ cc))) (fun b => hmem _ b.2))
    (awayToFraction (K := K) f hf) (RingHom.ext fun _ => rfl) hy

lemma mul_inverse_pow_mem_blowupChartAlgebra (𝔠 IS : Ideal A) (hQ : IsReesData Q 𝔠 IS) {mc : ℕ} (cc : Fin mc → A)
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (f : A) (hf : f ∈ nonZeroDivisors A)
    (hf𝔟 : f ∈ 𝔠 * (𝔠 * IS)) (n : ℕ) {x : K} (hx : x ∈ Q.piece (n, n)) :
    x * Ring.inverse (algebraMap A K f) ^ n ∈ centerChart (K := K) cc f := by
  have hJ : IsIntegralOverIdeal ((𝔠 * (𝔠 * IS)) ^ n) x := (mem_diagonal_iff_integralOver_pow Q 𝔠 IS hQ n x).mp hx
  have hy : algebraMap K (Localization.Away (algebraMap A K f)) x * IsLocalization.Away.invSelf (algebraMap A K f) ^ n ∈
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K)
        (Ideal.span (Set.range cc)) f := by
    rw [hspan, mem_normalizedBlowupChart_iff' _ f hf𝔟]
    exact ⟨n, x, hJ, rfl⟩
  have h := toFractionRing_mem_blowupChartAlgebra cc f hf _ hy
  rwa [map_mul, map_pow, toFractionRing_algebraMap, toFractionRing_invSelf] at h

end

end

end Desingularization.FunctorialResolution.NormalizedChartCompatibility
