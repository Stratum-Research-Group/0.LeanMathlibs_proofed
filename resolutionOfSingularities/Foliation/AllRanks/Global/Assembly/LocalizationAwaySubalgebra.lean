import Foliation.AllRanks.Global.Assembly.ZeroLocusGlueProof
import Foliation.Curves.GaloisCharts.AwayLocalizationFunctionField
import Foliation.Curves.GaloisCharts.SmoothChartOverLcLocus
import Foliation.Curves.GaloisCharts.NormalModelChartsValuation

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem awaySubalgebra_mono {T C : Subalgebra k L} (h : T ≤ C) (x : L) :
    Curves.GaloisCharts.awaySubalgebra k T x ≤ Curves.GaloisCharts.awaySubalgebra k C x :=
  Algebra.adjoin_mono (Set.insert_subset_insert h)

theorem awaySubalgebra_mul (S : Subalgebra k L) {a g : L} (ha : a ∈ S) (hg : g ∈ S) (ha0 : a ≠ 0) (hg0 : g ≠ 0) :
    Curves.GaloisCharts.awaySubalgebra k S (a * g) = Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k S g) a := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (rfl | hx)
    · rw [mul_inv]
      exact mul_mem (Curves.GaloisCharts.inv_mem_awaySubalgebra k _ a)
        (Curves.GaloisCharts.le_awaySubalgebra k _ a (Curves.GaloisCharts.inv_mem_awaySubalgebra k S g))
    · exact Curves.GaloisCharts.le_awaySubalgebra k _ a (Curves.GaloisCharts.le_awaySubalgebra k S g hx)
  · have hle : Curves.GaloisCharts.awaySubalgebra k S g ≤ Curves.GaloisCharts.awaySubalgebra k S (a * g) := by
      apply Algebra.adjoin_le
      rintro y (rfl | hy)
      · have e : g⁻¹ = a * (a * g)⁻¹ := by field_simp
        rw [e]
        exact mul_mem (Curves.GaloisCharts.le_awaySubalgebra k S _ ha) (Curves.GaloisCharts.inv_mem_awaySubalgebra k S _)
      · exact Curves.GaloisCharts.le_awaySubalgebra k S _ hy
    apply Algebra.adjoin_le
    rintro x (rfl | hx)
    · have e : a⁻¹ = g * (a * g)⁻¹ := by field_simp
      rw [e]
      exact mul_mem (Curves.GaloisCharts.le_awaySubalgebra k S _ hg) (Curves.GaloisCharts.inv_mem_awaySubalgebra k S _)
    · exact hle hx

theorem awaySubalgebra_mono' {T C : Subalgebra k L} (h : T ≤ C) {x y : L} (hxy : x = y) :
    Curves.GaloisCharts.awaySubalgebra k T x ≤ Curves.GaloisCharts.awaySubalgebra k C y :=
  hxy ▸ awaySubalgebra_mono h x

theorem etale_awaySubalgebra_incl {T C : Subalgebra k L} (hTC : T ≤ C) (g : T) (hg : (g : L) ≠ 0)
    (het : (Localization.awayMap (Subalgebra.inclusion hTC).toRingHom g).Etale) :
    (Subalgebra.inclusion (awaySubalgebra_mono' hTC (x := (g : L))
      (y := (((Subalgebra.inclusion hTC).toRingHom g : C) : L)) rfl)).toRingHom.Etale := by
  letI : Algebra T (Curves.GaloisCharts.awaySubalgebra k T (g : L)) := Curves.GaloisCharts.algebraAwaySub k T g
  haveI : IsLocalization.Away g (Curves.GaloisCharts.awaySubalgebra k T (g : L)) := Curves.GaloisCharts.isLocalization_awaySubalgebra k T g hg
  letI : Algebra C (Curves.GaloisCharts.awaySubalgebra k C (((Subalgebra.inclusion hTC).toRingHom g : C) : L)) :=
    Curves.GaloisCharts.algebraAwaySub k C ((Subalgebra.inclusion hTC).toRingHom g)
  haveI : IsLocalization.Away ((Subalgebra.inclusion hTC).toRingHom g)
      (Curves.GaloisCharts.awaySubalgebra k C (((Subalgebra.inclusion hTC).toRingHom g : C) : L)) :=
    Curves.GaloisCharts.isLocalization_awaySubalgebra k C ((Subalgebra.inclusion hTC).toRingHom g) hg
  let e0 : Localization.Away g ≃ₐ[T] Curves.GaloisCharts.awaySubalgebra k T (g : L) :=
    IsLocalization.algEquiv (Submonoid.powers g) _ _
  let e : Localization.Away ((Subalgebra.inclusion hTC).toRingHom g) ≃ₐ[C]
      Curves.GaloisCharts.awaySubalgebra k C (((Subalgebra.inclusion hTC).toRingHom g : C) : L) :=
    IsLocalization.algEquiv (Submonoid.powers ((Subalgebra.inclusion hTC).toRingHom g)) _ _
  have hcomp : (e.toRingHom).comp (Localization.awayMap (Subalgebra.inclusion hTC).toRingHom g) =
      (Subalgebra.inclusion (awaySubalgebra_mono' hTC (x := (g : L))
        (y := (((Subalgebra.inclusion hTC).toRingHom g : C) : L)) rfl)).toRingHom.comp e0.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext x
    simp only [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rfl
  have heq : (Subalgebra.inclusion (awaySubalgebra_mono' hTC (x := (g : L))
      (y := (((Subalgebra.inclusion hTC).toRingHom g : C) : L)) rfl)).toRingHom =
      (e.toRingHom.comp (Localization.awayMap (Subalgebra.inclusion hTC).toRingHom g)).comp
        e0.symm.toRingHom := by
    rw [hcomp]
    ext y
    exact congrArg (fun z => ((Subalgebra.inclusion (awaySubalgebra_mono' hTC (x := (g : L))
        (y := (((Subalgebra.inclusion hTC).toRingHom g : C) : L)) rfl)) z : L)) (e0.apply_symm_apply y).symm
  rw [heq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e0.symm.bijective)
    (RingHom.Etale.stableUnderComposition _ _ het (RingHom.Etale.of_bijective e.bijective))

theorem etale_awaySubalgebra_incl' {T C : Subalgebra k L} (hTC : T ≤ C) (g : T) (gC : C)
    (hgC : (Subalgebra.inclusion hTC).toRingHom g = gC) (hxy : (g : L) = (gC : L)) (hg : (g : L) ≠ 0)
    (het : (Localization.awayMap (Subalgebra.inclusion hTC).toRingHom g).Etale) :
    (Subalgebra.inclusion (awaySubalgebra_mono' hTC hxy)).toRingHom.Etale := by
  subst hgC
  exact etale_awaySubalgebra_incl hTC g hg het

theorem etale_le_awaySubalgebra (S : Subalgebra k L) {a : L} (ha : a ∈ S) (ha0 : a ≠ 0) :
    (Subalgebra.inclusion (Curves.GaloisCharts.le_awaySubalgebra k S a)).toRingHom.Etale := by
  letI := Curves.GaloisCharts.algebraAwaySub k S ⟨a, ha⟩
  haveI := Curves.GaloisCharts.isLocalization_awaySubalgebra k S ⟨a, ha⟩ ha0
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (⟨a, ha⟩ : S))

end

theorem awaySubalgebra_map {k K E : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    (φ : K →ₐ[k] E) (A : Subalgebra k K) (a : K) :
    (Curves.GaloisCharts.awaySubalgebra k A a).map φ = Curves.GaloisCharts.awaySubalgebra k (A.map φ) (φ a) := by
  unfold Curves.GaloisCharts.awaySubalgebra
  rw [AlgHom.map_adjoin, Set.image_insert_eq, map_inv₀, Subalgebra.coe_map]

end Foliation.AllRanks.Global.Assembly
