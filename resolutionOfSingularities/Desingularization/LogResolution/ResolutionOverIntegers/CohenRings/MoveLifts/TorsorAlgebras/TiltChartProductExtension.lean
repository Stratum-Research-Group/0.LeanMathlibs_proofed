import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TrivialLiftZeroSection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UniformizerUnitsInChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

namespace TiltDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem coe_tiltUniformizer_eq_prod (CD : TiltChart TD ek) : ((CD.D.πRb : CD.D.Rb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i :=
  (ChartCoordinates.tie_of_mem_charts CD.mem).2.2.2.1

theorem tiltCoord_mem_tiltAffineRing (CD : TiltChart TD ek) (i : Fin TD.r) : TD.tiltCoord i ∈ CD.D.Rb := by
  rw [← (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek CD).1 i]
  exact (CD.xbD _).2

variable {m : ℕ} {CD : Fin m → TiltChart TD ek} {r₀ : ℕ} (C : TiltChartMixedData TD ek CD r₀)

theorem embedding_mem_chartAlgebra (i : C.D.ι) (x : (CD (C.e i)).D.Rb) : C.ib (x : TD.Kb) ∈ C.D.A i := by
  rw [C.hA i]; exact ⟨x, x.2, rfl⟩

def embeddingToChartAlgebra (i : C.D.ι) : (CD (C.e i)).D.Rb →+* C.D.A i where
  toFun x := ⟨C.ib x, embedding_mem_chartAlgebra C i x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem coe_tiltAffineRingToChart (i : C.D.ι) (x : (CD (C.e i)).D.Rb) : ((embeddingToChartAlgebra C i x : C.D.A i) : C.A.K) = C.ib x := rfl

theorem tiltAffineRingToChart_tiltUniformizer (i : C.D.ι) : embeddingToChartAlgebra C i (CD (C.e i)).D.πRb = uniformizerOnChart C.D i := by
  apply Subtype.ext
  rw [coe_tiltAffineRingToChart, coe_tiltUniformizer_eq_prod, uniformizerOnChart, SubmonoidClass.coe_pow, C.r₀_eq]
  show C.ib (∏ a, TD.tiltCoord a ^ TD.α a) = C.D.T ^ r₀
  rw [C.hT, ← map_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [C.hγ, pow_mul']

noncomputable def quotientMapToChart (i : C.D.ι) :
    (CD (C.e i)).D.Rb ⧸ Ideal.span {(CD (C.e i)).D.πRb} →+* C.D.A i ⧸ Ideal.span {uniformizerOnChart C.D i} :=
  Ideal.quotientMap _ (embeddingToChartAlgebra C i) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, tiltAffineRingToChart_tiltUniformizer]
    exact Ideal.subset_span rfl)

noncomputable def sectionModUniformizer (i : C.D.ι) :
    TorsorAlgebra p (CD (C.e i)).zc.C (CD (C.e i)).P.J (CD (C.e i)).P.numUnmatched →+* C.D.A i ⧸ Ideal.span {uniformizerOnChart C.D i} :=
  (quotientMapToChart C i).comp (CD (C.e i)).q

theorem quotientSection_mk (i : C.D.ι) (e : TorsorAlgebra p (CD (C.e i)).zc.C (CD (C.e i)).P.J (CD (C.e i)).P.numUnmatched) (x : (CD (C.e i)).D.Rb)
    (h : (CD (C.e i)).q e = Ideal.Quotient.mk _ x) : sectionModUniformizer C i e = Ideal.Quotient.mk _ (embeddingToChartAlgebra C i x) := by
  rw [sectionModUniformizer, RingHom.comp_apply, h]
  exact Ideal.quotientMap_mk

theorem quotientSection_residueField (i : C.D.ι) (c : kb) :
    sectionModUniformizer C i (residueFieldToTorsorAlgebraOfChart p ek (CD (C.e i)).kap (CD (C.e i)).P.J (CD (C.e i)).P.numUnmatched c) = algebraMap kb _ c := by
  rw [quotientSection_mk C i _ (algebraMap kb _ c) ((CD (C.e i)).q_kb c)]
  exact congrArg _ (Subtype.ext (C.ib.commutes c))

noncomputable def labelEquiv (i : C.D.ι) : Fin C.D.r ≃ ↥(CD (C.e i)).P.J ⊕ Fin (CD (C.e i)).P.numUnmatched :=
  (finCongr C.prod.r_eq).trans (CD (C.e i)).P.componentLabel

theorem coord_mem_chartAlgebra (i : C.D.ι) (a : Fin C.D.r) : C.D.X a ∈ C.D.A i := by
  rw [C.prod.X_eq a, C.hA i]
  exact ⟨_, tiltCoord_mem_tiltAffineRing (CD (C.e i)) _, rfl⟩

end TiltDictionary

namespace TiltDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}
variable {m : ℕ} {CD : Fin m → TiltChart TD ek} {r₀ : ℕ} (C : TiltChartMixedData TD ek CD r₀)

theorem quotientSection_coord (i : C.D.ι) (a : Fin C.D.r) :
    sectionModUniformizer C i (torsorCoord p (CD (C.e i)).zc.C (CD (C.e i)).P.J (labelEquiv C i) a) = Ideal.Quotient.mk _ ⟨C.D.X a, coord_mem_chartAlgebra C i a⟩ := by
  have h := (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (CD (C.e i))).2.1 (Fin.cast C.prod.r_eq a)
  rw [show torsorCoord p (CD (C.e i)).zc.C (CD (C.e i)).P.J (labelEquiv C i) a =
    torsorCoord p (CD (C.e i)).zc.C (CD (C.e i)).P.J (CD (C.e i)).P.componentLabel (Fin.cast C.prod.r_eq a) from rfl, quotientSection_mk C i _ _ h]
  congr 1
  apply Subtype.ext
  rw [coe_tiltAffineRingToChart]
  show _ = C.D.X a
  rw [C.prod.X_eq a]
  congr 1
  exact (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (CD (C.e i))).1 _

theorem theta_mem_chartAlgebra_first (i : C.D.ι) (k : Fin (C.D.CA i).m) : (C.D.CA i).θ k ∈ C.D.A i := by
  have h := C.hθ i ((C.σA i).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [h, C.hA i]
  exact ⟨_, ((CD (C.e i)).xbD _).2, rfl⟩

theorem quotientSection_theta_eq_firstCoords (i : C.D.ι) (l : Fin (CD (C.e i)).zc.n) :
    sectionModUniformizer C i (torsorRadiusCoord p (CD (C.e i)).zc.C (CD (C.e i)).P.J (CD (C.e i)).P.numUnmatched l) =
      Ideal.Quotient.mk _ ⟨(C.D.CA i).θ (C.σA i l), theta_mem_chartAlgebra_first C i _⟩ := by
  have h := (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (CD (C.e i))).2.2.1 l
  rw [quotientSection_mk C i _ _ h]
  congr 1
  apply Subtype.ext
  rw [coe_tiltAffineRingToChart]
  show _ = (C.D.CA i).θ (C.σA i l)
  rw [C.hθ]
  rfl

theorem theta_cast {K : Type u} {r : ℕ} (X Y : MixedCoordinates K r) (h : Y = X) (hm : X.m = Y.m) (k : Fin X.m) :
    Y.θ (Fin.cast hm k) = X.θ k := by
  subst h; rfl

theorem dim_firstCoords_eq_dim_secondCoords (i : C.D.ι) : (C.D.CA i).m = (C.D.CB i).m := by rw [C.hCB i]

def secondRadiusIndexEquiv (i : C.D.ι) : Fin (CD (C.e i)).zc.n ≃ Fin (C.D.CB i).m := (C.σA i).trans (finCongr (dim_firstCoords_eq_dim_secondCoords C i))

theorem theta_mem_chartAlgebra_second (i : C.D.ι) (k : Fin (C.D.CB i).m) : (C.D.CB i).θ k ∈ C.D.A i := by
  obtain ⟨k', rfl⟩ := (finCongr (dim_firstCoords_eq_dim_secondCoords C i)).surjective k
  rw [finCongr_apply, theta_cast _ _ (C.hCB i)]
  exact theta_mem_chartAlgebra_first C i k'

theorem quotientSection_theta_eq_secondCoords (i : C.D.ι) (l : Fin (CD (C.e i)).zc.n) :
    sectionModUniformizer C i (torsorRadiusCoord p (CD (C.e i)).zc.C (CD (C.e i)).P.J (CD (C.e i)).P.numUnmatched l) =
      Ideal.Quotient.mk _ ⟨(C.D.CB i).θ (secondRadiusIndexEquiv C i l), theta_mem_chartAlgebra_second C i _⟩ := by
  rw [quotientSection_theta_eq_firstCoords C i l]
  congr 2
  show (C.D.CA i).θ (C.σA i l) = (C.D.CB i).θ (Fin.cast (dim_firstCoords_eq_dim_secondCoords C i) (C.σA i l))
  rw [theta_cast _ _ (C.hCB i)]

end TiltDictionary

namespace TiltDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}
variable {m : ℕ} {CD : Fin m → TiltChart TD ek} {r₀ : ℕ} (C : TiltChartMixedData TD ek CD r₀)

theorem chartAlgebra_eq_productChart (i : C.D.ι) :
    C.D.A i = productChart C.ib (Fin.elim0 : Fin 0 → C.A.K) (CD (C.e i)).D.Rb (1 : C.A.K) := by
  rw [C.hA i, productChart]
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨y, hy, rfl⟩))
  · rw [Algebra.adjoin_le_iff]
    rintro x ((⟨y, hy, rfl⟩ | ⟨k, _⟩) | hx)
    · exact ⟨y, hy, rfl⟩
    · exact k.elim0
    · rw [Set.mem_singleton_iff, inv_one] at hx
      rw [hx]
      exact one_mem _

noncomputable def productExtension (i : C.D.ι) : ProductExtension (CD (C.e i)) C.A.K where
  ib := C.ib
  N1 := 0
  β := Fin.elim0
  indep := algebraicIndependent_empty_type
  h := 1
  h_ne := one_ne_zero
  h_pol := ⟨1, fun d => by
      rw [MvPolynomial.coeff_one]; split_ifs
      · exact one_mem _
      · exact zero_mem _, by simp, 0, zero_mem _, by simp⟩
  A := C.D.A i
  A_eq := chartAlgebra_eq_productChart C i
  πA := uniformizerOnChart C.D i
  hπA := by rw [← tiltAffineRingToChart_tiltUniformizer]; rfl
  sπ := sectionModUniformizer C i
  hsπ e x hx h := by rw [quotientSection_mk C i e x h]; rfl

theorem extendedChart_subalgebra (i : C.D.ι) : (productExtension C i).A = C.D.A i := rfl
theorem extendedChart_uniformizer (i : C.D.ι) : (productExtension C i).πA = uniformizerOnChart C.D i := rfl
theorem extendedChart_section (i : C.D.ι) : (productExtension C i).sπ = sectionModUniformizer C i := rfl
theorem extendedChart_embedding (i : C.D.ι) : (productExtension C i).ib = C.ib := rfl

end TiltDictionary

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
