import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ProductCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

section
variable {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY]

theorem mixedCoordinates_mk_cast {r : ℕ} (Q : MixedCoordinates KY r → Prop) {m m' e e' : ℕ} (h1 : m = m') (h2 : e = e') (X : Fin r → KY)
    (θ : Fin m → KY) (ω : Fin e → KY) (h : Q ⟨m, e, X, θ, ω⟩) :
    Q ⟨m', e', X, fun i => θ (Fin.cast h1.symm i), fun j => ω (Fin.cast h2.symm j)⟩ := by
  subst h1
  subst h2
  simpa using h

theorem pow_mem_component {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY j) {w : Fin j → ℤ} {x : KY} (hx : x ∈ G.pc w) (n : ℕ) :
    x ^ n ∈ G.pc (n • w) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ ih hx

theorem prod_pow_mem_component {j N1 : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY j) (β : Fin N1 → KY) (wβ : Fin N1 → Fin j → ℤ)
    (hβ : ∀ b, β b ∈ G.pc (wβ b)) (d : Fin N1 →₀ ℕ) (s : Finset (Fin N1)) :
    ∏ b ∈ s, β b ^ d b ∈ G.pc (∑ b ∈ s, d b • wβ b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (pow_mem_component G (hβ a) _) ih

theorem aeval_map_mem_component {j N1 : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY j) {Rb : Type u} [CommRing Rb] (f : Rb →+* KY)
    (β : Fin N1 → KY) (wβ : Fin N1 → Fin j → ℤ) (hβ : ∀ b, β b ∈ G.pc (wβ b)) (w : Fin j → ℤ)
    (P : MvPolynomial (Fin N1) Rb)
    (hP : ∀ d ∈ P.support, ∃ w', f (P.coeff d) ∈ G.pc w' ∧ w' + ∑ b, d b • wβ b = w) :
    MvPolynomial.aeval β (MvPolynomial.map f P) ∈ G.pc w := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨w', hw', hsum⟩ := hP d hd
  have := G.mul _ _ _ _ hw' (prod_pow_mem_component G β wβ hβ d Finset.univ)
  rw [hsum] at this
  simpa using this

end

section
variable {kb Kb KY : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY]

theorem aeval_map_ne_zero_of_algebraicIndependent {N1 : ℕ} (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) (Rb : Subalgebra kb Kb)
    (hind : AlgebraicIndependent ib.fieldRange β) (P : MvPolynomial (Fin N1) Rb) (hP : P ≠ 0) :
    MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) P) ≠ 0 := by
  let g : Rb →+* ib.fieldRange :=
    { toFun := fun x => ⟨ib (x : Kb), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hg : Function.Injective g := by
    intro x y hxy
    have h1 : ib (x : Kb) = ib (y : Kb) := congrArg Subtype.val hxy
    exact Subtype.ext (ib.toRingHom.injective h1)
  have hmap : MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) P =
      MvPolynomial.map (algebraMap ib.fieldRange KY) (MvPolynomial.map g P) := by
    rw [MvPolynomial.map_map]
    rfl
  rw [hmap, MvPolynomial.aeval_map_algebraMap]
  intro h0
  have h1 : MvPolynomial.map g P = 0 := (injective_iff_map_eq_zero _).1 hind _ h0
  exact hP (MvPolynomial.map_injective g hg (by rw [h1, map_zero]))

theorem aeval_map_mem_adjoin {N1 : ℕ} (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY) (Rb : Subalgebra kb Kb)
    (P : MvPolynomial (Fin N1) Rb) :
    MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) P) ∈
      Algebra.adjoin kb ((ib '' (Rb : Set Kb)) ∪ Set.range β) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq']
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun b _ =>
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self b))) _)
  apply Algebra.subset_adjoin
  apply Set.mem_union_left
  exact ⟨_, (MvPolynomial.coeff d P).2, by simp⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnit_torsorVar {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) (v : ↥J ⊕ Fin r') :
    IsUnit (torsorVar p C J r' v) := by
  classical
  have hd : IsUnit (algebraMap _ (TorsorAlgebra p C J r') (torsorDenominator p C J r')) := IsLocalization.Away.algebraMap_isUnit _
  refine isUnit_of_dvd_unit (map_dvd (algebraMap _ (TorsorAlgebra p C J r')) ?_) hd
  rcases v with i | e
  · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _

variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem tiltDenominator_mem_tiltAffineRing (CD : TiltChart TD ek) : (CD.hb : TD.Kb) ∈ CD.D.Rb := by
  rw [CD.hRb]
  exact Algebra.subset_adjoin (Set.mem_union_left _ CD.hb.2)

theorem isUnit_of_coe_eq_tiltDenominator (CD : TiltChart TD ek) (y : CD.D.Rb) (hy : (y : TD.Kb) = CD.hb) : IsUnit y := by
  have hi : (CD.hb : TD.Kb)⁻¹ ∈ CD.D.Rb := by
    rw [CD.hRb]
    exact Algebra.subset_adjoin (Set.mem_union_right _ rfl)
  exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : CD.D.Rb)) (Subtype.ext (by simp [hy, CD.hb_ne]))

theorem coe_tiltUniformizer_eq_prod_pow (CD : TiltChart TD ek) : (CD.D.πRb : TD.Kb) = ∏ k, TD.tiltCoord k ^ TD.α k :=
  (ChartCoordinates.tie_of_mem_charts CD.mem).2.2.2.1

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem coord_mem_tiltAffineRing (CD : TiltChart TD ek) (hX : ∀ a, CD.tiltCoord a = TD.tiltCoord a) (k : Fin TD.r) : TD.tiltCoord k ∈ CD.D.Rb := by
  rw [← hX k]
  exact (CD.xbD _).2

theorem tiltUniformizer_eq_prod_tiltCoord_pow (CD : TiltChart TD ek) (hX : ∀ a, CD.tiltCoord a = TD.tiltCoord a) :
    CD.D.πRb = ∏ k, (⟨TD.tiltCoord k, coord_mem_tiltAffineRing CD hX k⟩ : CD.D.Rb) ^ TD.α k := by
  apply Subtype.ext
  change _ = CD.D.Rb.val _
  rw [coe_tiltUniformizer_eq_prod_pow CD, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow]; rfl

theorem isUnit_coord_of_not_mem (CD : TiltChart TD ek) (hX : ∀ a, CD.tiltCoord a = TD.tiltCoord a) (k : Fin TD.r) (hk : k ∉ CD.P.I) :
    IsUnit (⟨TD.tiltCoord k, coord_mem_tiltAffineRing CD hX k⟩ : CD.D.Rb) := by
  classical
  set xk : Fin TD.r → CD.D.Rb := fun k => ⟨TD.tiltCoord k, coord_mem_tiltAffineRing CD hX k⟩ with hxk
  have hq := CD.q_X k hk (xk k) rfl
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) (xk k)) := hq ▸ (isUnit_torsorVar _ _ _ _).map CD.q
  obtain ⟨y', hy'⟩ := hu.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have hm : xk k * y - 1 ∈ Ideal.span {CD.D.πRb} := Ideal.Quotient.eq.1 (by rw [map_mul, hy', map_one])
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hm
  obtain ⟨-, -, -, -, -, hα, -⟩ := TD.clauses
  obtain ⟨u, ht⟩ : ∃ t, TD.α k = t + 1 := ⟨TD.α k - 1, by have := hα k; omega⟩
  have hw : CD.D.πRb = xk k * (xk k ^ u * ∏ k' ∈ Finset.univ.erase k, xk k' ^ TD.α k') := by
    rw [tiltUniformizer_eq_prod_tiltCoord_pow CD hX, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ht, pow_succ']
    ring
  refine IsUnit.of_mul_eq_one (b := y - z * (xk k ^ u * ∏ k' ∈ Finset.univ.erase k, xk k' ^ TD.α k')) ?_
  calc xk k * (y - z * (xk k ^ u * ∏ k' ∈ Finset.univ.erase k, xk k' ^ TD.α k'))
      = xk k * y - z * CD.D.πRb := by rw [hw]; ring
    _ = 1 := by rw [hz]; ring

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ProductCoordinates
