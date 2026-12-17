import Foliation.AllRanks.Local.Slicing.HenselizationOfLocalizedPolynomials

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Polynomial

section Cmp

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_henselianSubring_of_isHenselizationAtOrigin {κ : IntermediateField k E} {R : Subalgebra k E} {W : Type} {y : W → R}
    (hR : IsHenselizationAtOrigin κ R y) (V : ValuationSubring E) (hac : IsAlgClosed E) (hRV : ∀ z ∈ R, z ∈ V)
    (hyV : ∀ v, V.valuation ((y v : R) : E) < 1)
    (N : Subalgebra k E) [HenselianLocalRing N] (hκN : ∀ c ∈ κ, c ∈ N) (hNV : ∀ z ∈ N, z ∈ V)
    (yN : W → N) (hyN : ∀ v, (yN v : E) = y v) (hyNm : ∀ v, yN v ∈ maximalIdeal N) : R ≤ N := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hR
  haveI := hac
  haveI : HenselianLocalRing V := Algebra.valuationRingHenselianOfAlgClosed E V
  let fV : κ →+* V :=
    { toFun := fun c => ⟨c, hRV c (hk c c.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  let fN : κ →+* N :=
    { toFun := fun c => ⟨c, hκN c c.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  letI aV : Algebra κ V := fV.toAlgebra
  letI aN : Algebra κ N := fN.toAlgebra
  let bV : W → V := fun v => ⟨y v, hRV _ (y v).2⟩
  have hbV : ∀ v, bV v ∈ maximalIdeal V := fun v => (V.valuation_lt_one_iff _).2 (hyV v)
  obtain ⟨ψV, -, huV⟩ := hUP V bV hbV
  obtain ⟨ψN, hψN, -⟩ := hUP N yN hyNm
  let ι₁ : R →+* V :=
    { toFun := fun z => ⟨z, hRV z z.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  let jN : N →+* V :=
    { toFun := fun z => ⟨z, hNV z z.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  have h1 : ι₁ = ψV := huV ι₁ ⟨fun c h => Subtype.ext rfl, fun v => Subtype.ext rfl⟩
  have h2 : jN.comp ψN = ψV := huV (jN.comp ψN) ⟨fun c h => by
      apply Subtype.ext
      show ((ψN ⟨c, h⟩ : N) : E) = (c : E)
      rw [hψN.1 c h]; rfl,
    fun v => by
      apply Subtype.ext
      show ((ψN (y v) : N) : E) = ((y v : R) : E)
      rw [hψN.2 v, hyN v]⟩
  intro z hz
  have := congrArg (fun f : R →+* V => ((f ⟨z, hz⟩ : V) : E)) (h1.trans h2.symm)
  simp only [ι₁, jN, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, RingHom.comp_apply] at this
  rw [this]
  exact (ψN ⟨z, hz⟩).2

variable [CharZero k] {V : ValuationSubring E} {hac : IsAlgClosed E}
  {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
  {K : IntermediateField k E} {W : Type} {x : W → E}
  {hK1 : ∀ c ∈ K, c ≠ 0 → V.valuation c = 1} {hx : ∀ v, V.valuation (x v) < 1}
  {hind : AlgebraicIndependent K x}

theorem hensLocalPolyAtOrigin_le_of_henselian (N : Subalgebra k E) [HenselianLocalRing N] (hNV : ∀ z ∈ N, z ∈ V)
    (hNdom : ∀ z ∈ N, V.valuation z = 1 → z⁻¹ ∈ N) (hSN : localPolyAtOrigin K x ≤ N) :
    hensLocalPolyAtOrigin V hac htriv hK1 hx hind ≤ N := by
  rintro z ⟨η, hη, hzη⟩
  have hSV : ∀ s ∈ localPolyAtOrigin K x, s ∈ V := localPolyAtOrigin_le_valuationSubring V hK1 hx
  have hηN : η ∈ N := by
    refine mem_of_simpleRoot_near_henselian N hNV hNdom ((minpoly (localPolyAtOrigin K x) η).map (algebraMap (localPolyAtOrigin K x) E))
      ((minpoly.monic hη.1.1).map _) (fun i => ?_) ((Foliation.Curves.LocalToGlobal.isRoot_map_algebraMap_iff_aeval_eq_zero _ η).2 (minpoly.aeval _ η)) ?_ N.zero_mem
      (by rw [sub_zero]; exact hη.2)
    · rw [coeff_map]; exact hSN ((minpoly (localPolyAtOrigin K x) η).coeff i).2
    · rw [derivative_map, eval_map_algebraMap]; exact hη.1.2
  obtain ⟨P, Q, hQ, rfl⟩ := hzη
  have hA := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset N (fun s hs => hSN hs) hηN
  rw [div_eq_mul_inv]
  exact N.mul_mem (hA P) (hNdom _ (hA Q) hQ)

end Cmp

end Foliation.AllRanks.Local.Slicing
