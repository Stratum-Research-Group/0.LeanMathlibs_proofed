import Foliation.AllRanks.Local.TowerCharts.InvariantRingEssEtale
import Foliation.Curves.LocalToGlobal.RegularityDescentEssEtale
namespace Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure end Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts Algebra

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} {O₁ : Subalgebra k E}
variable [CharZero k] (h : IsLocalizedIntegralClosure n ρ D C O₁)
include h

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.sn_le_R : C.Sn ≤ C.R := (IsLocalizedIntegralClosure.sn_le_S h).trans S_le_R

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.localIndEtale_Sn_R :
    @LocalIndEtale C.Sn C.R _ _ (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_R h)).toRingHom.toAlgebra := by
  obtain ⟨hSR, hTB⟩ := h.concl2.2.2.2.1
  letI iAT : Algebra C.Sn C.S := (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h)).toRingHom.toAlgebra
  letI iTB : Algebra C.S C.R := (Subalgebra.inclusion hSR).toRingHom.toAlgebra
  letI iAB : Algebra C.Sn C.R := (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_R h)).toRingHom.toAlgebra
  have hST : @IsScalarTower C.Sn C.S C.R iAT.toSMul iTB.toSMul iAB.toSMul :=
    @IsScalarTower.of_algebraMap_eq C.Sn C.S C.R _ _ _ iAT iTB iAB (fun z => Subtype.ext (by
      show ((Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_R h) z : C.R) : E) =
        ((Subalgebra.inclusion hSR (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h) z) : C.R) : E)
      rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion, Subalgebra.coe_inclusion]))
  have hloc : IsLocalHom (algebraMap C.Sn C.R) := by
    letI := IsLocalizedIntegralClosure.isLocalRing_R h
    refine ⟨fun z hz => (IsLocalizedIntegralClosure.isUnit_Sn_iff h z).2 ?_⟩
    have hzR : (z : E) ∈ C.R := IsLocalizedIntegralClosure.sn_le_R h z.2
    have e1 : (algebraMap C.Sn C.R z) = ⟨(z : E), hzR⟩ := Subtype.ext (Subalgebra.coe_inclusion _ _)
    rw [e1] at hz
    exact (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h hzR).not.2 (not_not.2 hz)
  exact @Slicing.localIndEtale_essentiallyEtale_trans_of_isLocalHom_total C.Sn C.S C.R _ _ _ iAT iTB iAB hST (IsLocalizedIntegralClosure.essentiallyEtale_Sn_S h) hTB hloc

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isRegularLocalRing_Sn : IsRegularLocalRing C.Sn := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  haveI := IsLocalizedIntegralClosure.isLocalRing_Sn h
  haveI := IsLocalizedIntegralClosure.isNoetherianRing_Sn h
  letI iAB : Algebra C.Sn C.R := (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_R h)).toRingHom.toAlgebra
  have hL := IsLocalizedIntegralClosure.localIndEtale_Sn_R h
  haveI : IsLocalHom (algebraMap C.Sn C.R) := hL.1
  haveI : Module.FaithfullyFlat C.Sn C.R := Slicing.faithfullyFlat_of_localIndEtale hL
  have hm := Slicing.map_maximalIdeal_of_localIndEtale hL
  haveI : IsRegularLocalRing C.R := isRegularLocalRing_R (IsLocalizedIntegralClosure.isHenselizationAtOrigin h)
  exact Curves.LocalToGlobal.regularOfFlatLocalUnramified C.Sn C.R hm inferInstance

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.kummerRoots_mem_Sn (i : Fin (C.r + D.numBoundary)) : C.kummerRoots i ∈ C.Sn := by
  refine mem_Sn.2 ⟨?_, kummerRoots_mem_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) i, kummerRoots_mem_kummerFieldOverK i⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [kummerRoots_castAdd]; exact (C.monomialParam j).2
  · rw [kummerRoots_natAdd]; exact (C.boundaryParam j).2

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.kummerRoots_mem_maximalIdealSet (i : Fin (C.r + D.numBoundary)) : C.kummerRoots i ∈ C.maximalIdealSet := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  obtain ⟨-, _, hy, -, -⟩ := IsLocalizedIntegralClosure.isHenselizationAtOrigin h
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [kummerRoots_castAdd]
    exact (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (C.monomialParam j).2).2 (hy (.inl j))
  · rw [kummerRoots_natAdd]
    exact (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (C.boundaryParam j).2).2 (hy (.inr (.inl j)))

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.exists_isPartOfRegularSystem_kummerRoots_Sn :
    ∃ _ : IsRegularLocalRing C.Sn, ∃ nb : Fin (C.r + D.numBoundary) → C.Sn, (∀ i, (nb i : E) = C.kummerRoots i) ∧
      CodimOne.Local.Statement.IsPartOfRegularSystem nb := by
  classical
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  haveI := IsLocalizedIntegralClosure.isRegularLocalRing_Sn h
  refine ⟨inferInstance, fun i => ⟨C.kummerRoots i, IsLocalizedIntegralClosure.kummerRoots_mem_Sn h i⟩, fun i => rfl, ?_⟩
  rw [Slicing.isPartOfRegularSystem_iff]
  have hmSn : ∀ z : C.Sn, z ∈ maximalIdeal C.Sn ↔ (z : E) ∈ C.maximalIdealSet := by
    intro z
    rw [mem_maximalIdeal, mem_nonunits_iff, IsLocalizedIntegralClosure.isUnit_Sn_iff h, not_not]
  refine ⟨fun i => (hmSn _).2 (IsLocalizedIntegralClosure.kummerRoots_mem_maximalIdealSet h i), fun c hc i => ?_⟩

  let j : C.Sn →+* C.R := (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_R h)).toRingHom
  have hjc : ∀ z : C.Sn, ((j z : C.R) : E) = (z : E) := fun z => Subalgebra.coe_inclusion _ _
  have hjm : (maximalIdeal C.Sn).map j ≤ maximalIdeal C.R := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap]
    have e1 : j z = ⟨(z : E), IsLocalizedIntegralClosure.sn_le_R h z.2⟩ := Subtype.ext (hjc z)
    rw [e1]
    exact (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h _).1 ((hmSn z).1 hz)
  have back : ∀ z : C.Sn, j z ∈ maximalIdeal C.R → z ∈ maximalIdeal C.Sn := by
    intro z hz
    have e1 : j z = ⟨(z : E), IsLocalizedIntegralClosure.sn_le_R h z.2⟩ := Subtype.ext (hjc z)
    rw [e1] at hz
    exact (hmSn z).2 ((IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h _).2 hz)
  have h2 : j (∑ i, c i * ⟨C.kummerRoots i, IsLocalizedIntegralClosure.kummerRoots_mem_Sn h i⟩) ∈ maximalIdeal C.R ^ 2 := by
    have := Ideal.mem_map_of_mem j hc
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hjm 2 this

  let cR : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → C.R := fun v =>
    match v with
    | .inl a => j (c (Fin.castAdd D.numBoundary a))
    | .inr (.inl b) => j (c (Fin.natAdd C.r b))
    | .inr (.inr _) => 0
  have hx : ∀ a, j ⟨C.kummerRoots (Fin.castAdd D.numBoundary a), IsLocalizedIntegralClosure.kummerRoots_mem_Sn h _⟩ = C.monomialParam a := fun a =>
    Subtype.ext ((hjc _).trans (kummerRoots_castAdd a))
  have hs : ∀ b, j ⟨C.kummerRoots (Fin.natAdd C.r b), IsLocalizedIntegralClosure.kummerRoots_mem_Sn h _⟩ = C.boundaryParam b := fun b =>
    Subtype.ext ((hjc _).trans (kummerRoots_natAdd b))
  have hsum : ∑ v, cR v * C.vars v = j (∑ i, c i * ⟨C.kummerRoots i, IsLocalizedIntegralClosure.kummerRoots_mem_Sn h i⟩) := by
    rw [map_sum, Fin.sum_univ_add, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [cR, RationalChart.vars, zero_mul, Finset.sum_const_zero, add_zero, map_mul, hx, hs]
  rw [← hsum] at h2
  have hind := isHenselizationAtOrigin_vars_independent_mod_sq (IsLocalizedIntegralClosure.isHenselizationAtOrigin h) cR h2
  exact Fin.addCases (motive := fun i => c i ∈ maximalIdeal C.Sn) (fun a => back _ (hind (.inl a)))
    (fun b => back _ (hind (.inr (.inl b)))) i

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent
