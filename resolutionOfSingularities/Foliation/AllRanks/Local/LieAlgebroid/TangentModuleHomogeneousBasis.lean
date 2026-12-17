import Foliation.AllRanks.Local.LieAlgebroid.TangentModuleRank

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

section TTO

variable {nb : Fin D.numBoundary → D.boundaryNormalization} (hnb : ∀ i, (nb i : E) = D.n i)
include hnb

theorem restrictToLocalRing_mem_logFoliationOn {Y : Derivation k E E} (hY : IsFoliationLogDerivation D Y) : restrictToLocalRing D Y hY.2.1 ∈ logFoliationOn D.K D.F D.boundaryNormalization nb := by
  refine Submodule.mem_inf.2 ⟨fun i => ?_, ⟨Y, hY.1, fun s => rfl⟩⟩
  obtain ⟨w, hw, he⟩ := hY.2.2 i
  refine Ideal.mem_span_singleton'.2 ⟨⟨w, hw⟩, Subtype.ext ?_⟩
  rw [restrictToLocalRing_apply, MulMemClass.coe_mul, hnb, he, mul_comm]

theorem exists_restrictToLocalRing_eq_of_mem_logFoliationOn {V : Derivation k D.boundaryNormalization D.boundaryNormalization} (hV : V ∈ logFoliationOn D.K D.F D.boundaryNormalization nb) :
    ∃ (Y : Derivation k E E) (hY : IsFoliationLogDerivation D Y), restrictToLocalRing D Y hY.2.1 = V := by
  obtain ⟨hlog, θ, hθ, hag⟩ := Submodule.mem_inf.1 hV
  have hO : ∀ z ∈ D.boundaryNormalization, θ z ∈ D.boundaryNormalization := fun z hz => by rw [hag ⟨z, hz⟩]; exact (V ⟨z, hz⟩).2
  have hlam : IsLogDerivation D.boundaryNormalization D.n θ := by
    refine ⟨hO, fun i => ?_⟩
    have hl : (V (nb i) : D.boundaryNormalization) ∈ (Ideal.span {nb i} : Ideal D.boundaryNormalization) := hlog i
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hl
    refine ⟨w, w.2, ?_⟩
    rw [← hnb i, hag (nb i), ← hw, MulMemClass.coe_mul, mul_comm]
  refine ⟨θ, ⟨hθ, hlam⟩, ?_⟩
  refine Derivation.ext fun z => Subtype.ext ?_
  rw [restrictToLocalRing_apply]; exact hag z

end TTO

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in

theorem exists_isHomogeneousBasis_of_frame_of_isFreeStronglyGoodAt [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ)
    {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ} {np : ℕ} {cp : Fin np → E}
    {τ : Fin np → Derivation k E E} {dn : Fin D.numBoundary → Derivation k E E} {dl : Fin e' → Derivation k E E}
    (hF : IsLogFrame D n np cp τ e' nl bl dn dl) {nb : Fin D.numBoundary → D.boundaryNormalization} (hnb : ∀ i, (nb i : E) = D.n i)
    (hGG : IsFreeStronglyGoodAt D.K D.F D.boundaryNormalization nb) :
    ∃ (X : Fin ρ → Derivation k E E) (al : Fin ρ → Fin D.numBoundary → ℤ), IsHomogeneousBasis D X al := by
  classical
  obtain ⟨hloc, hfree, hfin, -⟩ := hGG
  haveI : Fintype (KummerGradingGroup D) := @Fintype.ofFinite _ (finite_kummerGradingGroup_of_isValidWithoutGoodOrDensity hv)
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isValidWithoutGoodOrDensity hv
  letI hmod : Module D.boundaryNormalization (logFoliationOn D.K D.F D.boundaryNormalization nb) := Submodule.module _
  haveI : Module.FinitePresentation D.boundaryNormalization (logFoliationOn D.K D.F D.boundaryNormalization nb) :=
    Module.finitePresentation_of_projective _ _
  haveI : Module.Flat D.boundaryNormalization (logFoliationOn D.K D.F D.boundaryNormalization nb) := inferInstance
  let ι := {Y : Derivation k E E // IsFoliationLogDerivation D Y ∧ ∃ al, IsHomogeneousDerivation D al Y}
  let v : ι → logFoliationOn D.K D.F D.boundaryNormalization nb := fun Y => ⟨restrictToLocalRing D Y.1 Y.2.1.2.1, restrictToLocalRing_mem_logFoliationOn hnb Y.2.1⟩
  have hspan : Submodule.span D.boundaryNormalization (Set.range v) = ⊤ := by
    refine eq_top_iff.2 fun V _ => ?_
    obtain ⟨Y, hY, hYV⟩ := exists_restrictToLocalRing_eq_of_mem_logFoliationOn hnb V.2
    obtain ⟨c, hc⟩ := exists_coeffs_foliationBasisDerivation_of_mem_extendedFoliation hv hY.1
    have hlam : IsLogDerivation D.boundaryNormalization D.n (∑ j, c j • foliationBasisDerivation hv j) := hc ▸ hY.2
    have hsum := eq_sum_derivationComponent hv hF hζ hlam
    have hmem : ∀ χ : KummerGradingGroup D, IsFoliationLogDerivation D (derivationComponent hv ζ c (kummerGradingRep χ)) ∧ ∃ al, IsHomogeneousDerivation D al (derivationComponent hv ζ c (kummerGradingRep χ)) :=
      fun χ => ⟨⟨derivationComponent_mem_extendedFoliation hv c _, isLogDerivation_derivationComponent hv hF hζ hlam _⟩, kummerGradingRep χ, isHomogeneousDerivation_derivationComponent hv hF hζ hlam _⟩
    have hV : V = ∑ χ : KummerGradingGroup D, v ⟨derivationComponent hv ζ c (kummerGradingRep χ), hmem χ⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      show (V : Derivation k D.boundaryNormalization D.boundaryNormalization) = ∑ χ : KummerGradingGroup D, restrictToLocalRing D (derivationComponent hv ζ c (kummerGradingRep χ)) (hmem χ).1.2.1
      rw [← restrictToLocalRing_sum (fun χ => derivationComponent hv ζ c (kummerGradingRep χ)) (fun χ => (hmem χ).1.2.1) (by rw [← hsum, ← hc]; exact hY.2.1),
        ← hYV]
      congr 1
      rw [← hsum, ← hc]
    rw [hV]
    exact Submodule.sum_mem _ fun χ _ => Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat v hspan
  haveI : Fintype κ := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  set Θ : κ → Derivation k E E := fun j => (a j).1 with hΘdef
  have hΘ : ∀ j, IsFoliationLogDerivation D (Θ j) := fun j => (a j).2.1
  choose al hal using fun j => (a j).2.2
  have hbv : ∀ j (z : D.boundaryNormalization), (((b j : Derivation k D.boundaryNormalization D.boundaryNormalization) z : D.boundaryNormalization) : E) = Θ j z := by
    intro j z; rw [hb j]; rfl

  have hspanΘ : ∀ Y, IsFoliationLogDerivation D Y → ∃ c : κ → E, (∀ j, c j ∈ D.boundaryNormalization) ∧ Y = ∑ j, c j • Θ j := by
    intro Y hY
    set V : logFoliationOn D.K D.F D.boundaryNormalization nb := ⟨restrictToLocalRing D Y hY.2.1, restrictToLocalRing_mem_logFoliationOn hnb hY⟩
    refine ⟨fun j => ((b.repr V j : D.boundaryNormalization) : E), fun j => (b.repr V j).2, ?_⟩
    refine derivation_ext_of_eqOn_boundaryNormalization hv hF fun z hz => ?_
    have h1 := congrArg (fun W : logFoliationOn D.K D.F D.boundaryNormalization nb => (((W : Derivation k D.boundaryNormalization D.boundaryNormalization) ⟨z, hz⟩ :
      D.boundaryNormalization) : E)) (b.sum_repr V)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, ← restrictToLocalRing_apply Y hY.2.1 ⟨z, hz⟩]
    change ((V : Derivation k D.boundaryNormalization D.boundaryNormalization) ⟨z, hz⟩ : E) = _
    rw [← h1, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MulMemClass.coe_mul, hbv]

  have hind : ∀ c : κ → E, (∀ j, c j ∈ D.boundaryNormalization) → ∑ j, c j • Θ j = 0 → ∀ j, c j = 0 := by
    intro c hc h0 j0
    have hz : ∑ j, (⟨c j, hc j⟩ : D.boundaryNormalization) • b j = 0 := by
      apply Subtype.ext
      refine Derivation.ext fun z => Subtype.ext ?_
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, AddSubmonoidClass.coe_finsetSum, Submodule.coe_zero, Derivation.zero_apply, Subalgebra.coe_zero]
      have h1 := congrArg (fun θ : Derivation k E E => θ (z : E)) h0
      simp only [Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Derivation.zero_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MulMemClass.coe_mul, hbv]
    have := Fintype.linearIndependent_iff.1 b.linearIndependent _ hz j0
    exact congrArg Subtype.val this
  have hEind := tangentFamily_independent_of_independent_boundaryNormalization hv hF Θ hΘ hind
  have hcard := card_tangentBasis_eq_rank hv hF Θ hΘ hspanΘ hEind
  let e : κ ≃ Fin ρ := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => Θ (e.symm j), fun j => al (e.symm j), ⟨fun j => hΘ _, fun j => hal _, fun Y hY => ?_, ?_⟩⟩
  · obtain ⟨c, hc, hY'⟩ := hspanΘ Y hY
    refine ⟨fun j => c (e.symm j), fun j => hc _, ?_⟩
    rw [hY']
    exact (Equiv.sum_comp e.symm (fun i => c i • Θ i)).symm
  · intro c h0 j
    have h1 : ∑ i, c (e i) • Θ i = 0 := by
      rw [← h0]
      exact (Equiv.sum_comp e.symm (fun i => c (e i) • Θ i)).symm.trans (by simp)
    have := hEind (fun i => c (e i)) h1 (e.symm j)
    simpa using this

end Foliation.AllRanks.Local.LieAlgebroid
