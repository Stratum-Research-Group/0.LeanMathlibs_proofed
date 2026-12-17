import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RadicalOfSingletonSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePullbackStableIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem mapsCoeffsInto_expansion (hF : ChainProperties vk) {m' : PresentationFamily B.variety} (hm' : m' ∈ B.c.M) {R' : Subalgebra vk.integer B.K} {p' : LocalPresentation vk B.K}
    (hR' : R' ∈ B.variety) (hp' : p' ∈ m'.presentationsAt R') : MapsCoeffsInto p'.τ R' :=
  (hF.mapsCoeffsInto_of_isMember B.c B.F.var B.F.inv hR' (Or.inr ⟨m', hm', hp'⟩)).1

theorem isCoherentIdealSheaf_and_isCosupportedIn_pullbackIdeal (hQP : CubePullbackIdeals vk) (hc : IsCube A B i v N) (J : IdealSheaf vk A.K) (hJ : IsCoherentIdealSheaf A.variety J)
    (hJc : IsCosupportedIn A.variety J A.F.π) : IsCoherentIdealSheaf B.variety (pullbackIdeal i A.variety J) ∧ IsCosupportedIn B.variety (pullbackIdeal i A.variety J) B.F.π := by
  obtain ⟨_, hP⟩ := hQP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, _⟩ := hP J hJ
  have hX : B.F.X = cubeModelSpace i A.F.X A.F.π v N := hc.X_eq
  refine ⟨by show IsCoherentIdealSheaf B.F.X _; rw [hX]; exact h1, ?_⟩
  intro R' hR' f hf
  have hR'c : R' ∈ cubeModelSpace i A.F.X A.F.π v N := hX ▸ hR'
  rw [hc.π_eq R' hR'] at hf
  exact h2 A.F.π hJc R' hR'c hf

theorem isStableIdeal_pullbackIdeal (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint vk) (hQP : CubePullbackIdeals vk) (hF : ChainProperties vk) (hK : CoeffPreservationProperties vk) (hId : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk)
    (hc : IsCube A B i v N) (J : IdealSheaf vk A.K) (hJ : A.IsStableIdeal J) : B.IsStableIdeal (pullbackIdeal i A.variety J) := by
  obtain ⟨⟨hJi, hJinv, hJc⟩, hJm⟩ := hJ
  have hX : B.F.X = cubeModelSpace i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨_, hP⟩ := hQP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, h3⟩ := hP J hJi
  obtain ⟨hhi, hhv⟩ := isHomogeneous_of_isCube hc
  have hcA : IsCosupportedIn A.variety J A.F.π := fun R hR f hf =>
    hJc R hR (by rw [hId.pull_self A.F.var A.F.idl hR]; exact hf)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show IsCoherentIdealSheaf B.F.X _; rw [hX]; exact h1
  · show B.F.G.IsHomogeneousIdeal B.F.X _; rw [hX]; exact (h3 B.F.G hhi hhv).2 hJinv
  · intro R' hR' f hf
    rw [hId.pull_self B.F.var B.F.idl hR', hc.π_eq R' hR'] at hf
    exact h2 A.F.π hcA R' (hX ▸ hR') hf
  · intro m' hm' R' hR' p' hp' f hf
    obtain ⟨m, hm, hrel⟩ := exists_of_forall₂_of_mem_right hc.lifts m' hm'
    obtain ⟨p, hp, hind⟩ := (hrel R' hR').1 p' hp'
    obtain ⟨R, hR, hdom, -, -, hloc, hdomc, hpull, -, -⟩ :=
      hCubePointOverUniquePoint i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' (hX ▸ hR')
    have hpR : p ∈ m.presentationsAt R := by rw [← hF.at_dom m A.F.var hR hloc hdomc]; exact hp
    have hkeep : MapsCoeffsInto p'.τ R' := mapsCoeffsInto_expansion hF hm' hR' hp'
    rw [hpull J] at hf ⊢
    have hsp := (hIc.span (R := R') (I := span R' (i '' J R))).1
    rw [← hsp]
    refine hK.kspan p'.τ hkeep ?_ f hf
    rintro _ ⟨f0, hf0, rfl⟩ d
    obtain ⟨h, -, -, hco⟩ := hind.1
    obtain ⟨hmem, heq⟩ := hco ⟨f0, Algebra.mem_top⟩ d
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgHom.coe_restrictScalars'] at heq
    rw [heq]
    apply mem_span_of_mem
    rw [(hIc.span (R := R') (I := i '' J R)).2.1]
    exact apply_mem_integralClosureIdeal_image hIc i hdom.1 (hJm m hm R hR p hpR f0 hf0 _)

theorem cubeVariable_mem_monomials (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint vk) (hc : IsCube A B i v N) (a : ι) (R' : Subalgebra vk.integer B.K) (hR' : R' ∈ B.variety) :
    v a ∈ monomials B.F.π R' := by
  have hX : B.F.X = cubeModelSpace i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨R, hR, hdom, -, -, -, -, hpull, hpr, -⟩ :=
    hCubePointOverUniquePoint i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' (hX ▸ hR')
  obtain ⟨g, hg⟩ := A.pp R hR
  obtain ⟨-, hva⟩ := hpr g hg
  obtain ⟨hvR, hv0, -, hgr⟩ := hva a
  refine ⟨hvR, hv0, ?_⟩
  rw [hc.π_eq R' hR', hpull, hg]
  apply span_subset_radical_singleton hvR
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hcR, rfl⟩ := mem_span_singleton.1 hz
  rw [map_mul]
  exact mul_mem_radical_singleton hgr (hdom.1 ⟨c, hcR, rfl⟩)

theorem isStableIdeal_principalIdeal_cubeVariable (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint vk) (hF : ChainProperties vk) (hK : CoeffPreservationProperties vk) (hB : SpecLocalizationProperties vk) (hId : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk)
    (hc : IsCube A B i v N) (a : ι) : B.IsStableIdeal (principalIdeal (v a)) := by
  have hX : B.F.X = cubeModelSpace i A.F.X A.F.π v N := hc.X_eq
  have hv0 : v a ≠ 0 := hc.indep.ne_zero a
  have hvmem : ∀ R' ∈ B.variety, v a ∈ R' := fun R' hR' => (cubeVariable_mem_monomials hCubePointOverUniquePoint hc a R' hR').1
  have hgen : ∀ affineChart : Subalgebra vk.integer B.K, spec affineChart ⊆ B.variety → v a ∈ affineChart :=
    fun affineChart hA0 => hB.mem_local.2 (fun R hR => hvmem R (hA0 hR))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro affineChart _ hA0
    exact ⟨{v a}, Set.finite_singleton _, Set.singleton_subset_iff.2 (hgen affineChart hA0), ⟨v a, rfl, hv0⟩,
      fun R _ => rfl⟩
  · intro affineChart _ _ hA0
    exact ⟨{v a}, Set.singleton_subset_iff.2 (hgen affineChart hA0), by rintro _ rfl; exact (isHomogeneous_of_isCube hc).2 a,
      fun R _ => rfl⟩
  · intro R' hR' f hf
    rw [hId.pull_self B.F.var B.F.idl hR'] at hf
    have := (cubeVariable_mem_monomials hCubePointOverUniquePoint hc a R' hR').2.2 hf
    show f ∈ radical R' (span R' {v a})
    rw [radical_span_singleton]; exact this
  · intro m' hm' R' hR' p' hp' f hf
    obtain ⟨m, hm, hrel⟩ := exists_of_forall₂_of_mem_right hc.lifts m' hm'
    obtain ⟨p, -, hind⟩ := (hrel R' hR').1 p' hp'
    have hkeep : MapsCoeffsInto p'.τ R' := mapsCoeffsInto_expansion hF hm' hR' hp'
    have hsp := (hIc.span (R := R') (I := principalIdeal (v a) R')).1
    rw [← hsp]
    refine hK.kspan p'.τ hkeep ?_ f hf
    rintro _ rfl d
    classical
    rw [hind.2 a, coeff_C]
    split_ifs
    · apply mem_span_of_mem
      apply (hIc.span (R := R') (I := principalIdeal (v a) R')).2.2.1
      exact mem_span_of_mem (mem_span_of_mem rfl)
    · exact zero_mem_span
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePullbackStableIdeals
