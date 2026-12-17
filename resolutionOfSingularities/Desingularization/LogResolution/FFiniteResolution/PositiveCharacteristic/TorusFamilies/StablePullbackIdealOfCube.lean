import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadicalInSpanIn
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackStable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem preserves_expansion_of_mem_families (hF : ChainProperties k) {m' : PresentationFamily B.space} (hm' : m' ∈ B.c.M) {R' : Subalgebra k B.K} {p' : LocalPresentation k B.K}
    (hR' : R' ∈ B.space) (hp' : p' ∈ m'.presentationsAt R') : Preserves p'.τ R' :=
  (hF.mapsCoeffsInto_of_isMember B.c B.F.var B.F.inv hR' (Or.inr ⟨m', hm', hp'⟩)).1

theorem isCoherentIdeal_and_isCosupportedIn_pullbackIdeal (hQP : CubePullbackIdeals k) (hc : IsCube A B i v N) (J : IdealSheaf k A.K) (hJ : IsCoherentIdeal A.space J)
    (hJc : IsCosupportedIn A.space J A.F.π) : IsCoherentIdeal B.space (pullbackIdeal i A.space J) ∧ IsCosupportedIn B.space (pullbackIdeal i A.space J) B.F.π := by
  have hX : B.F.X = monomialCube i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨_, hP⟩ := hQP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, _⟩ := hP J hJ
  constructor
  · show IsCoherentIdeal B.F.X _
    rw [hX]
    exact h1
  · intro R' hR' f hf
    rw [hc.π_eq R' hR'] at hf
    exact h2 A.F.π hJc R' (hX ▸ hR') hf

theorem isStable_pullbackIdeal_of_isCube (hExistsUniqueCenterMonomialCube : ExistsUniqueCenterOfMemMonomialCube k) (hQP : CubePullbackIdeals k) (hF : ChainProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k)
    (hc : IsCube A B i v N) (J : IdealSheaf k A.K) (hJ : A.IsStable J) : B.IsStable (pullbackIdeal i A.space J) := by
  obtain ⟨⟨hJi, hJinv, hJc⟩, hJm⟩ := hJ
  have hX : B.F.X = monomialCube i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨_, hP⟩ := hQP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, h3⟩ := hP J hJi
  obtain ⟨hhi, hhv⟩ := isHomogeneous_apply_and_var_of_isCube hc
  have hcA : IsCosupportedIn A.space J A.F.π := fun R hR f hf =>
    hJc R hR (by rw [hId.pull_self A.F.var A.F.idl hR]; exact hf)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show IsCoherentIdeal B.F.X _
    rw [hX]
    exact h1
  · show B.F.G.IsHomogeneousIdeal B.F.X _
    rw [hX]
    exact (h3 B.F.G hhi hhv).2 hJinv
  · intro R' hR' f hf
    rw [hId.pull_self B.F.var B.F.idl hR', hc.π_eq R' hR'] at hf
    exact h2 A.F.π hcA R' (hX ▸ hR') hf
  · intro m' hm' R' hR' p' hp' f hf
    obtain ⟨m, hm, hrel⟩ := exists_mem_of_forall₂_of_mem_right hc.lifts m' hm'
    obtain ⟨p, hp, hind⟩ := (hrel R' hR').1 p' hp'
    obtain ⟨R, hR, hdom, -, -, hloc, hdomc, hpull, -, -⟩ :=
      hExistsUniqueCenterMonomialCube i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' (hX ▸ hR')
    have hpR : p ∈ m.presentationsAt R := by
      rw [← hF.at_dom m A.F.var hR hloc hdomc]
      exact hp
    have hkeep : Preserves p'.τ R' := preserves_expansion_of_mem_families hF hm' hR' hp'
    rw [hpull J] at hf ⊢
    have hsp := (hIc.span (R := R') (I := spanIn R' (i '' J R))).1
    rw [← hsp]
    refine hK.kspan p'.τ hkeep ?_ f hf
    rintro _ ⟨f0, hf0, rfl⟩ d
    obtain ⟨h, -, -, hco⟩ := hind.1
    obtain ⟨hmem, heq⟩ := hco ⟨f0, Algebra.mem_top⟩ d
    simp only [AlgHom.comp_apply, Subalgebra.coe_val] at heq
    rw [heq]
    apply mem_spanIn_of_mem
    rw [(hIc.span (R := R') (I := i '' J R)).2.1]
    exact apply_mem_integralClosureIdeal_image hIc i hdom.1 (hJm m hm R hR p hpR f0 hf0 _)

theorem mem_monomials_of_isCube (hExistsUniqueCenterMonomialCube : ExistsUniqueCenterOfMemMonomialCube k) (hc : IsCube A B i v N) (a : ι) (R' : Subalgebra k B.K) (hR' : R' ∈ B.space) :
    v a ∈ monomials B.F.π R' := by
  have hX : B.F.X = monomialCube i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨R, hR, hdom, -, -, -, -, hpull, hpr, -⟩ :=
    hExistsUniqueCenterMonomialCube i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' (hX ▸ hR')
  obtain ⟨g, hg⟩ := A.pp R hR
  obtain ⟨-, hva⟩ := hpr g hg
  obtain ⟨hvR, hv0, -, hgr⟩ := hva a
  refine ⟨hvR, hv0, ?_⟩
  rw [hc.π_eq R' hR', hpull, hg]
  apply spanIn_subset_radicalIn_of_forall_mem hvR
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hcR, rfl⟩ := mem_spanIn_singleton_iff.1 hz
  rw [map_mul]
  exact mul_mem_radicalIn hgr (hdom.1 ⟨c, hcR, rfl⟩)

theorem isStable_principalIdeal_of_isCube (hExistsUniqueCenterMonomialCube : ExistsUniqueCenterOfMemMonomialCube k) (hF : ChainProperties k) (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k)
    (hc : IsCube A B i v N) (a : ι) : B.IsStable (principalIdeal (v a)) := by
  have hv0 : v a ≠ 0 := hc.indep.ne_zero a
  have hvmem : ∀ R' ∈ B.space, v a ∈ R' := fun R' hR' => (mem_monomials_of_isCube hExistsUniqueCenterMonomialCube hc a R' hR').1
  have hgen : ∀ affineChart : Subalgebra k B.K, spec affineChart ⊆ B.space → v a ∈ affineChart :=
    fun affineChart hA0 => hB.mem_local.2 (fun R hR => hvmem R (hA0 hR))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro affineChart _ hA0
    exact ⟨{v a}, Set.finite_singleton _, Set.singleton_subset_iff.2 (hgen affineChart hA0), ⟨v a, rfl, hv0⟩,
      fun R _ => rfl⟩
  · intro affineChart _ _ hA0
    exact ⟨{v a}, Set.singleton_subset_iff.2 (hgen affineChart hA0), by rintro _ rfl; exact (isHomogeneous_apply_and_var_of_isCube hc).2 a,
      fun R _ => rfl⟩
  · intro R' hR' f hf
    rw [hId.pull_self B.F.var B.F.idl hR'] at hf
    have hm := (mem_monomials_of_isCube hExistsUniqueCenterMonomialCube hc a R' hR').2.2 hf
    show f ∈ radicalIn R' (spanIn R' {v a})
    rw [radicalIn_spanIn_singleton]
    exact hm
  · intro m' hm' R' hR' p' hp' f hf
    obtain ⟨m, hm, hrel⟩ := exists_mem_of_forall₂_of_mem_right hc.lifts m' hm'
    obtain ⟨p, -, hind⟩ := (hrel R' hR').1 p' hp'
    have hkeep : Preserves p'.τ R' := preserves_expansion_of_mem_families hF hm' hR' hp'
    have hsp := (hIc.span (R := R') (I := principalIdeal (v a) R')).1
    rw [← hsp]
    refine hK.kspan p'.τ hkeep ?_ f hf
    rintro _ rfl d
    classical
    rw [hind.2 a, coeff_C]
    split_ifs
    · apply mem_spanIn_of_mem
      apply (hIc.span (R := R') (I := principalIdeal (v a) R')).2.2.1
      exact mem_spanIn_of_mem (mem_spanIn_of_mem rfl)
    · exact zero_mem_spanIn
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackStable
