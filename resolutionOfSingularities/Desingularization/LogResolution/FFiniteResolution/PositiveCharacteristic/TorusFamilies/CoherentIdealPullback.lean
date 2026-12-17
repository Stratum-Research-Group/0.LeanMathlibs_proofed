import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueImageLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ a b => exact R.add_mem a b
  | smul r x _ a => exact R.mul_mem r.2 a

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨O, -, hRO, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.mp hRO).1

theorem isEssentiallyFiniteType_of_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsEssentiallyFiniteType R := by
  obtain ⟨O, hO, hRO, -⟩ := hV.pt hX hR
  exact ⟨O, hO.1, hO.2.1, hRO⟩

theorem isCoherentIdeal_apply_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSO, -, hS⟩ := hJ O hO hOX
  rw [hS R hRO]
  exact spanIn_subset (hSO.trans (hB.spec_iff.mp hRO).2.1)

theorem one_mem_of_isUnitIn_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) {f : K} (hf : f ∈ J R) (hu : IsUnitIn R f) : (1 : K) ∈ J R := by
  obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
  obtain ⟨S, -, -, -, hS⟩ := hJ O hO hOX
  rw [hS R hRO] at hf ⊢
  have := mul_mem_spanIn hu.2.2 hf
  rwa [inv_mul_cancel₀ hu.2.1] at this

theorem mem_monomials_pullback_of_mem_radicalIn (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {z : Subalgebra k K} (hz : z ∈ X)
    (hloc : IsLocalSubalgebra z) {g m : K} (hg : π z = spanIn z {g}) (hm : m ∈ z) (hm0 : m ≠ 0) (hgm : g ∈ radicalIn z {m}) :
    m ∈ monomials (pullback X π) z := by
  refine ⟨hm, hm0, ?_⟩
  refine spanIn_subset_radicalIn le_rfl (fun f hf => ?_) hm
  obtain ⟨R, hR, hdom, hfR⟩ := hf
  have hRz : R = z := hV.dom_eq hX hR hz hloc hdom ⟨le_refl _, subset_refl _⟩
  subst hRz
  rw [hg] at hfR
  exact spanIn_subset_radicalIn le_rfl (Set.singleton_subset_iff.mpr hgm) hm hfR

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_pow_mul_map_div_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hRB : ClosureNormalizationProperties k) (hCB : TransverseCutProperties k) {A : BallAppending.LocalizedFrame k} {K' : Type u}
    [Field K'] [Algebra k K'] {F' : TorusVarietyWithBoundary k K' A.j} {c' : PresentationChain F' F'.X} {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'}
    {φ : IdealSheaf k A.K} {r c : ℕ} (hRes : IsRestrictionToClosure A.F F' A.c c' ρ φ) (hφ : IsCoherentIdeal A.space φ)
    (hCut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) {z : Subalgebra k A.K} {z' : Subalgebra k K'}
    (hz' : z' ∈ F'.X) (hbel : LiesOverInClosure A.space ρ z' z) {g : K'} (hg : F'.π z' = spanIn z' {g}) {a b : A.K}
    (ha : a ∈ monomials (pullback A.space A.F.π) z) (hb : b ∈ monomials (pullback A.space A.F.π) z) (hab : IsUnitIn ξ (a / b)) :
    ∃ M : ℕ, g ^ M * ρ ⟨a / b, hab.1⟩ ∈ z' := by
  have hgz' : g ∈ z' := isCoherentIdeal_apply_subset hB hV F'.var F'.idl hz' (by rw [hg]; exact Submodule.subset_span rfl)
  obtain ⟨O', hO', hz'O', hO'X⟩ := hV.pt F'.var hz'
  obtain ⟨S', -, -, -, hS'⟩ := F'.idl O' hO' hO'X
  obtain ⟨O, hO, hzO, hOX⟩ := hV.pt A.F.var hbel.1
  have hOz : IsLocalizationOf O z := (hB.spec_iff.mp hzO).2
  have hOξ : O ≤ ξ := hOz.1.trans hbel.2.1
  obtain ⟨-, huniq, -, hcharts, -, -⟩ := hRB A.space ξ ρ A.F.var hRes.mem hRes.res
  obtain ⟨-, -, hiff, -⟩ := hcharts O hO hOX hOξ
  have hz'N : z' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)) := (hiff z').mpr ⟨by rw [← hRes.X_eq]; exact hz', z, hzO, hbel⟩
  refine exists_pow_mul_mem_of_forall_mem_localizationAt ⟨g, hgz'⟩ _ fun P hP hgP => ?_
  have h1 : localizationAt z' P ∈ spec z' := ⟨P, hP, rfl⟩
  have hloc1 : IsLocalSubalgebra (localizationAt z' P) := (hB.spec_iff.mp h1).1
  have hz'R : z' ≤ localizationAt z' P := le_localizationAt z' P
  have hgU : IsUnitIn (localizationAt z' P) g := isUnitIn_localizationAt hgP
  have hR'X : localizationAt z' P ∈ F'.X := ((hV.gen F'.var hz').mp h1).1
  have hR'O' : localizationAt z' P ∈ spec O' := hB.trans hz'O' h1
  have h1π : (1 : K') ∈ F'.π (localizationAt z' P) := by
    have hgπ : g ∈ F'.π (localizationAt z' P) := by
      rw [hS' _ hR'O']
      apply spanIn_subset_spanIn hz'R
      rw [← hS' z' hz'O', hg]
      exact Submodule.subset_span rfl
    rw [hS' _ hR'O'] at hgπ ⊢
    have := mul_mem_spanIn hgU.2.2 hgπ
    rwa [inv_mul_cancel₀ hgU.2.1] at this
  rw [hRes.π_eq _ hR'X] at h1π
  have hgen : ∃ R₁, ∃ f : ξ, LiesOverInClosure A.space ρ (localizationAt z' P) R₁ ∧ (f : A.K) ∈ φ R₁ ∧ IsUnitIn (localizationAt z' P) (ρ f) := by
    by_contra hno
    push_neg at hno
    have hsub : {w | ∃ R, LiesOverInClosure A.space ρ (localizationAt z' P) R ∧ w ∈ residueImageSet ρ (φ R)} ⊆ nonUnitsIn (localizationAt z' P) := by
      rintro w ⟨R, hbR, f, hf, rfl⟩
      refine ⟨hbR.2.2.1 ?_, hno R f hbR hf⟩
      exact mem_residueImage ρ hbR.2.1 (isCoherentIdeal_apply_subset hB hV A.F.var hφ hbR.1 hf)
    have h2 : (1 : K') ∈ nonUnitsIn (localizationAt z' P) := by
      rw [← hB.nonU_add hloc1]
      exact (Submodule.span_mono hsub) h1π
    exact h2.2 ⟨(localizationAt z' P).one_mem, one_ne_zero, by rw [inv_one]; exact (localizationAt z' P).one_mem⟩
  obtain ⟨R₁, f, hbel1, hfφ, hfU⟩ := hgen
  have hloc : IsLocalSubalgebra R₁ := isLocalSubalgebra_of_mem hB hV A.F.var hbel1.1
  have hfR : (f : A.K) ∈ R₁ := isCoherentIdeal_apply_subset hB hV A.F.var hφ hbel1.1 hfφ
  have hfU1 : IsUnitIn R₁ f := isUnitIn_of_dominates ρ hRes.res hbel1.2.1 hloc hbel1.2.2 hfR hfU
  have h1φ : (1 : A.K) ∈ φ R₁ := one_mem_of_isUnitIn_mem hV A.F.var hφ hbel1.1 hfφ hfU1
  have hcut1 := hCut R₁ hbel1.1 hbel1.2.1 h1φ
  obtain ⟨-, -, -, -, hunit, -⟩ := hCB A.F.π ξ R₁ ρ r c (isEssentiallyFiniteType_of_mem hV A.F.var hbel1.1)
    ((hV.gen A.F.var hbel1.1).mpr ⟨hRes.mem, hbel1.2.1⟩) hRes.res hcut1
  obtain ⟨-, R₂, hR₂O, hbel2⟩ := (hiff _).mp (hB.trans hz'N h1)
  have hR₁O : R₁ ∈ spec O := by rw [huniq _ R₁ R₂ hloc1 hbel1 hbel2]; exact hR₂O
  have hOR₁ : O ≤ R₁ := (hB.spec_iff.mp hR₁O).2.1
  have hzR₁ : z ≤ R₁ := le_of_dominates_residueImage ρ hRes.res hOz hOR₁ hbel1.2.1 hloc hbel.2.1 hbel.2.2.1 hz'R hbel1.2.2
  have hU1 := hunit a (mem_monomials_of_mem_monomials_pullback A.F.idl hO hOX hzO hR₁O hzR₁ ha) b (mem_monomials_of_mem_monomials_pullback A.F.idl hO hOX hzO hR₁O hzR₁ hb) hab
  exact hbel1.2.2.1 (mem_residueImage ρ hbel1.2.1 hU1.1)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
