import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialsRadical
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsGeneratedBy (X : BirationalSpace k K) (J : IdealSheaf k K) (S : Subalgebra k K) (T : Set K) : Prop := pullback X J S = spanIn S T

def IsGeneratedByMonomials (X : BirationalSpace k K) (π J : IdealSheaf k K) (S : Subalgebra k K) (T : Set K) : Prop :=
  T ⊆ monomials (pullback X π) S ∧ IsGeneratedBy X J S T

theorem spanIn_mul_spanIn {S : Subalgebra k K} (T₁ T₂ : Set K) :
    spanIn S {f | ∃ a ∈ spanIn S T₁, ∃ b ∈ spanIn S T₂, f = a * b} = spanIn S (T₁ * T₂) := by
  unfold spanIn
  rw [← Submodule.span_mul_span, Submodule.mul_eq_span_mul_set]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem spanIn_union_spanIn {S : Subalgebra k K} (T₁ T₂ : Set K) :
    spanIn S (spanIn S T₁ ∪ spanIn S T₂) = spanIn S (T₁ ∪ T₂) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem isGeneratedBy_mulIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedBy X I S T₁) (h₂ : IsGeneratedBy X J S T₂) :
    IsGeneratedBy X (mulIdeal I J) S (T₁ * T₂) := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := J)).1]
  unfold mulIdeal
  rw [h₁, h₂, spanIn_mul_spanIn]

theorem isGeneratedBy_addIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedBy X I S T₁) (h₂ : IsGeneratedBy X J S T₂) :
    IsGeneratedBy X (addIdeal I J) S (T₁ ∪ T₂) := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := J)).2.1]
  unfold addIdeal
  rw [h₁, h₂, spanIn_union_spanIn]

theorem isGeneratedBy_powIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf k K} {m : K} (h : IsGeneratedBy X I S {m}) (n : ℕ) :
    IsGeneratedBy X (powIdeal I n) S {m ^ n} := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := I)).2.2 n]
  unfold powIdeal spanIn
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isGeneratedByMonomials_mulIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedByMonomials X π I S T₁)
    (h₂ : IsGeneratedByMonomials X π J S T₂) : IsGeneratedByMonomials X π (mulIdeal I J) S (T₁ * T₂) := by
  refine ⟨?_, isGeneratedBy_mulIdeal L hX hS hb h₁.2 h₂.2⟩
  intro f hf
  obtain ⟨a, ha, b, hb', rfl⟩ := Set.mem_mul.1 hf
  exact mul_mem_monomials (h₁.1 ha) (h₂.1 hb')

theorem isGeneratedByMonomials_addIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedByMonomials X π I S T₁)
    (h₂ : IsGeneratedByMonomials X π J S T₂) : IsGeneratedByMonomials X π (addIdeal I J) S (T₁ ∪ T₂) :=
  ⟨Set.union_subset h₁.1 h₂.1, isGeneratedBy_addIdeal L hX hS hb h₁.2 h₂.2⟩

theorem isGeneratedByMonomials_powIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf k K} {m : K} (h : IsGeneratedByMonomials X π I S {m}) {n : ℕ}
    (hn : 0 < n) : IsGeneratedByMonomials X π (powIdeal I n) S {m ^ n} :=
  ⟨Set.singleton_subset_iff.2 (pow_mem_monomials (h.1 rfl) n hn), isGeneratedBy_powIdeal L hX hS hb h.2 n⟩

theorem exists_isGeneratedByMonomials_of_isPrincipalAt (C : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {S : Subalgebra k K} (hS : S ∈ normalizedBlowup F.X s) (hp : IsPrincipalAt (pullback F.X J) S) : ∃ m, IsGeneratedByMonomials F.X F.π J S {m} := by
  obtain ⟨m, hm, e, -⟩ := C.cn.pr_mono hs hJ hS hp
  exact ⟨m, Set.singleton_subset_iff.2 hm, e⟩

theorem integralClosureIdeal_spanIn (R : Subalgebra k K) (T : Set K) : integralClosureIdeal R (spanIn R T) = integralClosureIdeal R T := by
  unfold integralClosureIdeal spanIn
  simp only [Submodule.span_eq]

theorem isLogBlowupPoint_of_isGeneratedByMonomials (C : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s s' : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) {R S : Subalgebra k K} (hR : IsCenterOnBlowup F s w R) (hS : IsCenterOnBlowup F s' w S)
    (hd : Dominates S R) {T : Set K} (hT : IsGeneratedByMonomials F.X F.π s' R T) : IsLogBlowupPoint (pullback F.X F.π) R S :=
  C.lb.mono hs hs' hw hR hS hd hT.1 (by rw [hT.2, integralClosureIdeal_spanIn])

theorem map_mem_monomials_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'}
    (hpp : BoundaryIdealPrincipal F) (hXd : ∀ R' ∈ F'.X, ∃ R ∈ F.X, Dominates R' (R.map i))
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullbackIdeal i F.X F.π R') {x R : Subalgebra k K} (hR : R ∈ F.X) (hx : BirationalSubalgebras.IsLocalSubalgebra x)
    (hxR : Dominates x R) {g : K} (hg : g ∈ monomials (pullback F.X F.π) x) {S R' : Subalgebra k K'} (hR' : R' ∈ F'.X)
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R') (hSx : Dominates S (x.map i)) :
    i g ∈ monomials (pullback F'.X F'.π) S := by
  obtain ⟨p, hp⟩ := hpp R hR
  have hpx : pullback F.X F.π x = spanIn x {p} := pullback_eq_spanIn_singleton L F.var hR hp hx hxR
  obtain ⟨R₁, hR₁, hR'd⟩ := hXd R' hR'
  have e1 : pullback F'.X F'.π S = spanIn S {i p} := by
    rw [pullback_congr hπ]
    exact pullback_pullbackIdeal_eq_spanIn_singleton L i F.var F'.var hR hx hxR hpx hR₁ hR' hR'd hS hSR' hSx
  have hxS : ∀ r ∈ x, i r ∈ S := fun r hr => hSx.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  have hp' : p ∈ pullback F.X F.π x := by
    rw [hpx]
    exact Submodule.subset_span rfl
  obtain ⟨hpxx, n, hn⟩ := hg.2.2 hp'
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  refine mem_monomials_of_mem_radicalIn e1 (hxS g hg.1) ((map_ne_zero_iff i i.toRingHom.injective).2 hg.2.1)
    ⟨hxS p hpxx, n, mem_spanIn_singleton_iff.2 ⟨i r, hxS r hr, by rw [← map_pow, e, map_mul]⟩⟩

theorem isGeneratedByMonomials_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'}
    (hpp : BoundaryIdealPrincipal F) (hXd : ∀ R' ∈ F'.X, ∃ R ∈ F.X, Dominates R' (R.map i))
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullbackIdeal i F.X F.π R') {x R : Subalgebra k K} (hR : R ∈ F.X) (hx : BirationalSubalgebras.IsLocalSubalgebra x)
    (hxR : Dominates x R) {J : IdealSheaf k K} {g : K} (hg : IsGeneratedByMonomials F.X F.π J x {g}) {S R' : Subalgebra k K'} (hR' : R' ∈ F'.X)
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R') (hSx : Dominates S (x.map i)) :
    IsGeneratedByMonomials F'.X F'.π (pullbackIdeal i F.X J) S {i g} := by
  obtain ⟨R₁, hR₁, hR'd⟩ := hXd R' hR'
  exact ⟨Set.singleton_subset_iff.2 (map_mem_monomials_pullbackIdeal L i hpp hXd hπ hR hx hxR (hg.1 rfl) hR' hS hSR' hSx),
    pullback_pullbackIdeal_eq_spanIn_singleton L i F.var F'.var hR hx hxR hg.2 hR₁ hR' hR'd hS hSR' hSx⟩
end

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
