import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.MonomialMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsGeneratedAt (X : ModelSpace vk K) (J : IdealSheaf vk K) (S : Subalgebra vk.integer K) (T : Set K) : Prop := pullback X J S = span S T

def IsGeneratedByMonomialsAt (X : ModelSpace vk K) (π J : IdealSheaf vk K) (S : Subalgebra vk.integer K) (T : Set K) : Prop :=
  T ⊆ monomials (pullback X π) S ∧ IsGeneratedAt X J S T

theorem span_products_of_span_eq_span_mul {S : Subalgebra vk.integer K} (T₁ T₂ : Set K) :
    span S {f | ∃ a ∈ span S T₁, ∃ b ∈ span S T₂, f = a * b} = span S (T₁ * T₂) := by
  unfold span
  rw [← Submodule.span_mul_span, Submodule.mul_eq_span_mul_set]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem span_union_span_eq_span_union {S : Subalgebra vk.integer K} (T₁ T₂ : Set K) :
    span S (span S T₁ ∪ span S T₂) = span S (T₁ ∪ T₂) := by
  unfold span
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem isGeneratedAt_idealMul (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {S : Subalgebra vk.integer K} (hS : CommutativeAlgebra.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf vk K} {T₁ T₂ : Set K} (h₁ : IsGeneratedAt X I S T₁) (h₂ : IsGeneratedAt X J S T₂) :
    IsGeneratedAt X (idealMul I J) S (T₁ * T₂) := by
  unfold IsGeneratedAt at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := J)).1]
  unfold idealMul
  rw [h₁, h₂, span_products_of_span_eq_span_mul]

theorem isGeneratedAt_idealAdd (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {S : Subalgebra vk.integer K} (hS : CommutativeAlgebra.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf vk K} {T₁ T₂ : Set K} (h₁ : IsGeneratedAt X I S T₁) (h₂ : IsGeneratedAt X J S T₂) :
    IsGeneratedAt X (idealAdd I J) S (T₁ ∪ T₂) := by
  unfold IsGeneratedAt at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := J)).2.1]
  unfold idealAdd
  rw [h₁, h₂, span_union_span_eq_span_union]

theorem isGeneratedAt_idealPow (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {S : Subalgebra vk.integer K} (hS : CommutativeAlgebra.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf vk K} {m : K} (h : IsGeneratedAt X I S {m}) (n : ℕ) :
    IsGeneratedAt X (idealPow I n) S {m ^ n} := by
  unfold IsGeneratedAt at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := I)).2.2 n]
  unfold idealPow span
  rw [h]
  unfold span
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isGeneratedByMonomialsAt_idealMul (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {π : IdealSheaf vk K} {S : Subalgebra vk.integer K}
    (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf vk K} {T₁ T₂ : Set K} (h₁ : IsGeneratedByMonomialsAt X π I S T₁)
    (h₂ : IsGeneratedByMonomialsAt X π J S T₂) : IsGeneratedByMonomialsAt X π (idealMul I J) S (T₁ * T₂) := by
  refine ⟨?_, isGeneratedAt_idealMul L hX hS hb h₁.2 h₂.2⟩
  intro f hf
  obtain ⟨a, ha, b, hb', rfl⟩ := Set.mem_mul.1 hf
  exact mul_mem_monomials (h₁.1 ha) (h₂.1 hb')

theorem isGeneratedByMonomialsAt_idealAdd (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {π : IdealSheaf vk K} {S : Subalgebra vk.integer K}
    (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf vk K} {T₁ T₂ : Set K} (h₁ : IsGeneratedByMonomialsAt X π I S T₁)
    (h₂ : IsGeneratedByMonomialsAt X π J S T₂) : IsGeneratedByMonomialsAt X π (idealAdd I J) S (T₁ ∪ T₂) :=
  ⟨Set.union_subset h₁.1 h₂.1, isGeneratedAt_idealAdd L hX hS hb h₁.2 h₂.2⟩

theorem isGeneratedByMonomialsAt_idealPow (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {π : IdealSheaf vk K} {S : Subalgebra vk.integer K}
    (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf vk K} {m : K} (h : IsGeneratedByMonomialsAt X π I S {m}) {n : ℕ}
    (hn : 0 < n) : IsGeneratedByMonomialsAt X π (idealPow I n) S {m ^ n} :=
  ⟨Set.singleton_subset_iff.2 (pow_mem_monomials (h.1 rfl) n hn), isGeneratedAt_idealPow L hX hS hb h.2 n⟩

theorem exists_isGeneratedByMonomialsAt_of_isPrincipalAt (C : LogTaylorCalculus vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s J : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {S : Subalgebra vk.integer K} (hS : S ∈ normalizedBlowup F.X s) (hp : IsPrincipalAt (pullback F.X J) S) : ∃ m, IsGeneratedByMonomialsAt F.X F.π J S {m} := by
  obtain ⟨m, hm, e, -⟩ := C.cn.pr_mono hs hJ hS hp
  exact ⟨m, Set.singleton_subset_iff.2 hm, e⟩

theorem integralClosureIdeal_span (R : Subalgebra vk.integer K) (T : Set K) : integralClosureIdeal R (span R T) = integralClosureIdeal R T := by
  unfold integralClosureIdeal span
  simp only [Submodule.span_eq]

theorem isPointOfLogBlowup_of_isGeneratedByMonomialsAt (C : LogTaylorCalculus vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s s' : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    {w : SeminormPoint vk K} (hw : w ∈ F.tube F.X) {R S : Subalgebra vk.integer K} (hR : IsCenterOnModel F s w R) (hS : IsCenterOnModel F s' w S)
    (hd : Dominates S R) {T : Set K} (hT : IsGeneratedByMonomialsAt F.X F.π s' R T) : IsPointOfLogBlowup (pullback F.X F.π) R S :=
  C.lb.mono hs hs' hw hR hS hd hT.1 (by rw [hT.2, integralClosureIdeal_span])

theorem map_mem_monomials_pullbackIdeal (L : AlgebraicLemmas vk) (i : K →ₐ[k] K') {j j' : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K' j'}
    (hpp : BoundaryIdealIsPrincipal F) (hXd : ∀ R' ∈ F'.X, ∃ R ∈ F.X, Dominates R' (R.map (i.restrictScalars vk.integer)))
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullbackIdeal i F.X F.π R') {x R : Subalgebra vk.integer K} (hR : R ∈ F.X) (hx : CommutativeAlgebra.IsLocalSubalgebra x)
    (hxR : Dominates x R) {g : K} (hg : g ∈ monomials (pullback F.X F.π) x) {S R' : Subalgebra vk.integer K'} (hR' : R' ∈ F'.X)
    (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hSR' : Dominates S R') (hSx : Dominates S (x.map (i.restrictScalars vk.integer))) :
    i g ∈ monomials (pullback F'.X F'.π) S := by
  obtain ⟨p, hp⟩ := hpp R hR
  have hpx : pullback F.X F.π x = span x {p} := pullback_eq_span_of_dominates L F.var hR hp hx hxR
  obtain ⟨R₁, hR₁, hR'd⟩ := hXd R' hR'
  have e1 : pullback F'.X F'.π S = span S {i p} := by
    rw [pullback_congr hπ]
    exact pullback_pullbackIdeal_eq_span_singleton L i F.var F'.var hR hx hxR hpx hR₁ hR' hR'd hS hSR' hSx
  have hxS : ∀ r ∈ x, i r ∈ S := fun r hr => hSx.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  have hp' : p ∈ pullback F.X F.π x := by
    rw [hpx]
    exact Submodule.subset_span rfl
  obtain ⟨hpxx, n, hn⟩ := hg.2.2 hp'
  obtain ⟨r, hr, e⟩ := mem_span_singleton_iff.1 hn
  exact mem_monomials_of_mem_radical_span e1 (hxS g hg.1) ((map_ne_zero_iff i i.toRingHom.injective).2 hg.2.1)
    ⟨hxS p hpxx, n, mem_span_singleton_iff.2 ⟨i r, hxS r hr, by rw [← map_pow, e, map_mul]⟩⟩

theorem isGeneratedByMonomialsAt_pullbackIdeal (L : AlgebraicLemmas vk) (i : K →ₐ[k] K') {j j' : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K' j'}
    (hpp : BoundaryIdealIsPrincipal F) (hXd : ∀ R' ∈ F'.X, ∃ R ∈ F.X, Dominates R' (R.map (i.restrictScalars vk.integer)))
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullbackIdeal i F.X F.π R') {x R : Subalgebra vk.integer K} (hR : R ∈ F.X) (hx : CommutativeAlgebra.IsLocalSubalgebra x)
    (hxR : Dominates x R) {J : IdealSheaf vk K} {g : K} (hg : IsGeneratedByMonomialsAt F.X F.π J x {g}) {S R' : Subalgebra vk.integer K'} (hR' : R' ∈ F'.X)
    (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hSR' : Dominates S R') (hSx : Dominates S (x.map (i.restrictScalars vk.integer))) :
    IsGeneratedByMonomialsAt F'.X F'.π (pullbackIdeal i F.X J) S {i g} := by
  obtain ⟨R₁, hR₁, hR'd⟩ := hXd R' hR'
  exact ⟨Set.singleton_subset_iff.2 (map_mem_monomials_pullbackIdeal L i hpp hXd hπ hR hx hxR (hg.1 rfl) hR' hS hSR' hSx),
    pullback_pullbackIdeal_eq_span_singleton L i F.var F'.var hR hx hxR hg.2 hR₁ hR' hR'd hS hSR' hSx⟩

end

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
