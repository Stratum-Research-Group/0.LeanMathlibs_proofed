import Desingularization.SemistableReduction.LocalDominatingModels.MonomialGenerators
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.MonomialsRadical
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGeneratedBy_mulIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {S : Subalgebra k K} (hS : BirationalAlgebra.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Desingularization.LogRegularModels.Dominates S R) {I J : Desingularization.LogRegularModels.IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedBy X I S T₁) (h₂ : IsGeneratedBy X J S T₂) :
    IsGeneratedBy X (mulIdeal I J) S (T₁ * T₂) := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := J)).1]
  unfold mulIdeal
  rw [h₁, h₂, spanIn_mul_spanIn]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGeneratedBy_addIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {S : Subalgebra k K} (hS : BirationalAlgebra.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Desingularization.LogRegularModels.Dominates S R) {I J : Desingularization.LogRegularModels.IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedBy X I S T₁) (h₂ : IsGeneratedBy X J S T₂) :
    IsGeneratedBy X (addIdeal I J) S (T₁ ∪ T₂) := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := J)).2.1]
  unfold addIdeal
  rw [h₁, h₂, spanIn_union_spanIn]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGeneratedBy_powIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {S : Subalgebra k K} (hS : BirationalAlgebra.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Desingularization.LogRegularModels.Dominates S R) {I : Desingularization.LogRegularModels.IdealSheaf k K} {m : K} (h : IsGeneratedBy X I S {m}) (n : ℕ) :
    IsGeneratedBy X (powIdeal I n) S {m ^ n} := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := I)).2.2 n]
  unfold powIdeal Desingularization.LogRegularModels.spanIn
  rw [h]
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalAlgebra.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Desingularization.LogRegularModels.Dominates S R) {I J : Desingularization.LogRegularModels.IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsMonomialGenerators X π I S T₁)
    (h₂ : IsMonomialGenerators X π J S T₂) : IsMonomialGenerators X π (mulIdeal I J) S (T₁ * T₂) := by
  refine ⟨?_, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGeneratedBy_mulIdeal L hX hS hb h₁.2 h₂.2⟩
  intro f hf
  obtain ⟨a, ha, b, hb', rfl⟩ := Set.mem_mul.1 hf
  exact mul_mem_monomials (h₁.1 ha) (h₂.1 hb')

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_addIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalAlgebra.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Desingularization.LogRegularModels.Dominates S R) {I J : Desingularization.LogRegularModels.IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsMonomialGenerators X π I S T₁)
    (h₂ : IsMonomialGenerators X π J S T₂) : IsMonomialGenerators X π (addIdeal I J) S (T₁ ∪ T₂) :=
  ⟨Set.union_subset h₁.1 h₂.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGeneratedBy_addIdeal L hX hS hb h₁.2 h₂.2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalAlgebra.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Desingularization.LogRegularModels.Dominates S R) {I : Desingularization.LogRegularModels.IdealSheaf k K} {m : K} (h : IsMonomialGenerators X π I S {m}) {n : ℕ}
    (hn : 0 < n) : IsMonomialGenerators X π (powIdeal I n) S {m ^ n} :=
  ⟨Set.singleton_subset_iff.2 (pow_mem_monomials (h.1 rfl) n hn), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGeneratedBy_powIdeal L hX hS hb h.2 n⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isMonomialGenerators_singleton_of_isPrincipalAt (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {S : Subalgebra k K} (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X J) S) : ∃ m, IsMonomialGenerators F.X F.π J S {m} := by
  obtain ⟨m, hm, e, -⟩ := C.cn.pr_mono hs hJ hS hp
  exact ⟨m, Set.singleton_subset_iff.2 hm, e⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogBlowupPoint_of_isMonomialGenerators (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) {R S : Subalgebra k K} (hR : IsCenterOnNormalizedBlowup F s w R) (hS : IsCenterOnNormalizedBlowup F s' w S)
    (hd : Desingularization.LogRegularModels.Dominates S R) {T : Set K} (hT : IsMonomialGenerators F.X F.π s' R T) : IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R S :=
  C.lb.mono hs hs' hw hR hS hd hT.1 (by rw [hT.2, integralClosureIdeal_spanIn])

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.map_mem_monomials_of_dominates_map (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (i : K →ₐ[k] K') {j j' : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j'}
    (hpp : IsPrincipalUniformizer F) (hXd : ∀ R' ∈ F'.X, ∃ R ∈ F.X, Desingularization.LogRegularModels.Dominates R' (R.map i))
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullAlong i F.X F.π R') {x R : Subalgebra k K} (hR : R ∈ F.X) (hx : BirationalAlgebra.IsLocalSubalgebra x)
    (hxR : Desingularization.LogRegularModels.Dominates x R) {g : K} (hg : g ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) x) {S R' : Subalgebra k K'} (hR' : R' ∈ F'.X)
    (hS : BirationalAlgebra.IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R') (hSx : Desingularization.LogRegularModels.Dominates S (x.map i)) :
    i g ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) S := by
  obtain ⟨p, hp⟩ := hpp R hR
  have hpx : Desingularization.LogRegularModels.pullback F.X F.π x = Desingularization.LogRegularModels.spanIn x {p} := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_eq_spanIn_singleton_of_dominates L F.var hR hp hx hxR
  obtain ⟨R₁, hR₁, hR'd⟩ := hXd R' hR'
  have e1 : Desingularization.LogRegularModels.pullback F'.X F'.π S = Desingularization.LogRegularModels.spanIn S {i p} := by
    rw [pullback_congr hπ]
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_singleton L i F.var F'.var hR hx hxR hpx hR₁ hR' hR'd hS hSR' hSx
  have hxS : ∀ r ∈ x, i r ∈ S := fun r hr => hSx.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  have hp' : p ∈ Desingularization.LogRegularModels.pullback F.X F.π x := by rw [hpx]; exact Submodule.subset_span rfl
  obtain ⟨hpxx, n, hn⟩ := hg.2.2 hp'
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  refine mem_monomials_of_mem_radical e1 (hxS g hg.1) ((map_ne_zero_iff i i.toRingHom.injective).2 hg.2.1)
    ⟨hxS p hpxx, n, mem_spanIn_singleton_iff.2 ⟨i r, hxS r hr, by rw [← map_pow, e, map_mul]⟩⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_pullAlong (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (i : K →ₐ[k] K') {j j' : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j'}
    (hpp : IsPrincipalUniformizer F) (hXd : ∀ R' ∈ F'.X, ∃ R ∈ F.X, Desingularization.LogRegularModels.Dominates R' (R.map i))
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullAlong i F.X F.π R') {x R : Subalgebra k K} (hR : R ∈ F.X) (hx : BirationalAlgebra.IsLocalSubalgebra x)
    (hxR : Desingularization.LogRegularModels.Dominates x R) {J : Desingularization.LogRegularModels.IdealSheaf k K} {g : K} (hg : IsMonomialGenerators F.X F.π J x {g}) {S R' : Subalgebra k K'} (hR' : R' ∈ F'.X)
    (hS : BirationalAlgebra.IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R') (hSx : Desingularization.LogRegularModels.Dominates S (x.map i)) :
    IsMonomialGenerators F'.X F'.π (pullAlong i F.X J) S {i g} := by
  obtain ⟨R₁, hR₁, hR'd⟩ := hXd R' hR'
  exact ⟨Set.singleton_subset_iff.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.map_mem_monomials_of_dominates_map L i hpp hXd hπ hR hx hxR (hg.1 rfl) hR' hS hSR' hSx),
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_singleton L i F.var F'.var hR hx hxR hg.2 hR₁ hR' hR'd hS hSR' hSx⟩
end

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
