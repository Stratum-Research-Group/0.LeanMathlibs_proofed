import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.UnitGeneralization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescent
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescentSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.SncAtLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.SncOfRadicalEq
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.RadicalSpans
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.radicalIn_spanIn (R : Subalgebra k K) (T : Set K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R T := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [Submodule.span_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.radical_span_singleton_eq_of_forall_prime {A : Type*} [CommRing A] (a b : A)
    (h : ∀ P : Ideal A, P.IsPrime → (a ∈ P ↔ b ∈ P)) :
    (Ideal.span {a}).radical = (Ideal.span {b}).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, Ideal.span_singleton_le_iff_mem]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(h P h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h P h2).2 h1, h2⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.snc_of_good_principal_boundary (k : Type u) [CommRing k] [IsNoetherianRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.SncOfPrincipalBoundary.{u} k := by
  classical
  intro K _ _ S _ M ι B x hgood U f hx _hf hcol π hπ
  obtain ⟨hreg, m, z, hspan, hdim, σ, hσ, hcolz⟩ := hgood
  set e : S.presheaf.stalk x ≃+* M.point x := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkEquivImage M x with he
  have heK : ∀ a, ((e a : M.point x) : K) = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom a) := fun a => rfl
  have : IsRegularLocalRing (M.point x) := IsRegularLocalRing.of_ringEquiv e
  set zR : Fin m → M.point x := fun i => e (z i) with hzR
  have hspanR : Ideal.span (Set.range zR) = maximalIdeal (M.point x) := by
    have h1 : Ideal.map (e : S.presheaf.stalk x →+* M.point x) (Ideal.span (Set.range z)) =
        Ideal.span (Set.range zR) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hspan]
    ext a
    rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  have hdimR : ringKrullDim (M.point x) = m := by
    rw [← ringKrullDim_eq_of_ringEquiv e, hdim]
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal zR hspanR hdimR
  have : Finite {n : ι // x ∈ B n} := Finite.of_injective σ hσ
  set eq := Finite.equivFin {n : ι // x ∈ B n} with heq
  set s := Nat.card {n : ι // x ∈ B n}
  have hj : Function.Injective (fun l : Fin s => σ (eq.symm l)) := hσ.comp eq.symm.injective
  have hPs := _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_comp_injective zR hP _ hj
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal.SimpleNormalCrossingsLocalRing.isSncAt_of_radicalIn_eq_radicalIn_prod π (M.point x) s _ hPs ?_, _, hπ⟩
  have hprimes : ∀ P : Ideal (M.point x), P.IsPrime →
      (e (S.presheaf.germ U.1 x hx f) ∈ P ↔ (∏ l, zR (σ (eq.symm l))) ∈ P) := by
    intro P hPp
    have : (P.comap (e : S.presheaf.stalk x →+* M.point x)).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨x', h, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.exists_generization_isUnit_iff S x (P.comap (e : S.presheaf.stalk x →+* M.point x))
    have memP : ∀ a, e a ∈ P ↔ ¬ IsUnit (S.presheaf.stalkSpecializes h a) := fun a => by
      rw [hu, not_not]; rfl
    rw [memP, hcol x' h, Ideal.IsPrime.prod_mem_iff]
    simp only [Finset.mem_univ, true_and, hzR, memP, ← hcolz]
    constructor
    · rintro ⟨n, hn, hn'⟩
      exact ⟨eq ⟨n, hn⟩, by simpa using hn'⟩
    · rintro ⟨l, hl⟩
      exact ⟨_, (eq.symm l).2, hl⟩
  rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.radicalIn_spanIn, ← heK]
  ext g
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal.SimpleNormalCrossingsLocalRing.mem_radicalIn_singleton_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal.SimpleNormalCrossingsLocalRing.mem_radicalIn_singleton_iff,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.radical_span_singleton_eq_of_forall_prime _ _ hprimes]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.RadicalSpans
