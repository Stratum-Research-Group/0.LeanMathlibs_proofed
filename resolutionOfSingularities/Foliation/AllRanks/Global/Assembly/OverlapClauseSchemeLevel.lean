import Foliation.AllRanks.Global.Assembly.GluedModelMapsAgree
import Foliation.AllRanks.Global.Assembly.OverlapClauseStatements

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.AllRanks.Global.Assembly

open Statement CompleteModels Curves.GaloisCharts

theorem localization_eq_of_same_glued_point (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ}
    (A : Fin s → Subalgebra k K) (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : ∀ j, Spec (.of (A j)) ⟶ W)
    (pW : W ⟶ Spec (.of k)) (φ : W.functionField →+* K) (hgl : IsGluedSchemeOfModel k A W ι pW φ) (j j' : Fin s)
    (y : Spec (.of (A j))) (y' : Spec (.of (A j'))) (h : ι j y = ι j' y') :
    localizationSet k (A j) y.asIdeal = localizationSet k (A j') y'.asIdeal := by
  obtain ⟨-, -, -, -, -, -, -, hpt, -⟩ := hgl
  rw [← hpt j y, ← hpt j' y', h]

theorem schemeOverlapClause_pair (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ}
    (A : Fin s → Subalgebra k K) (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : ∀ j, Spec (.of (A j)) ⟶ W)
    (pW : W ⟶ Spec (.of k)) (φ : W.functionField →+* K) (hgl : IsGluedSchemeOfModel k A W ι pW φ) (j j' : Fin s)
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B'] (S : Subring B) (S' : Subring B')
    (ψ : A j →+* S) (ψ' : A j' →+* S')
    (hOV : ∀ (p : Ideal B) (p' : Ideal B'), p.IsPrime → p'.IsPrime →
        localizationSet k (A j) ((p.comap S.subtype).comap ψ) = localizationSet k (A j') ((p'.comap S'.subtype).comap ψ') →
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (a : B →ₐ[k] C) (a' : B' →ₐ[k] C) (m : Ideal C),
          Algebra.FiniteType k C ∧ a.toRingHom.Etale ∧ a'.toRingHom.Etale ∧
          m.IsPrime ∧ m.comap a = p ∧ m.comap a' = p' ∧
          ∃ (Om : Type u) (_ : Field Om) (ρ : K →+* Om) (γ : C →+* Om), Function.Injective γ ∧
            (∀ z : A j, γ (a ((ψ z : S) : B)) = ρ (z : K)) ∧
            (∀ z : A j', γ (a' ((ψ' z : S') : B')) = ρ (z : K)))
    (q : Spec (.of B)) (q' : Spec (.of B'))
    (hq : (Spec.map (CommRingCat.ofHom S.subtype) ≫ Spec.map (CommRingCat.ofHom ψ) ≫ ι j) q =
      (Spec.map (CommRingCat.ofHom S'.subtype) ≫ Spec.map (CommRingCat.ofHom ψ') ≫ ι j') q') :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (a : B →ₐ[k] C) (a' : B' →ₐ[k] C) (m : Spec (.of C)),
      Algebra.FiniteType k C ∧ a.toRingHom.Etale ∧ a'.toRingHom.Etale ∧
      Spec.map (CommRingCat.ofHom a.toRingHom) m = q ∧ Spec.map (CommRingCat.ofHom a'.toRingHom) m = q' ∧
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.map (CommRingCat.ofHom S.subtype) ≫
          Spec.map (CommRingCat.ofHom ψ) ≫ ι j =
        Spec.map (CommRingCat.ofHom a'.toRingHom) ≫ Spec.map (CommRingCat.ofHom S'.subtype) ≫
          Spec.map (CommRingCat.ofHom ψ') ≫ ι j' := by
  have hloc := localization_eq_of_same_glued_point k A W ι pW φ hgl j j'
    (Spec.map (CommRingCat.ofHom ψ) (Spec.map (CommRingCat.ofHom S.subtype) q))
    (Spec.map (CommRingCat.ofHom ψ') (Spec.map (CommRingCat.ofHom S'.subtype) q')) hq
  obtain ⟨C, iC1, iC2, a, a', m, hft, het, het', hm, hmp, hmp', Om, iO, ρ, γ, hγ, hb, hb'⟩ :=
    hOV q.asIdeal q'.asIdeal q.isPrime q'.isPrime hloc
  refine ⟨C, iC1, iC2, a, a', ⟨m, hm⟩, hft, het, het', PrimeSpectrum.ext hmp, PrimeSpectrum.ext hmp', ?_⟩
  have := glued_maps_agree_of_injective k A W ι pW φ hgl j j' ((a.toRingHom.comp S.subtype).comp ψ)
    ((a'.toRingHom.comp S'.subtype).comp ψ') ρ γ hγ hb hb'
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using this

theorem schemeOverlapClause_family (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] {s2 : ℕ}
    (A2 : Fin s2 → Subalgebra k K) (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ιW : ∀ j, Spec (.of (A2 j)) ⟶ W)
    (pW : W ⟶ Spec (.of k)) (φ : W.functionField →+* K) (hgl : IsGluedSchemeOfModel k A2 W ιW pW φ)
    {ι : Type u} (j : ι → Fin s2) (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    (G : ι → Type u) [∀ i, CommGroup (G i)] [∀ i, MulSemiringAction (G i) (B i)]
    (ψ : ∀ i, A2 (j i) →+* FixedPoints.subring (B i) (G i))
    (hOV : ∀ (i i' : ι) (p : Ideal (B i)) (p' : Ideal (B i')), p.IsPrime → p'.IsPrime →
        localizationSet k (A2 (j i)) ((p.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ i)) =
          localizationSet k (A2 (j i')) ((p'.comap (FixedPoints.subring (B i') (G i')).subtype).comap (ψ i')) →
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (a : B i →ₐ[k] C) (a' : B i' →ₐ[k] C) (m : Ideal C),
          Algebra.FiniteType k C ∧ a.toRingHom.Etale ∧ a'.toRingHom.Etale ∧
          m.IsPrime ∧ m.comap a = p ∧ m.comap a' = p' ∧
          ∃ (Om : Type u) (_ : Field Om) (ρ : K →+* Om) (γ : C →+* Om), Function.Injective γ ∧
            (∀ z : A2 (j i), γ (a ((ψ i z : FixedPoints.subring (B i) (G i)) : B i)) = ρ (z : K)) ∧
            (∀ z : A2 (j i'), γ (a' ((ψ i' z : FixedPoints.subring (B i') (G i')) : B i')) = ρ (z : K))) :
    ∀ (i i' : ι) (q : Spec (.of (B i))) (q' : Spec (.of (B i'))),
      (Spec.map (CommRingCat.ofHom (FixedPoints.subring (B i) (G i)).subtype) ≫
          (fun i => Spec.map (CommRingCat.ofHom (ψ i)) ≫ ιW (j i)) i) q =
        (Spec.map (CommRingCat.ofHom (FixedPoints.subring (B i') (G i')).subtype) ≫
          (fun i => Spec.map (CommRingCat.ofHom (ψ i)) ≫ ιW (j i)) i') q' →
      ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (a : B i →ₐ[k] C) (a' : B i' →ₐ[k] C) (m : Spec (.of C)),
        Algebra.FiniteType k C ∧ a.toRingHom.Etale ∧ a'.toRingHom.Etale ∧
        Spec.map (CommRingCat.ofHom a.toRingHom) m = q ∧ Spec.map (CommRingCat.ofHom a'.toRingHom) m = q' ∧
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (FixedPoints.subring (B i) (G i)).subtype) ≫
              (fun i => Spec.map (CommRingCat.ofHom (ψ i)) ≫ ιW (j i)) i =
          Spec.map (CommRingCat.ofHom a'.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (FixedPoints.subring (B i') (G i')).subtype) ≫
              (fun i => Spec.map (CommRingCat.ofHom (ψ i)) ≫ ιW (j i)) i' :=
  fun i i' q q' hq => schemeOverlapClause_pair k A2 W ιW pW φ hgl (j i) (j i') _ _ (ψ i) (ψ i') (hOV i i') q q' hq

end Foliation.AllRanks.Global.Assembly
