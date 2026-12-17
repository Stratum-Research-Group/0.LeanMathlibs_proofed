import Mathlib
import Foliation.Curves.GaloisCharts.SeparatedModelOpenImmersions
import Foliation.Compat.FiniteGeneration.AwayLocalizationCoverOpenImmersion
import Foliation.Compat.FiniteGeneration.SubringAtlasLocallyDirected
import Foliation.Compat.FiniteGeneration.SubringAtlasIntegral
import Foliation.Compat.FiniteGeneration.SubringAtlasSeparated
import Foliation.Compat.FiniteGeneration.SubringAtlasFiniteType

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement.CompleteModels Foliation.Compat.FiniteGeneration

universe u

namespace Foliation.Curves.GaloisCharts

structure SeparatedModelData (k K : Type u) [Field k] [Field K] [Algebra k K] (s : ℕ) where
  chartAlgebra : Fin s → Subalgebra k K
  isModelData : IsModelData k chartAlgebra
  isSeparatedModel : IsSeparatedModel k chartAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ}

theorem subalgebra_toSubring_sup (a b : Subalgebra k K) : (a ⊔ b).toSubring = a.toSubring ⊔ b.toSubring := by
  apply le_antisymm
  · let P : Subalgebra k K :=
      { a.toSubring ⊔ b.toSubring with
        algebraMap_mem' := fun r => (le_sup_left : a.toSubring ≤ _) (a.algebraMap_mem r) }
    have : a ⊔ b ≤ P := sup_le (fun x hx => (le_sup_left : a.toSubring ≤ _) hx)
      (fun x hx => (le_sup_right : b.toSubring ≤ _) hx)
    exact fun x hx => this hx
  · exact sup_le (fun x hx => (le_sup_left : a ≤ a ⊔ b) hx) (fun x hx => (le_sup_right : b ≤ a ⊔ b) hx)

section LocLemmas
open Compat.FiniteGeneration

variable {K' : Type u} [Field K']

theorem mem_primeExtension_iff_eq_zero_or_inv_not_mem_localizationSubring (A U : Subring K') (P : Ideal A) [hP : P.IsPrime] (hU : U ≤ localizationSubring A P) (x : U) :
    x ∈ primeExtension A U P hU ↔ ((x : K') = 0 ∨ (x : K')⁻¹ ∉ localizationSubring A P) := by
  constructor
  · rintro ⟨t, ht, a, ha, hta⟩
    by_cases hx : (x : K') = 0
    · exact Or.inl hx
    · right
      rintro ⟨r, hr, hrx⟩
      have he : (⟨_, hrx⟩ : A) * a = r * t := by
        apply Subtype.ext
        simp only [MulMemClass.coe_mul]
        rw [← hta]; field_simp
      have : r * t ∈ P := he ▸ P.mul_mem_left _ ha
      exact (hP.mem_or_mem this).elim hr ht
  · intro h
    obtain ⟨t, ht, htx⟩ := hU x.2
    by_cases ha : (⟨_, htx⟩ : A) ∈ P
    · exact ⟨t, ht, _, ha, rfl⟩
    · exfalso
      have hx0 : (x : K') ≠ 0 := by
        intro hx0
        apply ha
        have : (⟨_, htx⟩ : A) = 0 := Subtype.ext (by simp [hx0])
        rw [this]; exact P.zero_mem
      rcases h with h | h
      · exact hx0 h
      · apply h
        refine ⟨⟨_, htx⟩, ha, ?_⟩
        have : (t : K') * x * (x : K')⁻¹ = t := by field_simp
        rw [this]; exact t.2

end LocLemmas

namespace SeparatedModelData

variable (D : SeparatedModelData k K s)

def subringAtlas : SubringAtlas K s where
  subring S := (subalgebraSupOver D.chartAlgebra S).toSubring
  isAwayLocalizationCover S T h := subalgebraSupOver_isAwayLocalizationCover D.chartAlgebra D.isModelData D.isSeparatedModel S T h
  subring_union S T := by
    classical
    change (subalgebraSupOver D.chartAlgebra (S.union T)).toSubring = (subalgebraSupOver D.chartAlgebra S).toSubring ⊔ (subalgebraSupOver D.chartAlgebra T).toSubring
    rw [← subalgebra_toSubring_sup]
    unfold subalgebraSupOver NonemptyFinSubset.union
    congr 1
    convert Finset.sup_union (f := D.chartAlgebra)

instance instIsOpenImmersionSubringAtlasMap (S T : NonemptyFinSubset s) (h : S ⟶ T) : IsOpenImmersion (D.subringAtlas.specDiagram.map h) :=
  openImmersionOfAwayLocalizationCover K _ _ (D.subringAtlas.isAwayLocalizationCover S T h.le)

instance instIsLocallyDirectedSubringAtlasForget : (D.subringAtlas.specDiagram ⋙ Scheme.forget).IsLocallyDirected := specDiagramLocallyDirected K s D.subringAtlas

instance instIsIntegralGluedScheme : AlgebraicGeometry.IsIntegral D.subringAtlas.glued := gluedIsIntegral K s D.subringAtlas ⟨⟨{⟨0, D.isModelData.1⟩}, Finset.singleton_nonempty _⟩⟩

def singletonNonemptyFinSubset (j : Fin s) : NonemptyFinSubset s := ⟨{j}, Finset.singleton_nonempty j⟩

theorem mem_chartRing_singletonNonemptyFinSubset_iff (j : Fin s) (x : K) : x ∈ D.subringAtlas.subring (singletonNonemptyFinSubset j) ↔ x ∈ D.chartAlgebra j := by
  change x ∈ ({j} : Finset (Fin s)).sup D.chartAlgebra ↔ _
  rw [Finset.sup_singleton]

def chartRingSingletonEquiv (j : Fin s) : D.subringAtlas.subring (singletonNonemptyFinSubset j) ≃+* D.chartAlgebra j where
  toFun x := ⟨x.1, (D.mem_chartRing_singletonNonemptyFinSubset_iff j x.1).1 x.2⟩
  invFun x := ⟨x.1, (D.mem_chartRing_singletonNonemptyFinSubset_iff j x.1).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def specToSingletonChart (j : Fin s) : Spec (.of (D.chartAlgebra j)) ⟶ D.subringAtlas.specDiagram.obj (singletonNonemptyFinSubset j) :=
  Spec.map (CommRingCat.ofHom (D.chartRingSingletonEquiv j).toRingHom)

noncomputable def specToGlued (j : Fin s) : Spec (.of (D.chartAlgebra j)) ⟶ D.subringAtlas.glued :=
  D.specToSingletonChart j ≫ colimit.ι D.subringAtlas.specDiagram (singletonNonemptyFinSubset j)

noncomputable def gluedToSpecBase : D.subringAtlas.glued ⟶ Spec (.of k) :=
  D.subringAtlas.toSpec (algebraMap k K) (fun S a => (subalgebraSupOver D.chartAlgebra S).algebraMap_mem a)

instance instIsIsoOfHomChartRingSingletonEquiv (j : Fin s) : IsIso (CommRingCat.ofHom (D.chartRingSingletonEquiv j).toRingHom) := (D.chartRingSingletonEquiv j).toCommRingCatIso.isIso_hom

instance instIsIsoSpecToSingletonChart (j : Fin s) : IsIso (D.specToSingletonChart j) :=
  inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (D.chartRingSingletonEquiv j).toRingHom)))

instance instIsOpenImmersionChartInclusion (j : Fin s) : IsOpenImmersion (D.specToGlued j) := by
  unfold specToGlued; infer_instance

theorem specToGlued_apply (j : Fin s) (y : Spec (.of (D.chartAlgebra j))) :
    D.specToGlued j y = colimit.ι D.subringAtlas.specDiagram (singletonNonemptyFinSubset j) (D.specToSingletonChart j y) := by
  unfold specToGlued; rw [Scheme.Hom.comp_apply]

theorem exists_mem_range_specToGlued (w : D.subringAtlas.glued) : ∃ j, w ∈ Set.range ⇑(D.specToGlued j) := by
  obtain ⟨S, xS, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective D.subringAtlas.specDiagram w
  obtain ⟨j, hj⟩ := S.2
  have hS : S ⟶ singletonNonemptyFinSubset j := homOfLE (show ({j} : Finset (Fin s)) ⊆ S.1 from Finset.singleton_subset_iff.2 hj)
  refine ⟨j, inv (D.specToSingletonChart j) (D.subringAtlas.specDiagram.map hS xS), ?_⟩
  rw [specToGlued_apply, ← Scheme.Hom.comp_apply (inv (D.specToSingletonChart j)) (D.specToSingletonChart j), IsIso.inv_hom_id]
  change colimit.ι D.subringAtlas.specDiagram (singletonNonemptyFinSubset j) (D.subringAtlas.specDiagram.map hS xS) = _
  rw [← Scheme.Hom.comp_apply, colimit.w]

abbrev singletonChartPrime (j : Fin s) (y : Spec (.of (D.chartAlgebra j))) : Ideal (D.subringAtlas.subring (singletonNonemptyFinSubset j)) := y.asIdeal.comap (D.chartRingSingletonEquiv j).toRingHom

instance instIsPrimeSingletonChartPrime (j : Fin s) (y : Spec (.of (D.chartAlgebra j))) : (D.singletonChartPrime j y).IsPrime :=
  haveI := y.isPrime; Ideal.comap_isPrime _ _

theorem lsub_singletonChartPrime_eq_localizationSet (j : Fin s) (y : Spec (.of (D.chartAlgebra j))) :
    (localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j)) (D.singletonChartPrime j y) : Set K) = localizationSet k (D.chartAlgebra j) y.asIdeal := by
  ext z
  constructor
  · rintro ⟨t, ht, htz⟩
    have ht0 : (t : K) ≠ 0 := by
      intro h0
      apply ht
      rw [show t = 0 from Subtype.ext h0]
      exact Ideal.zero_mem _
    refine ⟨D.chartRingSingletonEquiv j ⟨_, htz⟩, D.chartRingSingletonEquiv j t, ht, ?_⟩
    change z = (t : K) * z / (t : K)
    field_simp
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨(D.chartRingSingletonEquiv j).symm b, ?_, ?_⟩
    · change D.chartRingSingletonEquiv j ((D.chartRingSingletonEquiv j).symm b) ∉ y.asIdeal
      rw [RingEquiv.apply_symm_apply]; exact hb
    · have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        rw [show b = 0 from Subtype.ext h0]
        exact Ideal.zero_mem _
      change (b : K) * ((a : K) / (b : K)) ∈ D.subringAtlas.subring (singletonNonemptyFinSubset j)
      rw [mul_div_cancel₀ _ hb0]
      exact (D.mem_chartRing_singletonNonemptyFinSubset_iff j _).2 a.2

theorem specToSingletonChart_asIdeal (j : Fin s) (y : Spec (.of (D.chartAlgebra j))) : (D.specToSingletonChart j y).asIdeal = D.singletonChartPrime j y := rfl

theorem specToGlued_eq_of_localizationSet_eq (j j' : Fin s) (y : Spec (.of (D.chartAlgebra j))) (y' : Spec (.of (D.chartAlgebra j')))
    (h : localizationSet k (D.chartAlgebra j) y.asIdeal = localizationSet k (D.chartAlgebra j') y'.asIdeal) : D.specToGlued j y = D.specToGlued j' y' := by
  classical
  open Compat.FiniteGeneration in
  let P : NonemptyFinSubset s := (singletonNonemptyFinSubset j).union (singletonNonemptyFinSubset j')
  have hPj : P ⟶ singletonNonemptyFinSubset j := homOfLE Finset.subset_union_left
  have hPj' : P ⟶ singletonNonemptyFinSubset j' := homOfLE Finset.subset_union_right
  have hL : (localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j)) (D.singletonChartPrime j y) : Set K) =
      localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j')) (D.singletonChartPrime j' y') := by
    rw [D.lsub_singletonChartPrime_eq_localizationSet, D.lsub_singletonChartPrime_eq_localizationSet, h]
  have hself : ∀ (R : Subring K) (Q : Ideal R) [Q.IsPrime], R ≤ localizationSubring R Q := fun R Q _ x hx =>
    ⟨1, Q.ne_top_iff_one.1 (Ideal.IsPrime.ne_top ‹_›), by simpa using hx⟩
  have hU : D.subringAtlas.subring P ≤ localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j)) (D.singletonChartPrime j y) := by
    rw [D.subringAtlas.subring_union]
    refine sup_le (hself _ _) fun x hx => ?_
    change x ∈ (localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j)) (D.singletonChartPrime j y) : Set K)
    rw [hL]; exact hself _ _ hx
  have hU' : D.subringAtlas.subring P ≤ localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j')) (D.singletonChartPrime j' y') := by
    rw [D.subringAtlas.subring_union]
    refine sup_le (fun x hx => ?_) (hself _ _)
    change x ∈ (localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j')) (D.singletonChartPrime j' y') : Set K)
    rw [← hL]; exact hself _ _ hx
  have hq : primeExtension _ _ _ hU = primeExtension _ _ _ hU' := by
    ext x
    rw [mem_primeExtension_iff_eq_zero_or_inv_not_mem_localizationSubring, mem_primeExtension_iff_eq_zero_or_inv_not_mem_localizationSubring]
    change _ ∨ _ ∉ (localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j)) (D.singletonChartPrime j y) : Set K) ↔
      _ ∨ _ ∉ (localizationSubring (D.subringAtlas.subring (singletonNonemptyFinSubset j')) (D.singletonChartPrime j' y') : Set K)
    rw [hL]
  let q : D.subringAtlas.specDiagram.obj P := (⟨primeExtension _ _ _ hU, inferInstance⟩ : PrimeSpectrum (D.subringAtlas.subring P))
  have h1 : D.subringAtlas.specDiagram.map hPj q = D.specToSingletonChart j y := by
    apply PrimeSpectrum.ext
    exact comap_primeExtension le_rfl (D.subringAtlas.subring_le_of_le hPj.le) (D.singletonChartPrime j y) (D.singletonChartPrime j y)
      (Ideal.ext fun _ => Iff.rfl) hU
  have h2 : D.subringAtlas.specDiagram.map hPj' q = D.specToSingletonChart j' y' := by
    apply PrimeSpectrum.ext
    have := comap_primeExtension le_rfl (D.subringAtlas.subring_le_of_le hPj'.le) (D.singletonChartPrime j' y') (D.singletonChartPrime j' y')
      (Ideal.ext fun _ => Iff.rfl) hU'
    rw [← hq] at this
    exact this
  rw [D.specToGlued_apply, D.specToGlued_apply, ← h1, ← h2, ← Scheme.Hom.comp_apply, colimit.w, ← Scheme.Hom.comp_apply,
    colimit.w]

theorem specToGlued_comp_gluedToSpecBase (j : Fin s) : D.specToGlued j ≫ D.gluedToSpecBase = Spec.map (CommRingCat.ofHom (algebraMap k (D.chartAlgebra j))) := by
  unfold specToGlued gluedToSpecBase SubringAtlas.toSpec
  rw [Category.assoc, colimit.ι_desc]
  unfold specToSingletonChart
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1

theorem exists_finset_chartRing_eq_closure (S : NonemptyFinSubset s) : ∃ t : Finset K, D.subringAtlas.subring S = Subring.closure (Set.range (algebraMap k K) ∪ (t : Set K)) := by
  obtain ⟨t, ht⟩ := finset_sup_fg_of_isModelData D.chartAlgebra D.isModelData S.1
  refine ⟨t, ?_⟩
  change (subalgebraSupOver D.chartAlgebra S).toSubring = _
  rw [subalgebraSupOver, ← ht, Algebra.adjoin_eq_ring_closure]

theorem gluedToSpecBase_locallyOfFiniteType_and_quasiCompact : LocallyOfFiniteType D.gluedToSpecBase ∧ QuasiCompact D.gluedToSpecBase :=
  toSpecFiniteType K s D.subringAtlas k (algebraMap k K) _ D.exists_finset_chartRing_eq_closure

theorem isNoetherianRing_chartRing (S : NonemptyFinSubset s) : IsNoetherianRing (D.subringAtlas.subring S) := by
  have hfg := finset_sup_fg_of_isModelData D.chartAlgebra D.isModelData S.1
  have : Algebra.FiniteType k (subalgebraSupOver D.chartAlgebra S) := (Subalgebra.fg_iff_finiteType _).1 hfg
  have : IsNoetherianRing (subalgebraSupOver D.chartAlgebra S) := Algebra.FiniteType.isNoetherianRing k _
  exact this

theorem isSeparated_gluedToSpecBase : IsSeparated D.gluedToSpecBase := by
  have : D.subringAtlas.glued.IsSeparated := gluedIsSeparated K s D.subringAtlas D.isNoetherianRing_chartRing
  infer_instance

end SeparatedModelData

end Foliation.Curves.GaloisCharts
