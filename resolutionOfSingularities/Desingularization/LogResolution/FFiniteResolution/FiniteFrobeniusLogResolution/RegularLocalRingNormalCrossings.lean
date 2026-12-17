import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelSncPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.AffineCoverCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionConditions
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularParametersOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ToricResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartTorusProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TranscendenceDegreeOfResidueField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ZpowMonomials
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.RegularSystemFactorization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

theorem isPoint_stalkSubalgebra_of_isRegularLocalRing {k K : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] {X : Scheme.{u}} [IsIntegral X]
    (M : FunctionFieldModel X k K) (x : X) (hreg : IsRegularLocalRing (X.presheaf.stalk x)) : IsPoint (M.stalkSubalgebra x) := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  haveI hRl : IsLocalRing (M.stalkSubalgebra x) := SimpleNormalCrossingsStalks.isLocalRing_stalkSubalgebra M x
  haveI hRreg : IsRegularLocalRing (M.stalkSubalgebra x) := IsRegularLocalRing.of_ringEquiv (VarietyCharts.stalkEquiv M x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hRA := SectionSubalgebras.stalkSubalgebra_mem_spec M hU hyU
  have hfg := Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.NormalizedBlowupCharts.sectionsSubalgebra_fg M hU (SectionSubalgebras.genericPoint_mem_of_mem hyU)
  have hfr := Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.NormalizedBlowupCharts.isFractionSubalgebra_sectionsSubalgebra M hU (SectionSubalgebras.genericPoint_mem_of_mem hyU)
  have hAR : SectionSubalgebras.sectionsSubalgebra M U (SectionSubalgebras.genericPoint_mem_of_mem hyU) ≤ M.stalkSubalgebra x := ((hB.spec_iff).1 hRA).2.1
  have hfrR : IsFractionSubalgebra (M.stalkSubalgebra x) := fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr z
    exact ⟨a, hAR ha, b, hAR hb, hb0, rfl⟩
  haveI := Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut.isFractionRing_of_isFractionSubalgebra (M.stalkSubalgebra x) hfrR
  haveI := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.IntegrallyClosedOfRegularModelPoint.isIntegrallyClosed_of_isRegularLocalRing (M.stalkSubalgebra x)
  have hNR : IsNormal (M.stalkSubalgebra x) := fun z hz => by
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
    exact r.2
  exact Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties.isPoint_of_isEssentiallyFiniteType_of_isNormal ⟨_, hfg, hfr, hRA⟩ hNR

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks
universe u
open IsLocalRing

theorem false_of_linearIndependent_of_eq_smul {K M : Type*} {ι : Type*} [Field K]
    [AddCommGroup M] [Module K M] {v : ι → M} (h : LinearIndependent K v) {i j : ι}
    (hij : i ≠ j) (c : K) (he : v j = c • v i) : False := by
  classical
  have key : ∑ k ∈ ({i, j} : Finset ι),
      (fun k => if k = i then c else if k = j then (-1 : K) else 0) k • v k = 0 := by
    rw [Finset.sum_pair hij]
    simp [Ne.symm hij, he]
  have h2 := linearIndependent_iff'.mp h {i, j}
      (fun k => if k = i then c else if k = j then (-1 : K) else 0) key j (by simp)
  simp [Ne.symm hij] at h2

theorem notMem_span_singleton_of_span_eq_maximalIdeal {A : Type u} [CommRing A] [IsRegularLocalRing A] {m : ℕ} (z : Fin m → A)
    (hz : Ideal.span (Set.range z) = maximalIdeal A) (hdim : ringKrullDim A = m) {i j : Fin m} (hij : i ≠ j) :
    z j ∉ Ideal.span ({z i} : Set A) := by
  have hzm : ∀ i, z i ∈ maximalIdeal A := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hli := Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hz hdim hzm
  intro h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h
  apply false_of_linearIndependent_of_eq_smul hli hij (algebraMap A (ResidueField A) r)
  have h1 : (⟨z j, hzm j⟩ : maximalIdeal A) = r • (⟨z i, hzm i⟩ : maximalIdeal A) :=
    Subtype.ext (by simp [← hr])
  simp only [h1, map_smul]
  rw [algebraMap_smul]

theorem radical_span_prod_eq_of_span_eq_maximalIdeal {A : Type u} [CommRing A] [IsRegularLocalRing A] {m : ℕ} (z : Fin m → A)
    (hz : Ideal.span (Set.range z) = maximalIdeal A) (hdim : ringKrullDim A = m) (S : Finset (Fin m)) :
    (Ideal.span {∏ i ∈ S, z i}).radical = Ideal.span {∏ i ∈ S, z i} := by
  classical
  have hzm : ∀ i, z i ∈ maximalIdeal A := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hli := Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hz hdim hzm
  have hpr : ∀ i, (Ideal.span ({z i} : Set A)).IsPrime :=
    Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.RegularLocalQuotient.isPrime_span_singleton z hzm hli
  have key : ∀ T : Finset (Fin m), T ⊆ S → ∀ f : A, (∀ i ∈ T, f ∈ Ideal.span ({z i} : Set A)) →
      f ∈ Ideal.span {∏ i ∈ T, z i} := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ f _; simp
    | insert j T hjT ih =>
      intro hS f hf
      obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.1 (ih ((Finset.subset_insert _ _).trans hS) f
        fun i hi => hf i (Finset.mem_insert_of_mem hi)) |>.imp fun h e => e.symm
      have hjf := hf j (Finset.mem_insert_self _ _)
      have hnot : ∏ i ∈ T, z i ∉ Ideal.span ({z j} : Set A) := by
        intro hmem
        obtain ⟨i, hi, hiz⟩ := (hpr j).prod_mem_iff.1 hmem
        exact notMem_span_singleton_of_span_eq_maximalIdeal z hz hdim (fun e => hjT (by rw [e]; exact hi)) hiz
      have hh : h ∈ Ideal.span ({z j} : Set A) := by
        rcases (hpr j).mem_or_mem hjf with h1 | h1
        · exact h1
        · exact absurd h1 hnot
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hh
      rw [Finset.prod_insert hjT]
      exact Ideal.mem_span_singleton'.2 ⟨c, by ring⟩
  apply le_antisymm _ Ideal.le_radical
  intro f ⟨n, hn⟩
  refine key S le_rfl f fun i hi => ?_
  have : f ^ n ∈ Ideal.span ({z i} : Set A) := by
    refine Ideal.span_singleton_le_span_singleton.2 ?_ hn
    exact Finset.dvd_prod_of_mem z hi
  exact (hpr i).mem_of_pow_mem n this

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks
universe u

theorem map_germ_eq_span_singleton_of_radical_eq {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hxV : x ∈ V)
    (I : Ideal Γ(X, V)) (hI : I.radical = I) (g : X.presheaf.stalk x)
    (hkey : ∀ (y : X) (h : y ⤳ x) (hy : y ∈ V),
      (∀ b ∈ I, ¬ IsUnit ((X.presheaf.germ V y hy).hom b)) ↔ ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom g))
    (hg : (Ideal.span {g}).radical = Ideal.span {g}) :
    Ideal.map (X.presheaf.germ V x hxV).hom I = Ideal.span {g} := by
  letI : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hxV).hom.toAlgebra
  set p := hV.primeIdealOf ⟨x, hxV⟩ with hp
  haveI hL : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal := hV.isLocalization_stalk ⟨x, hxV⟩
  have hmap : Ideal.map (X.presheaf.germ V x hxV).hom I = Ideal.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) I := rfl
  rw [hmap]
  have hJrad : (Ideal.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) I).radical =
      Ideal.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) I := by
    rw [← IsLocalization.map_radical p.asIdeal.primeCompl, hI]
  rw [← hJrad, ← hg]
  obtain ⟨⟨a, s⟩, hgs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl g
  simp only at hgs
  have hx : hV.fromSpec p = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have hprime : ∀ P : Ideal (X.presheaf.stalk x), P.IsPrime →
      (Ideal.map (algebraMap Γ(X, V) (X.presheaf.stalk x)) I ≤ P ↔ Ideal.span {g} ≤ P) := by
    intro P hP
    have hq := (IsLocalization.isPrime_iff_isPrime_disjoint p.asIdeal.primeCompl (X.presheaf.stalk x) P).1 hP
    let qq : PrimeSpectrum Γ(X, V) := ⟨P.comap (algebraMap Γ(X, V) (X.presheaf.stalk x)), hq.1⟩
    have hqp : qq ≤ p := by
      intro b hb
      by_contra hbp
      exact Set.disjoint_left.1 hq.2 hbp hb
    have hyV : hV.fromSpec qq ∈ V := hV.range_fromSpec.subset ⟨qq, rfl⟩
    have hsp : hV.fromSpec qq ⤳ x := by
      rw [← hx]
      exact ((PrimeSpectrum.le_iff_specializes qq p).1 hqp).map hV.fromSpec.base.hom.continuous
    letI : Algebra Γ(X, V) (X.presheaf.stalk (hV.fromSpec qq)) :=
      (X.presheaf.germ V _ hyV).hom.toAlgebra
    haveI hLy := hV.isLocalization_stalk' qq hyV
    have hunit : ∀ b : Γ(X, V), IsUnit ((X.presheaf.germ V _ hyV).hom b) ↔ b ∉ qq.asIdeal := by
      intro b
      exact @IsLocalization.AtPrime.isUnit_to_map_iff _ _ _ _ (X.presheaf.germ V _ hyV).hom.toAlgebra qq.asIdeal _ hLy b
    have hgerm : ∀ b : Γ(X, V), (X.presheaf.stalkSpecializes hsp).hom ((X.presheaf.germ V x hxV).hom b) =
        (X.presheaf.germ V _ hyV).hom b := by
      intro b
      rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
    have hspg : IsUnit ((X.presheaf.stalkSpecializes hsp).hom g) ↔ a ∉ qq.asIdeal := by
      have e1 : g * (X.presheaf.germ V x hxV).hom s = (X.presheaf.germ V x hxV).hom a := by
        rw [← hgs]; exact IsLocalization.mk'_spec _ a s
      have e2 := congrArg (X.presheaf.stalkSpecializes hsp).hom e1
      rw [map_mul, hgerm, hgerm] at e2
      have hs : IsUnit ((X.presheaf.germ V _ hyV).hom s) := (hunit s).2 fun h => s.2 (hqp h)
      rw [← hunit, ← e2, IsUnit.mul_iff]
      exact ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
    have hk := hkey _ hsp hyV
    simp_rw [hunit, not_not, hspg, not_not] at hk
    rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, ← hgs, IsLocalization.mk'_mem_iff]
    exact hk
  rw [Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨(hprime P h.2).1 h.1, h.2⟩, fun h => ⟨(hprime P h.2).2 h.1, h.2⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks
