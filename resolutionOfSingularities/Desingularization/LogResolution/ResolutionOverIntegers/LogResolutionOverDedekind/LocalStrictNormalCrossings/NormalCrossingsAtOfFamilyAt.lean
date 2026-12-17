import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalCrossingsBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.LocalToGlobalStrictNormalCrossings

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

section
variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem irreducible_of_linearIndependentCotangent {n : ℕ} (z : Fin n → R) (hz : LinearIndependentCotangent z) (i : Fin n) : Irreducible (z i) := by
  classical
  refine ⟨fun hu => (maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hz.1 i) hu), ?_⟩
  intro a b hab
  by_contra hc
  push Not at hc
  have ha : a ∈ maximalIdeal R := (mem_maximalIdeal _).2 hc.1
  have hb : b ∈ maximalIdeal R := (mem_maximalIdeal _).2 hc.2
  have hm : z i ∈ maximalIdeal R ^ 2 := by rw [hab, sq]; exact Ideal.mul_mem_mul ha hb
  have := hz.2 (Pi.single i 1) (by simpa [Pi.single_apply] using hm) i
  simp only [Pi.single_eq_same] at this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem zero_not_dvd_succ_of_linearIndependentCotangent {n : ℕ} (z : Fin (n + 1) → R) (hz : LinearIndependentCotangent z) (j : Fin n) :
    ¬ z 0 ∣ z j.succ := by
  classical
  rintro ⟨c, hc⟩
  have h0 : ∑ i, (Pi.single j.succ 1 - Pi.single 0 c : Fin (n + 1) → R) i * z i ∈ maximalIdeal R ^ 2 := by
    have : ∑ i, (Pi.single j.succ 1 - Pi.single 0 c : Fin (n + 1) → R) i * z i = 0 := by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hc]; ring
    rw [this]; exact Ideal.zero_mem _
  have := hz.2 _ h0 j.succ
  simp [Fin.succ_ne_zero] at this

theorem prod_dvd_of_linearIndependentCotangent [IsDomain R] [UniqueFactorizationMonoid R] :
    ∀ {n : ℕ} (z : Fin n → R), LinearIndependentCotangent z → ∀ f : R, (∀ i, z i ∣ f) → (∏ i, z i) ∣ f
  | 0, z, _, f, _ => by simp
  | n + 1, z, hz, f, hf => by
    rw [Fin.prod_univ_succ]
    have htail := linearIndependentCotangent_comp_injective z hz Fin.succ (Fin.succ_injective n)
    obtain ⟨t, ht⟩ := prod_dvd_of_linearIndependentCotangent (fun j => z j.succ) htail f (fun j => hf j.succ)
    have hpr : Prime (z 0) := UniqueFactorizationMonoid.irreducible_iff_prime.1 (irreducible_of_linearIndependentCotangent z hz 0)
    have hnd : ¬ z 0 ∣ ∏ j : Fin n, z j.succ := by
      intro hd
      obtain ⟨j, -, hj⟩ := (hpr.dvd_finsetProd_iff _).1 hd
      exact zero_not_dvd_succ_of_linearIndependentCotangent z hz j hj
    have h0 : z 0 ∣ (∏ j : Fin n, z j.succ) * t := ht ▸ hf 0
    obtain ⟨t', rfl⟩ := (hpr.dvd_or_dvd h0).resolve_left hnd
    exact ⟨t', by rw [ht]; ring⟩

theorem prod_dvd_of_linearIndependentCotangent_of_embedding [IsDomain R] [UniqueFactorizationMonoid R] {n : ℕ} (r : Fin n → R) (hr : LinearIndependentCotangent r)
    {T : Type*} [Fintype T] (e : T ↪ Fin n) (y : R) (hy : ∀ i, r (e i) ∣ y) : (∏ i, r (e i)) ∣ y := by
  classical
  let σ := Fintype.equivFin T
  have hz : LinearIndependentCotangent (fun k => r (e (σ.symm k))) :=
    linearIndependentCotangent_comp_injective r hr (fun k => e (σ.symm k)) (e.injective.comp σ.symm.injective)
  have := prod_dvd_of_linearIndependentCotangent (fun k => r (e (σ.symm k))) hz y (fun k => hy _)
  rwa [Fintype.prod_equiv σ.symm (fun k => r (e (σ.symm k))) (fun i => r (e i)) (fun _ => rfl)] at this

end

theorem exists_mem_submonoid_mul_mem_of_map_le {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (I K : Ideal R) (hI : I.FG)
    (h : I.map (algebraMap R S) ≤ K.map (algebraMap R S)) : ∃ g ∈ M, ∀ a ∈ I, g * a ∈ K := by
  classical
  obtain ⟨s, rfl⟩ := hI
  have key : ∀ a ∈ s, ∃ g ∈ M, g * a ∈ K := by
    intro a ha
    have hm : algebraMap R S a ∈ K.map (algebraMap R S) :=
      h (Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_coe.2 ha)))
    obtain ⟨⟨⟨k, hk⟩, m⟩, hkm⟩ := (IsLocalization.mem_map_algebraMap_iff M S).1 hm
    simp only at hkm
    rw [← map_mul] at hkm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).1 hkm
    refine ⟨c * m, mul_mem c.2 m.2, ?_⟩
    rw [show (c : R) * m * a = c * (a * m) by ring, hc]
    exact K.mul_mem_left _ hk
  choose! g hgM hgK using key
  refine ⟨∏ a ∈ s, g a, prod_mem (fun a ha => hgM a ha), fun b hb => ?_⟩
  induction hb using Submodule.span_induction with
  | mem a ha =>
    rw [← Finset.mul_prod_erase s g (Finset.mem_coe.1 ha), mul_comm (g a), mul_assoc]
    exact K.mul_mem_left _ (hgK a (Finset.mem_coe.1 ha))
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact K.add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact K.mul_mem_left c hx

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.LocalToGlobalStrictNormalCrossings

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.LocalToGlobalStrictNormalCrossings

open Scheme

theorem map_germ_ideal_eq_of_le {X : Scheme.{u}} (I : X.IdealSheafData) {U W : X.affineOpens} (h : W ≤ U) (x : X)
    (hx : x ∈ W.1) :
    (I.ideal U).map (X.presheaf.germ U.1 x (h hx)).hom = (I.ideal W).map (X.presheaf.germ W.1 x hx).hom := by
  rw [← I.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  congr 2
  exact (X.presheaf.germ_res (homOfLE h) x hx).symm

theorem stalkIdeal_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  refine le_antisymm (iSup₂_le fun V hV => ?_) (le_iSup₂_of_le U hx le_rfl)
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hx, hV⟩
  have h1 : X.affineBasicOpen g ≤ V := X.affineBasicOpen_le g
  have h2 : X.affineBasicOpen g ≤ U := by
    change X.basicOpen g ≤ U.1
    rw [← hfg]; exact X.basicOpen_le f
  have hxg : x ∈ (X.affineBasicOpen g).1 := by
    change x ∈ X.basicOpen g
    rw [← hfg]; exact hxf
  rw [map_germ_ideal_eq_of_le I h1 x hxg, map_germ_ideal_eq_of_le I h2 x hxg]

theorem vanishingIdeal_ideal_eq_iInf {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X) {ι : Type*}
    (Y : ι → TopologicalSpace.Closeds X) (U : X.affineOpens)
    (h : ∀ y ∈ U.1, y ∈ (Z : Set X) ↔ ∃ i, y ∈ (Y i : Set X)) :
    (IdealSheafData.vanishingIdeal Z).ideal U = ⨅ i, (IdealSheafData.vanishingIdeal (Y i)).ideal U := by
  simp only [IdealSheafData.vanishingIdeal_ideal]
  rw [← PrimeSpectrum.vanishingIdeal_iUnion]
  congr 1
  have hmem : ∀ (hU : IsAffineOpen U.1) (p : PrimeSpectrum Γ(X, U.1)), hU.fromSpec p ∈ U.1 := fun hU p => by
    show _ ∈ (U.1 : Set X); rw [← hU.range_fromSpec]; exact ⟨p, rfl⟩
  ext p
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := (h _ (hmem _ p)).1 hz
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    exact (h _ (hmem _ p)).2 ⟨i, hi⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.LocalToGlobalStrictNormalCrossings

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Scheme Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.LocalToGlobalStrictNormalCrossings Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem normalCrossingsAtOfFamilyAt : NormalCrossingsAtOfFamilyAt.{u} := by
  classical
  intro X _ B q L x hL hU0
  obtain ⟨U0, hxU0, hBU0⟩ := hU0
  obtain ⟨hreg, n, r, e, hrsop, hLi⟩ := hL
  refine ⟨hreg, ?_⟩
  obtain ⟨hdom, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.regularLocalRingsAreFactorial.{u} (X.presheaf.stalk x)
  have := hdom
  have : UniqueFactorizationMonoid (X.presheaf.stalk x) := hufd
  choose V hxV s hs using fun k : Fin n => X.presheaf.exists_germ_eq (r k)
  let W : Set X := ((U0 : Set X) ∩ ⋂ i : {i : Fin q // x ∉ L i}, ((L i.1 : Set X))ᶜ) ∩ ⋂ k, (V k : Set X)
  have hW1 : IsOpen (⋂ i : {i : Fin q // x ∉ L i}, ((L i.1 : Set X))ᶜ) :=
    isOpen_iInter_of_finite fun i => (L i.1).isClosed.isOpen_compl
  have hW2 : IsOpen (⋂ k, (V k : Set X)) := isOpen_iInter_of_finite fun k => (V k).isOpen
  have hWo : IsOpen W := (U0.isOpen.inter hW1).inter hW2
  have hxW : x ∈ W := ⟨⟨hxU0, Set.mem_iInter.2 fun i => i.2⟩, Set.mem_iInter.2 hxV⟩
  obtain ⟨_, ⟨U1, hU1, rfl⟩, hxU1, hU1W⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxW hWo
  let U1' : X.affineOpens := ⟨U1, hU1⟩
  have hU1V : ∀ k, U1 ≤ V k := fun k y hy => Set.mem_iInter.1 (hU1W hy).2 k
  let f : Fin n → Γ(X, U1) := fun k => X.presheaf.map (homOfLE (hU1V k)).op (s k)
  have hgerm : ∀ k, X.presheaf.germ U1 x hxU1 (f k) = r k := fun k => by
    simp only [f]; rw [X.presheaf.germ_res_apply]; exact hs k
  have hIB : (IdealSheafData.vanishingIdeal B).ideal U1' =
      ⨅ i : {i : Fin q // x ∈ L i}, (IdealSheafData.vanishingIdeal (L i.1)).ideal U1' := by
    refine vanishingIdeal_ideal_eq_iInf B (fun i : {i : Fin q // x ∈ L i} => L i.1) U1' fun y hy => ?_
    have hyW := hU1W hy
    have hyB : y ∈ (B : Set X) ↔ y ∈ ⋃ i, (L i : Set X) := by
      constructor
      · intro h
        have h' : y ∈ (B : Set X) ∩ U0 := ⟨h, hyW.1.1⟩
        rw [hBU0] at h'; exact h'.1
      · intro h
        have h' : y ∈ (⋃ i, (L i : Set X)) ∩ U0 := ⟨h, hyW.1.1⟩
        rw [← hBU0] at h'; exact h'.1
    rw [hyB, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hxi : x ∈ L i
      · exact ⟨⟨i, hxi⟩, hi⟩
      · exact absurd hi (Set.mem_iInter.1 hyW.1.2 ⟨i, hxi⟩)
    · rintro ⟨i, hi⟩; exact ⟨i.1, hi⟩
  have hLi' : ∀ i : {i : Fin q // x ∈ L i},
      ((IdealSheafData.vanishingIdeal (L i.1)).ideal U1').map (X.presheaf.germ U1 x hxU1).hom =
        Ideal.span {r (e i)} := fun i => by
    rw [← stalkIdeal_eq_map_germ _ U1' x hxU1]; exact hLi i
  have hgerm' : ∀ k, (X.presheaf.germ U1 x hxU1).hom (f k) = r k := fun k => hgerm k
  letI : Algebra Γ(X, U1) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU1⟩
  have := IsAffineOpen.isLocalization_stalk (show IsAffineOpen U1 from hU1) ⟨x, hxU1⟩
  have ham : ∀ a, algebraMap Γ(X, U1) (X.presheaf.stalk x) a = (X.presheaf.germ U1 x hxU1).hom a := fun a => rfl
  have hmap : ∀ I : Ideal Γ(X, U1), I.map (algebraMap Γ(X, U1) (X.presheaf.stalk x)) =
      I.map (X.presheaf.germ U1 x hxU1).hom := fun I => rfl
  set P := (IsAffineOpen.primeIdealOf (show IsAffineOpen U1 from hU1) ⟨x, hxU1⟩).asIdeal
  let J : Finset (Fin n) := Finset.univ.map e
  let K : Ideal Γ(X, U1) := Ideal.span {∏ j ∈ J, f j}
  have hprodr : (X.presheaf.germ U1 x hxU1).hom (∏ j ∈ J, f j) = ∏ i : {i : Fin q // x ∈ L i}, r (e i) := by
    rw [map_prod, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => hgerm' (e i)
  have hKmap : K.map (X.presheaf.germ U1 x hxU1).hom = Ideal.span {∏ i : {i : Fin q // x ∈ L i}, r (e i)} := by
    rw [Ideal.map_span, Set.image_singleton, hprodr]
  have hstalk : ((IdealSheafData.vanishingIdeal B).ideal U1').map (X.presheaf.germ U1 x hxU1).hom =
      K.map (X.presheaf.germ U1 x hxU1).hom := by
    rw [hKmap]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [hIB, Ideal.mem_iInf] at ha
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      refine prod_dvd_of_linearIndependentCotangent_of_embedding r (linearIndependentCotangent_of_isRegularParameterSystem r hrsop) e _ fun i => ?_
      rw [← Ideal.mem_span_singleton, ← hLi' i]
      exact Ideal.mem_map_of_mem _ (ha i)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have hc : ∀ i : {i : Fin q // x ∈ L i}, ∃ c ∈ P.primeCompl,
          c * f (e i) ∈ (IdealSheafData.vanishingIdeal (L i.1)).ideal U1' := by
        intro i
        have hle : (Ideal.span {f (e i)}).map (algebraMap Γ(X, U1) (X.presheaf.stalk x)) ≤
            ((IdealSheafData.vanishingIdeal (L i.1)).ideal U1').map (algebraMap Γ(X, U1) (X.presheaf.stalk x)) := by
          rw [hmap, hmap, hLi' i, Ideal.map_span, Set.image_singleton, hgerm']
        obtain ⟨c, hcM, hc⟩ := exists_mem_submonoid_mul_mem_of_map_le P.primeCompl _ _ (Submodule.fg_span_singleton _) hle
        exact ⟨c, hcM, hc _ (Ideal.mem_span_singleton_self _)⟩
      choose c hcM hcI using hc
      have hprod : ∏ i, (c i * f (e i)) ∈ (IdealSheafData.vanishingIdeal B).ideal U1' := by
        rw [hIB, Ideal.mem_iInf]
        intro i
        obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun i => c i * f (e i)) (Finset.mem_univ i)
        rw [ht]; exact Ideal.mul_mem_right _ _ (hcI i)
      have hu : IsUnit ((X.presheaf.germ U1 x hxU1).hom (∏ i, c i)) := by
        rw [← ham]
        exact IsLocalization.map_units (X.presheaf.stalk x) (⟨∏ i, c i, prod_mem fun i _ => hcM i⟩ : P.primeCompl)
      have hm := Ideal.mem_map_of_mem (X.presheaf.germ U1 x hxU1).hom hprod
      rw [Finset.prod_mul_distrib, map_mul] at hm
      have h2 : (X.presheaf.germ U1 x hxU1).hom (∏ i, f (e i)) = ∏ i : {i : Fin q // x ∈ L i}, r (e i) := by
        rw [map_prod]; exact Finset.prod_congr rfl fun i _ => hgerm' (e i)
      rw [h2] at hm
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hm
  have : IsNoetherianRing Γ(X, U1) := IsLocallyNoetherian.component_noetherian U1'
  have hFG : ((IdealSheafData.vanishingIdeal B).ideal U1').FG := IsNoetherian.noetherian _
  obtain ⟨g1, hg1M, hg1⟩ := exists_mem_submonoid_mul_mem_of_map_le (S := X.presheaf.stalk x) P.primeCompl ((IdealSheafData.vanishingIdeal B).ideal U1') K hFG
    (by rw [hmap, hmap]; exact hstalk.le)
  obtain ⟨g2, hg2M, hg2⟩ := exists_mem_submonoid_mul_mem_of_map_le (S := X.presheaf.stalk x) P.primeCompl K ((IdealSheafData.vanishingIdeal B).ideal U1')
    (Submodule.fg_span_singleton _) (by rw [hmap, hmap]; exact hstalk.ge)
  have hxg : x ∈ X.basicOpen (g1 * g2) := by
    rw [Scheme.mem_basicOpen X (g1 * g2) x hxU1]
    have := IsLocalization.map_units (X.presheaf.stalk x) (⟨g1 * g2, mul_mem hg1M hg2M⟩ : P.primeCompl)
    exact this
  have hres : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le (g1 * g2))).op).hom (g1 * g2)) :=
    X.toRingedSpace.isUnit_res_basicOpen (g1 * g2)
  set ρ := (X.presheaf.map (homOfLE (X.basicOpen_le (g1 * g2))).op).hom with hρ
  rw [map_mul] at hres
  have hu1 : IsUnit (ρ g1) := isUnit_of_mul_isUnit_left hres
  have hu2 : IsUnit (ρ g2) := isUnit_of_mul_isUnit_right hres
  refine ⟨X.affineBasicOpen (U := U1') (g1 * g2), hxg, n, fun k => ρ (f k), J, ?_, ?_⟩
  · have hr : (fun k => X.presheaf.germ (X.affineBasicOpen (U := U1') (g1 * g2)).1 x hxg (ρ (f k))) = r :=
      funext fun k => (X.presheaf.germ_res_apply _ _ _ _).trans (hgerm k)
    rw [hr]; exact hrsop
  · have hK' : Ideal.span {∏ j ∈ J, ρ (f j)} = K.map ρ := by
      rw [Ideal.map_span, Set.image_singleton, map_prod]
    refine ((IdealSheafData.vanishingIdeal B).map_ideal_basicOpen U1' (g1 * g2)).symm.trans ?_
    refine Eq.trans ?_ hK'.symm
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu1, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hg1 a ha)
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu2, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hg2 a ha)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
