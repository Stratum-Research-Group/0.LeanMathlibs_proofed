import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.Theorems.Principalization
import Together.Embedded.ELeaves
import Together.Embedded.Principalization
import Together.Embedded.PLeaves.FirstBlowup
import Together.Embedded.PLeaves.Spread
import Together.Embedded.FinalCall
import Together.Embedded.GoodPoints
import Together.Embedded.Lift
import Together.Embedded.XSide.Parts
import Together.Embedded.XSide.Common
import Together.Embedded.XSide.Setting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.XSide.Components

open Desingularization Together.Embedded

instance comp_isNoetherian {M : Scheme.{u}} [IsNoetherian M] (X : Closeds M) :
    IsNoetherian (reducedSubscheme X) := by
  have : IsLocallyNoetherian (reducedSubscheme X) :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedSubschemeι X)
  have : CompactSpace (reducedSubscheme X) :=
    (reducedSubschemeι X).isClosedEmbedding.compactSpace
  exact {}

instance comp_isReduced {M : Scheme.{u}} (X : Closeds M) : IsReduced (reducedSubscheme X) :=
  Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal M X

theorem comp_ec_mul {Y : Scheme.{u}} {A B : Y.IdealSheafData} (hA : IsEffectiveCartier A)
    (hB : IsEffectiveCartier B) : IsEffectiveCartier (A * B) := by
  intro y
  obtain ⟨U, a, hyU, ha, hU⟩ := hA y
  obtain ⟨V, b, hyV, hb, hV⟩ := hB y
  obtain ⟨f, g, hfg, hyf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 y ⟨hyU, hyV⟩
  let ρ := Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op
  let _ : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen f) := ρ.hom.toAlgebra
  have hlocA : IsLocalization.Away f Γ(Y, Y.basicOpen f) :=
    U.2.isLocalization_of_eq_basicOpen f (homOfLE (Y.basicOpen_le f)) rfl
  have hle : Y.basicOpen f ≤ V.1 := hfg ▸ Y.basicOpen_le g
  let σ := Y.presheaf.map (homOfLE hle).op
  let _ : Algebra Γ(Y, V.1) Γ(Y, Y.basicOpen f) := σ.hom.toAlgebra
  have hlocB : IsLocalization.Away g Γ(Y, Y.basicOpen f) :=
    V.2.isLocalization_of_eq_basicOpen g (homOfLE hle) hfg
  have ha' : ρ.hom a ∈ nonZeroDivisors Γ(Y, Y.basicOpen f) :=
    @IsLocalization.nonZeroDivisors_le_comap _ _ (Submonoid.powers f) Γ(Y, Y.basicOpen f) _ _ hlocA a ha
  have hb' : σ.hom b ∈ nonZeroDivisors Γ(Y, Y.basicOpen f) :=
    @IsLocalization.nonZeroDivisors_le_comap _ _ (Submonoid.powers g) Γ(Y, Y.basicOpen f) _ _ hlocB b hb
  refine ⟨Y.affineBasicOpen f, ρ.hom a * σ.hom b, hyf, mul_mem_nonZeroDivisors.mpr ⟨ha', hb'⟩, ?_⟩
  have hA' : A.ideal (Y.affineBasicOpen f) = Ideal.span {ρ.hom a} := by
    rw [← A.map_ideal_basicOpen U f, hU, Ideal.map_span, Set.image_singleton]
  have hB' : B.ideal (Y.affineBasicOpen f) = Ideal.span {σ.hom b} := by
    rw [← B.map_ideal (U := Y.affineBasicOpen f) (V := V) hle, hV, Ideal.map_span, Set.image_singleton]
    rfl
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hA', hB']
  exact Ideal.span_singleton_mul_span_singleton _ _

theorem comp_ec_prod {Y : Scheme.{u}} {ι : Type*} (s : Finset ι) (F : ι → Y.IdealSheafData)
    (h : ∀ i ∈ s, IsEffectiveCartier (F i)) : IsEffectiveCartier (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro y
    obtain ⟨U, hyU⟩ := Together.Embedded.Exponent.exists_affineOpen_mem y
    exact ⟨U, 1, hyU, one_mem _, by rw [Scheme.IdealSheafData.one_eq_top, Ideal.span_singleton_one]; rfl⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact comp_ec_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem comp_ec_of_prod {Y : Scheme.{u}} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → Y.IdealSheafData) (h : IsEffectiveCartier (∏ i ∈ s, F i)) :
    ∀ i ∈ s, IsEffectiveCartier (F i) := by
  intro i hi
  rw [← Finset.mul_prod_erase s F hi] at h
  exact liftM_isEffectiveCartier_left h

end Together.Embedded.XSide.Components

namespace Together.Embedded.XSide.Components

open Desingularization Together.Embedded Together.Embedded.GoodPoints

variable {Y : Scheme.{u}}

noncomputable abbrev gP (U : Y.affineOpens) {y : Y} (hy : y ∈ U.1) (K : Closeds Y) :
    Ideal (Y.presheaf.stalk y) :=
  ((Scheme.IdealSheafData.vanishingIdeal K).ideal U).map (Y.presheaf.germ U.1 y hy).hom

theorem comp_specializes_iff {y : Y} (Q Q' : Spec (Y.presheaf.stalk y)) :
    Y.fromSpecStalk y Q ⤳ Y.fromSpecStalk y Q' ↔ Q.asIdeal ≤ Q'.asIdeal := by
  rw [(Y.fromSpecStalk y).isEmbedding.isInducing.specializes_iff]
  exact ⟨fun h => (PrimeSpectrum.le_iff_specializes (R := Y.presheaf.stalk y) Q Q').mpr h,
    fun h => (PrimeSpectrum.le_iff_specializes (R := Y.presheaf.stalk y) Q Q').mp h⟩

theorem comp_gP_isRadical (U : Y.affineOpens) {y : Y} (hy : y ∈ U.1) (K : Closeds Y) :
    (gP U hy K).IsRadical := by
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hy).hom.toAlgebra
  have hl : IsLocalization.AtPrime (Y.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hy⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨y, hy⟩
  have hrad : ((Scheme.IdealSheafData.vanishingIdeal K).ideal U).IsRadical := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  have e := IsLocalization.map_radical (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (Y.presheaf.stalk y) ((Scheme.IdealSheafData.vanishingIdeal K).ideal U)
  rw [hrad.radical] at e
  show (Ideal.map (algebraMap Γ(Y, U.1) (Y.presheaf.stalk y)) _).IsRadical
  rw [e]
  exact Ideal.radical_isRadical _

theorem comp_gP_closure (U : Y.affineOpens) {y : Y} (hy : y ∈ U.1) (Q : Spec (Y.presheaf.stalk y)) :
    gP U hy ⟨closure {Y.fromSpecStalk y Q}, isClosed_closure⟩ = Q.asIdeal := by
  apply le_antisymm
  · exact map_le_of_fromSpecStalk_mem _ U hy Q (subset_closure rfl)
  · rw [← (comp_gP_isRadical U hy _).radical, Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hPp⟩ => ?_
    have h1 : Y.fromSpecStalk y ⟨P, hPp⟩ ∈ closure {Y.fromSpecStalk y Q} :=
      fromSpecStalk_mem_of_map_le ⟨closure {Y.fromSpecStalk y Q}, isClosed_closure⟩ U hy ⟨P, hPp⟩ hP
    rw [← specializes_iff_mem_closure] at h1
    exact (comp_specializes_iff Q ⟨P, hPp⟩).mp h1

noncomputable def comp_pt {R : Type u} [CommRing R] [IsRegularLocalRing R] {k : ℕ} {v : Fin k → R}
    (hv : IsRegularSystemOfParameters R k v) (j : Fin k) : PrimeSpectrum R :=
  ⟨Ideal.span {v j}, isPrime_span_singleton_of_isRegularSystemOfParameters hv j⟩

theorem comp_rsop_eq_of_mem {R : Type u} [CommRing R] [IsRegularLocalRing R] {k : ℕ} {v : Fin k → R}
    (hv : IsRegularSystemOfParameters R k v) {i j : Fin k} (h : v i ∈ Ideal.span {v j}) : i = j := by
  by_contra hij
  apply not_mem_span_compl_of_isRegularSystemOfParameters hv i
  refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_) h
  exact Ideal.subset_span ⟨j, by simp [Ne.symm hij], rfl⟩

section Chart

variable {U : Y.affineOpens} {y : Y} (hy : y ∈ U.1) [IsRegularLocalRing (Y.presheaf.stalk y)]
  {k : ℕ} {v : Fin k → Y.presheaf.stalk y} (hv : IsRegularSystemOfParameters _ k v)
  (C : Closeds Y) (J : Finset (Fin k)) (hC : gP U hy C = Ideal.span {∏ j ∈ J, v j})
include hC

theorem comp_pt_mem (j : Fin k) (hj : j ∈ J) : Y.fromSpecStalk y (comp_pt hv j) ∈ (C : Set Y) := by
  apply fromSpecStalk_mem_of_map_le C U hy
  refine hC.le.trans ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem _ hj)

theorem comp_component_eq {K : Set Y} (hK : Maximal (fun s : Set Y => IsIrreducible s ∧ s ⊆ C) K)
    (hyK : y ∈ K) : ∃ j ∈ J, K = closure {Y.fromSpecStalk y (comp_pt hv j)} := by
  have hKc : IsClosed K := isClosed_of_maximal_isIrreducible C.2 hK
  obtain ⟨η, hη⟩ := QuasiSober.sober hK.prop.1 hKc
  have hηy : η ⤳ y := by rw [specializes_iff_mem_closure, hη.def]; exact hyK
  obtain ⟨Q, rfl⟩ : η ∈ Set.range (Y.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]; exact hηy
  have hηC : Y.fromSpecStalk y Q ∈ (C : Set Y) := hK.prop.2 hη.mem
  have hle : gP U hy C ≤ Q.asIdeal := map_le_of_fromSpecStalk_mem C U hy Q hηC
  rw [hC, Ideal.span_le, Set.singleton_subset_iff] at hle
  obtain ⟨j, hj, hvj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := Q.isPrime)).mp hle
  refine ⟨j, hj, ?_⟩
  have hQj : (comp_pt hv j).asIdeal ≤ Q.asIdeal := by
    show Ideal.span {v j} ≤ Q.asIdeal
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hvj
  have hsp := (comp_specializes_iff _ _).mpr hQj
  have hsub : closure {Y.fromSpecStalk y (comp_pt hv j)} ⊆ C :=
    C.2.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr (comp_pt_mem hy hv C J hC j hj))
  have hKsub : K ⊆ closure {Y.fromSpecStalk y (comp_pt hv j)} := by
    rw [← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp))
      isClosed_closure
  exact le_antisymm hKsub (hK.2 ⟨isIrreducible_singleton.closure, hsub⟩ hKsub)

theorem comp_component_of_index (j : Fin k) (hj : j ∈ J) :
    Maximal (fun s : Set Y => IsIrreducible s ∧ s ⊆ C) (closure {Y.fromSpecStalk y (comp_pt hv j)}) ∧
      y ∈ closure {Y.fromSpecStalk y (comp_pt hv j)} := by
  have hsub : closure {Y.fromSpecStalk y (comp_pt hv j)} ⊆ C :=
    C.2.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr (comp_pt_mem hy hv C J hC j hj))
  refine ⟨⟨⟨isIrreducible_singleton.closure, hsub⟩, fun K' hK' hle => ?_⟩, ?_⟩
  · obtain ⟨ξ, hξ⟩ := QuasiSober.sober hK'.1.closure isClosed_closure
    have hξC : ξ ∈ (C : Set Y) := (C.2.closure_subset_iff.mpr hK'.2) hξ.mem
    have hξη : ξ ⤳ Y.fromSpecStalk y (comp_pt hv j) := by
      rw [specializes_iff_mem_closure, hξ.def]
      exact subset_closure (hle (subset_closure rfl))
    have hξy : ξ ⤳ y := hξη.trans (fromSpecStalk_specializes _)
    obtain ⟨Q, rfl⟩ : ξ ∈ Set.range (Y.fromSpecStalk y) := by
      rw [Scheme.range_fromSpecStalk]; exact hξy
    have hQle : Q.asIdeal ≤ (comp_pt hv j).asIdeal := (comp_specializes_iff _ _).mp hξη
    have hle' : gP U hy C ≤ Q.asIdeal := map_le_of_fromSpecStalk_mem C U hy Q hξC
    rw [hC, Ideal.span_le, Set.singleton_subset_iff] at hle'
    obtain ⟨i, -, hvi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := Q.isPrime)).mp hle'
    have hij : i = j := comp_rsop_eq_of_mem hv (hQle hvi)
    subst hij
    have hge : (comp_pt hv i).asIdeal ≤ Q.asIdeal := by
      show Ideal.span {v i} ≤ Q.asIdeal
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hvi
    have hQ : Q = comp_pt hv i := PrimeSpectrum.ext (le_antisymm hQle hge)
    rw [hQ] at hξ
    rw [hξ.def]
    exact subset_closure
  · exact specializes_iff_mem_closure.mp (fromSpecStalk_specializes _)

end Chart

end Together.Embedded.XSide.Components

namespace Together.Embedded.XSide.Components

open Desingularization Together.Embedded Together.Embedded.GoodPoints

variable {M : Scheme.{u}} {E X Z : Closeds M}

theorem comp_ι_mem (x : reducedSubscheme X) : (reducedSubschemeι X).base x ∈ (X : Set M) := by
  have h : (reducedSubschemeι X).base x ∈ Set.range (reducedSubschemeι X).base := ⟨x, rfl⟩
  have e := Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal X)
  rw [e] at h
  simpa using h

theorem comp_support_comap_eq (E : Closeds M) :
    ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).support =
      preimageCloseds (reducedSubschemeι X) E := by
  ext y
  rw [Scheme.IdealSheafData.support_comap]
  simp [preimageCloseds]

theorem comp_chart (hS : EmbeddedSetting M E X Z) (x : reducedSubscheme X)
    (hxZ : (reducedSubschemeι X).base x ∉ (Z : Set M)) :
    ∃ (U : (reducedSubscheme X).affineOpens) (hx : x ∈ U.1) (k : ℕ)
      (w : Fin k → Γ(reducedSubscheme X, U.1)) (J : Finset (Fin k)),
      IsRegularLocalRing ((reducedSubscheme X).presheaf.stalk x) ∧
      IsRegularSystemOfParameters _ k (fun j => (reducedSubscheme X).presheaf.germ U.1 x hx (w j)) ∧
      ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).ideal U =
        Ideal.span {∏ j ∈ J, w j} ∧
      gP U hx (preimageCloseds (reducedSubschemeι X) E) =
        Ideal.span {∏ j ∈ J, (reducedSubscheme X).presheaf.germ U.1 x hx (w j)} ∧
      ∀ El : Closeds M, Maximal (fun s : Set M => IsIrreducible s ∧ s ⊆ (E : Set M)) (El : Set M) →
        (reducedSubschemeι X).base x ∈ (El : Set M) →
        ∃ j ∈ J, ∀ Q : Spec ((reducedSubscheme X).presheaf.stalk x),
          (reducedSubschemeι X).base ((reducedSubscheme X).fromSpecStalk x Q) ∈ (El : Set M) →
          (reducedSubscheme X).presheaf.germ U.1 x hx (w j) ∈ Q.asIdeal := by
  classical
  obtain ⟨hQEF, hreg, hsnc, hZX, hXcl, hgood⟩ := hS
  have hxX := comp_ι_mem x
  obtain ⟨UM, hxU, n, f, S, T, hST, hf, hE, hX⟩ := hgood _ hxX hxZ
  have : IsRegularLocalRing (M.presheaf.stalk ((reducedSubschemeι X).base x)) := hreg _
  obtain ⟨hregY, hrsop, -⟩ := goodAt_isRegularLocalRing_stalk_subscheme x UM hxU f T hf hX
  let UY : (reducedSubscheme X).affineOpens := ⟨reducedSubschemeι X ⁻¹ᵁ UM.1, UM.2.preimage _⟩
  have hx : x ∈ UY.1 := hxU
  let w : Fin Tᶜ.card → Γ(reducedSubscheme X, UY.1) :=
    fun j => (reducedSubschemeι X).app UM.1 (f (complEmb T j))
  have hgerm : ∀ i, (reducedSubscheme X).presheaf.germ UY.1 x hx ((reducedSubschemeι X).app UM.1 (f i)) =
      (reducedSubschemeι X).stalkMap x (M.presheaf.germ UM.1 _ hxU (f i)) := fun i =>
    (Scheme.Hom.germ_stalkMap_apply _ _ _ _ _).symm
  have hrsop' : IsRegularSystemOfParameters _ Tᶜ.card
      (fun j => (reducedSubscheme X).presheaf.germ UY.1 x hx (w j)) := by
    convert hrsop using 2 with j
    exact hgerm _
  let J : Finset (Fin Tᶜ.card) := Finset.univ.filter (fun j => complEmb T j ∈ S)
  have hEY : ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).ideal UY =
      Ideal.span {∏ j ∈ J, w j} := by
    rw [idealSheafComapTheorem _ _ (Scheme.IdealSheafData.vanishingIdeal E) (reducedSubschemeι X) UM UY le_rfl,
      hE, Ideal.map_span, Set.image_singleton, map_prod, ← Scheme.Hom.app_eq_appLE]
    congr 2
    exact (prod_complEmb hST (fun i => (reducedSubschemeι X).app UM.1 (f i))).symm
  refine ⟨UY, hx, Tᶜ.card, w, J, hregY, hrsop', hEY, ?_, ?_⟩
  ·
    have hv : Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (reducedSubschemeι X) E) =
        ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).radical := by
      rw [← comp_support_comap_eq E, Scheme.IdealSheafData.vanishingIdeal_support]
    let _ : Algebra Γ(reducedSubscheme X, UY.1) ((reducedSubscheme X).presheaf.stalk x) :=
      ((reducedSubscheme X).presheaf.germ UY.1 x hx).hom.toAlgebra
    have hl : IsLocalization.AtPrime ((reducedSubscheme X).presheaf.stalk x)
        (UY.2.primeIdealOf ⟨x, hx⟩).asIdeal := UY.2.isLocalization_stalk ⟨x, hx⟩
    have e := IsLocalization.map_radical (UY.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      ((reducedSubscheme X).presheaf.stalk x)
      (((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).ideal UY)
    show Ideal.map _ ((Scheme.IdealSheafData.vanishingIdeal _).ideal UY) = _
    rw [hv, Scheme.IdealSheafData.radical_ideal]
    refine e.trans ?_
    rw [hEY]
    show (Ideal.map ((reducedSubscheme X).presheaf.germ UY.1 x hx).hom _).radical = _
    rw [Ideal.map_span, Set.image_singleton, map_prod]
    exact radical_span_prod_of_isRegularSystemOfParameters hrsop' J
  · intro El hEl hxEl
    obtain ⟨i, hiS, hi⟩ := component_ideal_eq_span_germ UM hxU f S hf hE El hEl hxEl
    have hiT : i ∉ T := Finset.disjoint_left.mp hST hiS
    obtain ⟨i', hi'⟩ : ∃ i', complEmb T i' = i := by
      have : i ∈ Set.range (complEmb T) := by
        rw [Finset.range_orderEmbOfFin]; simpa using hiT
      exact this
    refine ⟨i', by simp [J, hi', hiS], fun Q hQ => ?_⟩
    have hpt : (reducedSubschemeι X).base ((reducedSubscheme X).fromSpecStalk x Q) =
        M.fromSpecStalk _ ((Spec.map ((reducedSubschemeι X).stalkMap x)).base Q) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.comp_apply]
    rw [hpt] at hQ
    have hle := map_le_of_fromSpecStalk_mem El UM hxU _ hQ
    rw [hi, Ideal.span_le, Set.singleton_subset_iff] at hle
    show (reducedSubscheme X).presheaf.germ UY.1 x hx ((reducedSubschemeι X).app UM.1 (f (complEmb T i'))) ∈ _
    rw [hi', hgerm]
    exact hle

end Together.Embedded.XSide.Components

namespace Together.Embedded.XSide.Components

open Desingularization Together.Embedded Together.Embedded.GoodPoints

theorem comp_nzd_basicOpen {Y : Scheme.{u}} [IsLocallyNoetherian Y] (U : Y.affineOpens) {y : Y}
    (hy : y ∈ U.1) (a : Γ(Y, U.1))
    (ha : Y.presheaf.germ U.1 y hy a ∈ nonZeroDivisors (Y.presheaf.stalk y)) :
    ∃ h : Γ(Y, U.1), y ∈ Y.basicOpen h ∧
      Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op a ∈ nonZeroDivisors Γ(Y, Y.basicOpen h) := by
  classical
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hy).hom.toAlgebra
  have hl : IsLocalization.AtPrime (Y.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hy⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨y, hy⟩
  let N : Ideal Γ(Y, U.1) := LinearMap.ker (LinearMap.mulLeft Γ(Y, U.1) a)
  have hN : ∀ c, c ∈ N ↔ a * c = 0 := fun c => LinearMap.mem_ker
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian N : N.FG)
  have hkill : ∀ c ∈ s, ∃ m : Γ(Y, U.1), y ∈ Y.basicOpen m ∧ m * c = 0 := by
    intro c hc
    have hcN : c ∈ N := hs ▸ Ideal.subset_span hc
    have h0 : algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) c = 0 := by
      have e : algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) (a * c) = 0 := by rw [(hN c).mp hcN, map_zero]
      rw [map_mul] at e
      exact (mem_nonZeroDivisors_iff.mp ha).1 _ e
    obtain ⟨⟨m, hm⟩, hmc⟩ := (IsLocalization.map_eq_zero_iff
      (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y) c).mp h0
    refine ⟨m, ?_, hmc⟩
    rw [Y.mem_basicOpen m y hy]
    exact IsLocalization.map_units (M := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl)
      (Y.presheaf.stalk y) ⟨m, hm⟩
  choose! m hmy hmc using hkill
  let h : Γ(Y, U.1) := ∏ c ∈ s, m c
  have hhN : ∀ n ∈ N, h * n = 0 := by
    intro n hn
    rw [← hs] at hn
    induction hn using Submodule.span_induction with
    | mem c hc =>
      show (∏ c ∈ s, m c) * c = 0
      rw [← Finset.mul_prod_erase s m hc, mul_comm (m c), mul_assoc, hmc c hc, mul_zero]
    | zero => exact mul_zero _
    | add x z _ _ hx hz => rw [mul_add, hx, hz, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  refine ⟨h, ?_, ?_⟩
  · rw [Y.mem_basicOpen h y hy, map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one
      (fun c hc => (Y.mem_basicOpen (m c) y hy).mp (hmy c hc))
  · let ρ := Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op
    let _ : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen h) := ρ.hom.toAlgebra
    have hloc : IsLocalization.Away h Γ(Y, Y.basicOpen h) :=
      U.2.isLocalization_of_eq_basicOpen h (homOfLE (Y.basicOpen_le h)) rfl
    have key : ∀ z : Γ(Y, Y.basicOpen h), z * algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen h) a = 0 → z = 0 := by
      intro z hz
      obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) z
      have hsp := IsLocalization.mk'_spec Γ(Y, Y.basicOpen h) c s
      have hca : algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen h) (c * a) = 0 := by
        rw [map_mul, ← hsp, mul_assoc, mul_comm (algebraMap _ _ (s : Γ(Y, U.1))), ← mul_assoc]
        dsimp only at hz
        rw [hz, zero_mul]
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers h) _ _).mp hca
      have hmem : h ^ k * c ∈ N := by
        rw [hN]
        calc a * (h ^ k * c) = h ^ k * (c * a) := by ring
          _ = 0 := hk
      have h2 : h ^ (k + 1) * c = 0 := by rw [pow_succ', mul_assoc]; exact hhN _ hmem
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨h ^ (k + 1), k + 1, rfl⟩, h2⟩
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), fun z hz => key z hz⟩

theorem comp_ec_of_snc {M : Scheme.{u}} [IsLocallyNoetherian M] (E : Closeds M)
    (h : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E)) :
    IsEffectiveCartier (Scheme.IdealSheafData.vanishingIdeal E) := by
  intro y
  obtain ⟨hreg, U, hy, n, f, J, hf, hE⟩ := h y
  have hne : ∀ j, M.presheaf.germ U.1 y hy (f j) ≠ 0 := fun j h0 =>
    not_mem_span_compl_of_isRegularSystemOfParameters hf j (by
      show M.presheaf.germ U.1 y hy (f j) ∈ _
      rw [h0]; exact zero_mem _)
  have hprod : M.presheaf.germ U.1 y hy (∏ j ∈ J, f j) ∈ nonZeroDivisors (M.presheaf.stalk y) := by
    rw [map_prod]
    exact mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hne j)
  obtain ⟨t, hyt, hnzd⟩ := comp_nzd_basicOpen U hy _ hprod
  refine ⟨M.affineBasicOpen t, _, hyt, hnzd, ?_⟩
  rw [← (Scheme.IdealSheafData.vanishingIdeal E).map_ideal_basicOpen U t, hE, Ideal.map_span,
    Set.image_singleton]
  rfl

theorem comp_mem_interior_of_isField {Y : Scheme.{u}} [NoetherianSpace Y] (B : Closeds Y) (w : Y)
    (hw : w ∈ (B : Set Y)) (hf : IsField (Y.presheaf.stalk w)) : w ∈ interior (B : Set Y) := by
  classical
  have hgen : ∀ ξ : Y, ξ ⤳ w → ξ = w := by
    intro ξ hξ
    obtain ⟨Q, rfl⟩ : ξ ∈ Set.range (Y.fromSpecStalk w) := by
      rw [Scheme.range_fromSpecStalk]; exact hξ
    have hQ : Q = IsLocalRing.closedPoint (Y.presheaf.stalk w) := by
      apply PrimeSpectrum.ext
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal Q.isPrime.ne_top
      · show IsLocalRing.maximalIdeal _ ≤ _
        rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hf]; exact bot_le
    rw [hQ, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨K, hK, hwK⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (isIrreducible_singleton (x := w)).closure
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hK.prop (isClosed_of_mem_irreducibleComponents K hK)
  have hξw : ξ = w := hgen ξ (by
    rw [specializes_iff_mem_closure, hξ.def]; exact hwK (subset_closure rfl))
  subst hξw
  have hKcl : K = closure {ξ} := hξ.def.symm
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := Y)
  let O : Set Y := (⋃₀ (irreducibleComponents Y \ {K}))ᶜ
  have hO : IsOpen O := by
    refine isOpen_compl_iff.mpr ?_
    rw [Set.sUnion_eq_biUnion]
    exact (hfin.subset Set.sdiff_subset).isClosed_biUnion fun K' hK' =>
      isClosed_of_mem_irreducibleComponents K' hK'.1
  have hξO : ξ ∈ O := by
    rintro ⟨K', ⟨hK', hne⟩, hξK'⟩
    apply hne
    have h1 : K ⊆ K' := by
      rw [hKcl]; exact closure_minimal (Set.singleton_subset_iff.mpr hξK')
        (isClosed_of_mem_irreducibleComponents K' hK')
    exact (le_antisymm h1 (hK.2 hK'.prop h1)).symm
  have hOB : O ⊆ (B : Set Y) := by
    intro z hz
    obtain ⟨K'', hK'', hzK''⟩ := Set.mem_sUnion.mp
      (show z ∈ ⋃₀ irreducibleComponents Y by rw [sUnion_irreducibleComponents]; trivial)
    have : K'' = K := by
      by_contra hne
      exact hz ⟨K'', ⟨hK'', hne⟩, hzK''⟩
    subst this
    rw [hKcl] at hzK''
    exact (B.2.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hw)) hzK''
  exact mem_interior.mpr ⟨O, hOB, hO, hξO⟩

variable {M : Scheme.{u}} {E X Z : Closeds M}

theorem comp_ec_Ecal (hS : EmbeddedSetting M E X Z) :
    IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)) := by
  have hS' := hS
  obtain ⟨hQEF, hreg, hsnc, hZX, hXcl, hgood⟩ := hS'
  have : IsNoetherian M := hQEF.1
  refine isEffectiveCartier_comap_of_isField idealSheafComapTheorem (reducedSubschemeι X)
    (comp_ec_of_snc E hsnc) fun w hw => ?_
  by_cases hwZ : (reducedSubschemeι X).base w ∈ (Z : Set M)
  · exfalso
    have h1 := comp_mem_interior_of_isField (preimageCloseds (reducedSubschemeι X) Z) w hwZ hw
    rw [setting_interior_preimage_eq_empty X Z hXcl] at h1
    exact h1
  · obtain ⟨U, hx, k, w', J, hregY, hrsop, hEY, -, -⟩ := comp_chart hS w hwZ
    have hk : k = 0 := by
      have := hrsop.2
      rw [ringKrullDim_eq_zero_of_isField hw] at this
      exact_mod_cast this
    subst hk
    have hJ : J = ∅ := Finset.eq_empty_of_isEmpty J
    subst hJ
    rw [Finset.prod_empty, Ideal.span_singleton_one] at hEY
    have hnot : w ∉ ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).support := by
      intro hsupp
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff] at hsupp
      exact hsupp 1 (by rw [hEY]; trivial) (by rw [Scheme.basicOpen_one]; exact hx)
    intro hmem
    apply hnot
    rw [Scheme.IdealSheafData.support_comap]
    exact hmem

end Together.Embedded.XSide.Components

namespace Together.Embedded.XSide.Components

open Desingularization Together.Embedded Together.Embedded.GoodPoints

theorem comp_ideal_res {Y : Scheme.{u}} (A : Y.IdealSheafData) {V W : Y.affineOpens} (h : W.1 ≤ V.1)
    {a : Γ(Y, V.1)} (ha : A.ideal V = Ideal.span {a}) :
    A.ideal W = Ideal.span {Y.presheaf.map (homOfLE h).op a} := by
  rw [← A.map_ideal (U := W) (V := V) h, ha, Ideal.map_span, Set.image_singleton]
  rfl

theorem comp_res_res {Y : Scheme.{u}} {U V W : Y.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (a : Γ(Y, U)) :
    Y.presheaf.map (homOfLE h2).op (Y.presheaf.map (homOfLE h1).op a) =
      Y.presheaf.map (homOfLE (h2.trans h1)).op a := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem comp_ideal_prod {Y : Scheme.{u}} {ι : Type*} (s : Finset ι) (F : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (∏ t ∈ s, F t).ideal U = ∏ t ∈ s, (F t).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Ideal.one_eq_top]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ih]

theorem comp_isIrreducible_preimage_val {α : Type*} [TopologicalSpace α] {E s : Set α}
    (hs : IsIrreducible s) (hsE : s ⊆ E) : IsIrreducible ((↑) ⁻¹' s : Set E) := by
  obtain ⟨a, ha⟩ := hs.nonempty
  refine ⟨⟨⟨a, hsE ha⟩, ha⟩, fun u v hu hv ⟨b, hbs, hbu⟩ ⟨c, hcs, hcv⟩ => ?_⟩
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨d, hds, hdu, hdv⟩ := hs.2 u' v' hu' hv' ⟨b, hbs, hbu⟩ ⟨c, hcs, hcv⟩
  exact ⟨⟨d, hsE hds⟩, hds, hdu, hdv⟩

variable {M : Scheme.{u}} (E X Z : Closeds M)

def compSet : Set (Set (reducedSubscheme X)) :=
  {K | Maximal (fun s : Set (reducedSubscheme X) =>
      IsIrreducible s ∧ s ⊆ (preimageCloseds (reducedSubschemeι X) E : Set (reducedSubscheme X))) K ∧
    ¬ K ⊆ (preimageCloseds (reducedSubschemeι X) Z : Set (reducedSubscheme X))}

theorem compSet_finite [IsNoetherian M] : (compSet E X Z).Finite := by
  obtain ⟨S0, hfin, hcl, hirr, heq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (preimageCloseds (reducedSubschemeι X) E).2
  refine hfin.subset fun K hK => ?_
  obtain ⟨t, ht, hKt⟩ := (isIrreducible_iff_sUnion_isClosed.mp hK.1.prop.1) hfin.toFinset
    (by simpa using hcl) (by simpa [← heq] using hK.1.prop.2)
  have htS : t ∈ S0 := by simpa using ht
  have htE : t ⊆ (preimageCloseds (reducedSubschemeι X) E : Set (reducedSubscheme X)) := by
    show t ⊆ (preimageCloseds (reducedSubschemeι X) E).carrier
    rw [heq]; exact Set.subset_sUnion_of_mem htS
  have hKeq : K = t := le_antisymm hKt (hK.1.2 ⟨hirr t htS, htE⟩ hKt)
  rw [hKeq]; exact htS

theorem compSet_isClosed {K : Set (reducedSubscheme X)} (hK : K ∈ compSet E X Z) : IsClosed K :=
  isClosed_of_maximal_isIrreducible (preimageCloseds (reducedSubschemeι X) E).2 hK.1

variable [IsNoetherian M]

noncomputable def compFinset : Finset (Set (reducedSubscheme X)) := (compSet_finite E X Z).toFinset

theorem mem_compFinset {K : Set (reducedSubscheme X)} : K ∈ compFinset E X Z ↔ K ∈ compSet E X Z :=
  Set.Finite.mem_toFinset _

noncomputable def compD (t : Fin (compFinset E X Z).card) : Closeds (reducedSubscheme X) :=
  ⟨((compFinset E X Z).equivFin.symm t).1,
    compSet_isClosed E X Z ((mem_compFinset E X Z).mp ((compFinset E X Z).equivFin.symm t).2)⟩

theorem compD_mem (t : Fin (compFinset E X Z).card) : (compD E X Z t : Set (reducedSubscheme X)) ∈ compSet E X Z :=
  (mem_compFinset E X Z).mp ((compFinset E X Z).equivFin.symm t).2

theorem compD_injective : Function.Injective (compD E X Z) := by
  intro t t' h
  have h1 : ((compFinset E X Z).equivFin.symm t).1 = ((compFinset E X Z).equivFin.symm t').1 :=
    congrArg (fun K : Closeds (reducedSubscheme X) => (K : Set (reducedSubscheme X))) h
  exact (compFinset E X Z).equivFin.symm.injective (Subtype.ext h1)

theorem compD_surj {K : Set (reducedSubscheme X)} (hK : K ∈ compSet E X Z) :
    ∃ t, (compD E X Z t : Set (reducedSubscheme X)) = K := by
  refine ⟨(compFinset E X Z).equivFin ⟨K, (mem_compFinset E X Z).mpr hK⟩, ?_⟩
  show ((compFinset E X Z).equivFin.symm ((compFinset E X Z).equivFin ⟨K, _⟩)).1 = K
  rw [Equiv.symm_apply_apply]

end Together.Embedded.XSide.Components

namespace Together.Embedded.XSide.Components

open Desingularization Together.Embedded Together.Embedded.GoodPoints

variable {M : Scheme.{u}} {E X Z : Closeds M} [IsNoetherian M]

theorem comp_clause3 (hS : EmbeddedSetting M E X Z) (x : reducedSubscheme X)
    (hxZ : (reducedSubschemeι X).base x ∉ (Z : Set M)) :
    ∃ (U : (reducedSubscheme X).affineOpens) (hx : x ∈ U.1) (n : ℕ)
      (f : Fin n → Γ(reducedSubscheme X, U.1)) (S : Finset (Fin n)),
      IsRegularSystemOfParameters ((reducedSubscheme X).presheaf.stalk x) n
        (fun i => (reducedSubscheme X).presheaf.germ U.1 x hx (f i)) ∧
      (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (reducedSubschemeι X) E)).ideal U =
        Ideal.span {∏ i ∈ S, f i} ∧
      (∀ i ∈ S, ∃ t, (Scheme.IdealSheafData.vanishingIdeal (compD E X Z t)).ideal U = Ideal.span {f i}) ∧
      ∀ t, x ∈ (compD E X Z t : Set (reducedSubscheme X)) →
        ∃ i ∈ S, (Scheme.IdealSheafData.vanishingIdeal (compD E X Z t)).ideal U = Ideal.span {f i} := by
  classical
  obtain ⟨U, hx, k, w, J, hreg, hrsop, -, hgP, -⟩ := comp_chart hS x hxZ
  have hidx : ∀ t : {t // x ∈ (compD E X Z t : Set (reducedSubscheme X))}, ∃ j ∈ J,
      (compD E X Z t.1 : Set (reducedSubscheme X)) =
        closure {(reducedSubscheme X).fromSpecStalk x (comp_pt hrsop j)} := fun t =>
    comp_component_eq hx hrsop (preimageCloseds (reducedSubschemeι X) E) J hgP (compD_mem E X Z t.1).1 t.2
  choose jt hjtJ hjt using hidx
  have hgPt : ∀ t : {t // x ∈ (compD E X Z t : Set (reducedSubscheme X))},
      idealAt (Scheme.IdealSheafData.vanishingIdeal (compD E X Z t.1)) x =
        Ideal.span {(reducedSubscheme X).presheaf.germ U.1 x hx (w (jt t))} := by
    intro t
    rw [idealAt_eq_map_germ _ U x hx]
    have e : compD E X Z t.1 =
        ⟨closure {(reducedSubscheme X).fromSpecStalk x (comp_pt hrsop (jt t))}, isClosed_closure⟩ :=
      Closeds.ext (hjt t)
    rw [e]
    exact comp_gP_closure U hx _
  have hE0 : idealAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (reducedSubschemeι X) E)) x =
      Ideal.span {(reducedSubscheme X).presheaf.germ U.1 x hx (∏ j ∈ J, w j)} := by
    rw [idealAt_eq_map_germ _ U x hx, map_prod]; exact hgP
  obtain ⟨s0, hxs0, hs0⟩ := stalkGeneratorSpreads (reducedSubscheme X) _ U x hx _ hE0
  have hsp : ∀ t : {t // x ∈ (compD E X Z t : Set (reducedSubscheme X))}, ∃ s : Γ(reducedSubscheme X, U.1),
      x ∈ (reducedSubscheme X).basicOpen s ∧
      (Scheme.IdealSheafData.vanishingIdeal (compD E X Z t.1)).ideal ((reducedSubscheme X).affineBasicOpen s) =
        Ideal.span {((reducedSubscheme X).presheaf.map
          (homOfLE ((reducedSubscheme X).basicOpen_le s)).op (w (jt t)))} := fun t =>
    stalkGeneratorSpreads (reducedSubscheme X) _ U x hx _ (hgPt t)
  choose st hxst hst using hsp
  let s : Γ(reducedSubscheme X, U.1) := s0 * ∏ t, st t
  have hxs : x ∈ (reducedSubscheme X).basicOpen s := by
    rw [(reducedSubscheme X).mem_basicOpen s x hx, map_mul, map_prod]
    refine ((reducedSubscheme X).mem_basicOpen s0 x hx |>.mp hxs0).mul ?_
    exact Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one
      (fun t _ => ((reducedSubscheme X).mem_basicOpen (st t) x hx).mp (hxst t))
  have hle0 : (reducedSubscheme X).basicOpen s ≤ (reducedSubscheme X).basicOpen s0 := by
    rw [Scheme.basicOpen_mul]; exact inf_le_left
  have hlet : ∀ t, (reducedSubscheme X).basicOpen s ≤ (reducedSubscheme X).basicOpen (st t) := by
    intro t
    rw [Scheme.basicOpen_mul, ← Finset.mul_prod_erase Finset.univ st (Finset.mem_univ t), Scheme.basicOpen_mul]
    exact inf_le_right.trans inf_le_left
  let U' : (reducedSubscheme X).affineOpens := (reducedSubscheme X).affineBasicOpen s
  let f : Fin k → Γ(reducedSubscheme X, U'.1) := fun i =>
    (reducedSubscheme X).presheaf.map (homOfLE ((reducedSubscheme X).basicOpen_le s)).op (w i)
  have hx' : x ∈ U'.1 := hxs
  refine ⟨U', hx', k, f, J, ?_, ?_, ?_, ?_⟩
  · convert hrsop using 2 with i
    exact (reducedSubscheme X).presheaf.germ_res_apply (homOfLE ((reducedSubscheme X).basicOpen_le s)) x hx' (w i)
  · erw [comp_ideal_res _ (V := (reducedSubscheme X).affineBasicOpen s0) (W := U') hle0 hs0]
    erw [comp_res_res (Y := reducedSubscheme X),
      map_prod]
    rfl
  · intro i hi
    obtain ⟨hmax, hxK⟩ := comp_component_of_index hx hrsop (preimageCloseds (reducedSubschemeι X) E) J hgP i hi
    have hKset : closure {(reducedSubscheme X).fromSpecStalk x (comp_pt hrsop i)} ∈ compSet E X Z :=
      ⟨hmax, fun hsub => hxZ (hsub hxK)⟩
    obtain ⟨t0, ht⟩ := compD_surj E X Z hKset
    have hxt : x ∈ (compD E X Z t0 : Set (reducedSubscheme X)) := ht ▸ hxK
    let t : {t // x ∈ (compD E X Z t : Set (reducedSubscheme X))} := ⟨t0, hxt⟩
    have hti : jt t = i := by
      have e1 := comp_gP_closure U hx (comp_pt hrsop (jt t))
      have e2 := comp_gP_closure U hx (comp_pt hrsop i)
      have hcl : closure {(reducedSubscheme X).fromSpecStalk x (comp_pt hrsop (jt t))} =
          closure {(reducedSubscheme X).fromSpecStalk x (comp_pt hrsop i)} := (hjt t).symm.trans ht
      have heq : (comp_pt hrsop (jt t)).asIdeal = (comp_pt hrsop i).asIdeal := by
        rw [← e1, ← e2]
        congr 2
      apply comp_rsop_eq_of_mem hrsop
      show _ ∈ (comp_pt hrsop i).asIdeal
      rw [← heq]; exact Ideal.subset_span rfl
    refine ⟨t0, ?_⟩
    erw [comp_ideal_res _ (V := (reducedSubscheme X).affineBasicOpen (st t)) (W := U')
      (hlet t) (hst t)]
    erw [comp_res_res (Y := reducedSubscheme X), hti]
    rfl
  · intro t0 hxt
    let t : {t // x ∈ (compD E X Z t : Set (reducedSubscheme X))} := ⟨t0, hxt⟩
    refine ⟨jt t, hjtJ t, ?_⟩
    erw [comp_ideal_res _ (V := (reducedSubscheme X).affineBasicOpen (st t)) (W := U')
      (hlet t) (hst t)]
    erw [comp_res_res (Y := reducedSubscheme X)]
    rfl

end Together.Embedded.XSide.Components

namespace Together.Embedded.XSide.Components

open Desingularization Together.Embedded Together.Embedded.GoodPoints

theorem comp_gP_eq_top {Y : Scheme.{u}} (U : Y.affineOpens) {y : Y} (hy : y ∈ U.1) (K : Closeds Y)
    (hyK : y ∉ (K : Set Y)) : gP U hy K = ⊤ := by
  by_contra hne
  apply hyK
  have hle : gP U hy K ≤ (IsLocalRing.closedPoint (Y.presheaf.stalk y)).asIdeal :=
    IsLocalRing.le_maximalIdeal hne
  have h := fromSpecStalk_mem_of_map_le K U hy _ hle
  rwa [Scheme.fromSpecStalk_closedPoint] at h

variable {M : Scheme.{u}} {E X Z : Closeds M} [IsNoetherian M]

theorem comp_clause5a (hS : EmbeddedSetting M E X Z) (C : Set (E : Set M))
    (hC : C ∈ irreducibleComponents (E : Set M)) (t t' : Fin (compFinset E X Z).card) (htt : t ≠ t')
    (h1 : (reducedSubschemeι X).base '' (compD E X Z t : Set (reducedSubscheme X)) ⊆ Subtype.val '' C)
    (h2 : (reducedSubschemeι X).base '' (compD E X Z t' : Set (reducedSubscheme X)) ⊆ Subtype.val '' C) :
    (compD E X Z t : Set (reducedSubscheme X)) ∩ compD E X Z t' ⊆
      preimageCloseds (reducedSubschemeι X) Z := by
  rintro x ⟨hxt, hxt'⟩
  by_contra hxZ
  obtain ⟨U, hx, k, w, J, hreg, hrsop, -, hgP, h5⟩ := comp_chart hS x hxZ
  have hCcl : IsClosed (Subtype.val '' C : Set M) :=
    E.2.isClosedEmbedding_subtypeVal.isClosedMap C (isClosed_of_mem_irreducibleComponents C hC)
  let El : Closeds M := ⟨Subtype.val '' C, hCcl⟩
  have hmax : Maximal (fun s : Set M => IsIrreducible s ∧ s ⊆ (E : Set M)) (El : Set M) := by
    refine ⟨⟨hC.prop.image _ continuous_subtype_val.continuousOn, Subtype.coe_image_subset _ _⟩,
      fun s hs hle => ?_⟩
    have hpre := comp_isIrreducible_preimage_val hs.1 hs.2
    have hCle : C ⊆ ((↑) ⁻¹' s : Set (E : Set M)) := fun c hc => hle ⟨c, hc, rfl⟩
    have hsub := hC.2 hpre hCle
    intro z hz
    exact ⟨⟨z, hs.2 hz⟩, hsub hz, rfl⟩
  have hxEl : (reducedSubschemeι X).base x ∈ (El : Set M) := h1 ⟨x, hxt, rfl⟩
  obtain ⟨j, -, hj⟩ := h5 El hmax hxEl
  obtain ⟨a, -, ha⟩ := comp_component_eq hx hrsop _ J hgP (compD_mem E X Z t).1 hxt
  obtain ⟨a', -, ha'⟩ := comp_component_eq hx hrsop _ J hgP (compD_mem E X Z t').1 hxt'
  have hja : j = a := by
    have hmem : (reducedSubscheme X).fromSpecStalk x (comp_pt hrsop a) ∈ (compD E X Z t : Set (reducedSubscheme X)) := by
      rw [ha]; exact subset_closure rfl
    exact comp_rsop_eq_of_mem hrsop (hj (comp_pt hrsop a) (h1 ⟨_, hmem, rfl⟩))
  have hja' : j = a' := by
    have hmem : (reducedSubscheme X).fromSpecStalk x (comp_pt hrsop a') ∈ (compD E X Z t' : Set (reducedSubscheme X)) := by
      rw [ha']; exact subset_closure rfl
    exact comp_rsop_eq_of_mem hrsop (hj (comp_pt hrsop a') (h2 ⟨_, hmem, rfl⟩))
  apply htt
  apply compD_injective E X Z
  apply Closeds.ext
  rw [ha, ha', ← hja, ← hja']

theorem comp_eq_off (hS : EmbeddedSetting M E X Z) :
    ∀ U : (reducedSubscheme X).affineOpens, Disjoint (U.1 : Set (reducedSubscheme X))
      (((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).support : Set (reducedSubscheme X)) →
      (∏ t, Scheme.IdealSheafData.vanishingIdeal (compD E X Z t)).ideal U =
        ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).ideal U := by
  classical
  intro U hU
  rw [U.2.ideal_ext_iff]
  intro y hyU
  have hyZ : (reducedSubschemeι X).base y ∉ (Z : Set M) := by
    intro hz
    refine Set.disjoint_left.mp hU hyU ?_
    rw [comp_support_comap_eq Z]
    exact hz
  obtain ⟨U', hy', k, w, J, hreg, hrsop, hEY, hgP, -⟩ := comp_chart hS y hyZ
  rw [map_germ_ideal_eq _ U U' hyU hy', map_germ_ideal_eq _ U U' hyU hy', hEY, comp_ideal_prod,
    Ideal.map_span, Set.image_singleton, map_prod]
  have hmp := map_prod (Ideal.mapHom ((reducedSubscheme X).presheaf.germ U'.1 y hy').hom)
    (fun t => (Scheme.IdealSheafData.vanishingIdeal (compD E X Z t)).ideal U') Finset.univ
  have hmp' : Ideal.map ((reducedSubscheme X).presheaf.germ U'.1 y hy').hom
      (∏ t, (Scheme.IdealSheafData.vanishingIdeal (compD E X Z t)).ideal U') =
      ∏ t, Ideal.map ((reducedSubscheme X).presheaf.germ U'.1 y hy').hom
        ((Scheme.IdealSheafData.vanishingIdeal (compD E X Z t)).ideal U') := hmp
  rw [hmp']
  change ∏ t, gP U' hy' (compD E X Z t) = _
  rw [← Ideal.prod_span_singleton]
  rw [← Finset.prod_filter_of_ne (p := fun t => y ∈ (compD E X Z t : Set (reducedSubscheme X)))
    (fun t _ hne => by
      by_contra hyt
      exact hne (by rw [comp_gP_eq_top U' hy' _ hyt]; exact Ideal.one_eq_top.symm))]
  have hidx : ∀ t, y ∈ (compD E X Z t : Set (reducedSubscheme X)) → ∃ j ∈ J,
      (compD E X Z t : Set (reducedSubscheme X)) =
        closure {(reducedSubscheme X).fromSpecStalk y (comp_pt hrsop j)} := fun t ht =>
    comp_component_eq hy' hrsop _ J hgP (compD_mem E X Z t).1 ht
  have hgPj : ∀ t (ht : y ∈ (compD E X Z t : Set (reducedSubscheme X))),
      gP U' hy' (compD E X Z t) = Ideal.span {((reducedSubscheme X).presheaf.germ U'.1 y hy'
        (w (Classical.choose (hidx t ht))))} := by
    intro t ht
    have hspec := (Classical.choose_spec (hidx t ht)).2
    generalize Classical.choose (hidx t ht) = j at hspec ⊢
    have e : compD E X Z t = ⟨closure {((reducedSubscheme X).fromSpecStalk y
        (comp_pt hrsop j))}, isClosed_closure⟩ := Closeds.ext hspec
    rw [e]
    exact comp_gP_closure U' hy' _
  refine Finset.prod_bij (fun t ht => Classical.choose (hidx t (Finset.mem_filter.mp ht).2))
    (fun t ht => (Classical.choose_spec (hidx t (Finset.mem_filter.mp ht).2)).1) ?_ ?_
    (fun t ht => hgPj t (Finset.mem_filter.mp ht).2)
  · intro t1 ht1 t2 ht2 h12
    apply compD_injective E X Z
    apply Closeds.ext
    rw [(Classical.choose_spec (hidx t1 (Finset.mem_filter.mp ht1).2)).2,
      (Classical.choose_spec (hidx t2 (Finset.mem_filter.mp ht2).2)).2, h12]
  · intro i hi
    obtain ⟨hmax, hxK⟩ := comp_component_of_index hy' hrsop _ J hgP i hi
    have hKset : closure {(reducedSubscheme X).fromSpecStalk y (comp_pt hrsop i)} ∈ compSet E X Z :=
      ⟨hmax, fun hsub => hyZ (hsub hxK)⟩
    obtain ⟨t0, ht0⟩ := compD_surj E X Z hKset
    have hyt : y ∈ (compD E X Z t0 : Set (reducedSubscheme X)) := ht0 ▸ hxK
    refine ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt⟩, ?_⟩
    have e1 := hgPj t0 hyt
    have e2 : gP U' hy' (compD E X Z t0) = (comp_pt hrsop i).asIdeal := by
      have e : compD E X Z t0 = ⟨closure {(reducedSubscheme X).fromSpecStalk y (comp_pt hrsop i)},
          isClosed_closure⟩ := Closeds.ext ht0
      rw [e]; exact comp_gP_closure U' hy' _
    apply comp_rsop_eq_of_mem hrsop
    show _ ∈ (comp_pt hrsop i).asIdeal
    rw [← e2, e1]
    exact Ideal.subset_span rfl

end Together.Embedded.XSide.Components

namespace Together.Embedded.XSide.Components

open Desingularization Together.Embedded Together.Embedded.GoodPoints

variable {M : Scheme.{u}} {E X Z : Closeds M}

theorem comp_notMem_E_of_isField (hS : EmbeddedSetting M E X Z) (w : reducedSubscheme X)
    (hw : IsField ((reducedSubscheme X).presheaf.stalk w)) :
    (reducedSubschemeι X).base w ∉ (E : Set M) := by
  have hS' := hS
  obtain ⟨hQEF, hreg, hsnc, hZX, hXcl, hgood⟩ := hS'
  have : IsNoetherian M := hQEF.1
  by_cases hwZ : (reducedSubschemeι X).base w ∈ (Z : Set M)
  · exfalso
    have h1 := comp_mem_interior_of_isField (preimageCloseds (reducedSubschemeι X) Z) w hwZ hw
    rw [setting_interior_preimage_eq_empty X Z hXcl] at h1
    exact h1
  · obtain ⟨U, hx, k, w', J, hregY, hrsop, hEY, -, -⟩ := comp_chart hS w hwZ
    have hk : k = 0 := by
      have := hrsop.2
      rw [ringKrullDim_eq_zero_of_isField hw] at this
      exact_mod_cast this
    subst hk
    have hJ : J = ∅ := Finset.eq_empty_of_isEmpty J
    subst hJ
    rw [Finset.prod_empty, Ideal.span_singleton_one] at hEY
    have hnot : w ∉ ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).support := by
      intro hsupp
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff] at hsupp
      exact hsupp 1 (by rw [hEY]; trivial) (by rw [Scheme.basicOpen_one]; exact hx)
    intro hmem
    apply hnot
    rw [comp_support_comap_eq E]
    exact hmem

theorem comp_support_prod_subset {Y : Scheme.{u}} {ι : Type*} (s : Finset ι) (F : ι → Y.IdealSheafData) :
    ((∏ p ∈ s, F p).support : Set Y) ⊆ ⋃ p ∈ s, ((F p).support : Set Y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
    intro y hy; exact absurd hy (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul]
    rintro y (hy | hy)
    · exact Set.mem_biUnion (Finset.mem_insert_self a s) hy
    · obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp (ih hy)
      exact Set.mem_biUnion (Finset.mem_insert_of_mem hp) hyp

end Together.Embedded.XSide.Components

open Desingularization Together.Embedded Together.Embedded.XSide.Components

theorem Together.Embedded.XSide.componentsExist : Together.Embedded.XSide.ComponentsExist.{u} := by
  intro hSL hBE hBC hBP M E X Z hS
  classical
  have hS' := hS
  obtain ⟨hQEF, hreg, hsnc, hZX, hXcl, hgood⟩ := hS'
  have : IsNoetherian M := hQEF.1
  have h𝓔 := comp_ec_Ecal hS
  obtain ⟨N, hdiv, hcsupp⟩ := Division.exists_division_of_eq_off_support
    ((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X))
    (∏ t, Scheme.IdealSheafData.vanishingIdeal (compD E X Z t))
    ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)) h𝓔 (comp_eq_off hS)

  let P : Finset (Fin (compFinset E X Z).card × Fin (compFinset E X Z).card) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ∃ C ∈ irreducibleComponents (E : Set M),
      (reducedSubschemeι X).base '' (compD E X Z p.1 : Set (reducedSubscheme X)) ⊆ Subtype.val '' C ∧
      (reducedSubschemeι X).base '' (compD E X Z p.2 : Set (reducedSubscheme X)) ⊆ Subtype.val '' C)
  let Pi : (reducedSubscheme X).IdealSheafData := ∏ p ∈ P,
    (Scheme.IdealSheafData.vanishingIdeal (compD E X Z p.1) ⊔ Scheme.IdealSheafData.vanishingIdeal (compD E X Z p.2))
  let c := Division.idealSheafColon
    (((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)) ^ N *
      ∏ t, Scheme.IdealSheafData.vanishingIdeal (compD E X Z t))
    ((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X))

  have hsupp : ((Pi * c).support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z := by
    rw [Scheme.IdealSheafData.support_mul]
    rintro y (hy | hy)
    · obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp (comp_support_prod_subset P _ hy)
      obtain ⟨-, hne, C, hC, h1, h2⟩ := Finset.mem_filter.mp hp
      rw [Scheme.IdealSheafData.support_sup] at hyp
      simp only [Closeds.coe_inf, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hyp
      exact comp_clause5a hS C hC p.1 p.2 hne h1 h2 hyp
    · have h := hcsupp hy
      rw [comp_support_comap_eq Z] at h
      exact h

  have hblow : ∀ (Ψ : (reducedSubscheme X).IdealSheafData) (T : Scheme.{u}) (g : T ⟶ reducedSubscheme X),
      (Ψ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z →
      IsBlowup g (Ψ * (Pi * c) * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)) →
      IsEffectiveCartier (Pi.comap g) ∧
        ∀ t, IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal (compD E X Z t)).comap g) := by
    intro Ψ T g hΨ hg
    obtain ⟨hTn, hTr, -, -, hΘ, hSig⟩ := common_blowup hBC hBP hS Ψ (Pi * c) hΨ hsupp g hg
    rw [Scheme.IdealSheafData.comap_mul] at hΘ
    have hPi := liftM_isEffectiveCartier_left hΘ
    have hc := liftM_isEffectiveCartier_right hΘ
    refine ⟨hPi, ?_⟩

    have hET : IsEffectiveCartier (((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)).comap g) := by
      rw [← Scheme.IdealSheafData.comap_comp]
      refine isEffectiveCartier_comap_of_isField idealSheafComapTheorem (g ≫ reducedSubschemeι X)
        (comp_ec_of_snc E hsnc) fun w hw => ?_
      have hnot := common_notMem_support_of_isField_blowup g _ hg w hw
      have hiso := common_isIso_stalkMap_of_notMem g _ hg w hnot
      have hfield : IsField ((reducedSubscheme X).presheaf.stalk (g.base w)) :=
        MulEquiv.isField hw (asIso (g.stalkMap w)).commRingCatIsoToRingEquiv.toMulEquiv
      have hE := comp_notMem_E_of_isField hS (g.base w) hfield
      intro hmem
      apply hE
      have h2 : (g ≫ reducedSubschemeι X).base w ∈
          ((Scheme.IdealSheafData.vanishingIdeal E).support : Set M) := hmem
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
      exact h2
    have hprod : IsEffectiveCartier ((((Scheme.IdealSheafData.vanishingIdeal E).comap (reducedSubschemeι X)) *
        c).comap g) := by
      rw [Scheme.IdealSheafData.comap_mul]; exact comp_ec_mul hET hc
    rw [hdiv, Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_finset_prod] at hprod
    have hK := liftM_isEffectiveCartier_right hprod
    intro t
    exact comp_ec_of_prod Finset.univ _ hK t (Finset.mem_univ t)
  refine ⟨Pi * c, (compFinset E X Z).card, compD E X Z, hsupp, fun t => ?_, fun x hx => comp_clause3 hS x hx,
    fun Ψ T g hΨ hg => (hblow Ψ T g hΨ hg).2, ?_⟩
  · obtain ⟨hmax, hnot⟩ := compD_mem E X Z t
    exact ⟨hmax.prop.1, hnot, hmax.prop.2⟩
  · intro C hC t t' htt h1 h2
    refine ⟨comp_clause5a hS C hC t t' htt h1 h2, fun Ψ T g hΨ hg => ?_⟩
    have hPi := (hblow Ψ T g hΨ hg).1
    rw [Scheme.IdealSheafData.comap_finset_prod] at hPi
    exact comp_ec_of_prod P _ hPi (t, t') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htt, C, hC, h1, h2⟩)

