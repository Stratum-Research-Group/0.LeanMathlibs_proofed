import Mathlib
import Desingularization.Statements
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Desingularization.KummerCovers.RegularLocalRingDomain
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Together.Embedded.Statement
import Together.Embedded.ELeaves
import Together.Embedded.FinalParts.Defs
import Together.Embedded.FinalParts.IdealAtTools
import Together.Embedded.FinalCall
import Together.Embedded.PLeaves.Snc
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.GoodPoints
import Together.Embedded.ThirdBlowup.Stalks
import Together.Embedded.FinalParts.CartierComapOffZ

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.CartierOffZ

open Desingularization
open Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
  (eq_unit_mul_prod_pow_of_prod_mem_radical prime_of_isRegularSystemOfParameters
    not_mem_span_singleton_of_isRegularSystemOfParameters ne_zero_of_isRegularSystemOfParameters
    isDomain_of_isRegularLocalRing)

theorem ringEquiv_mem_nonZeroDivisors {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {a : R}
    (ha : a ∈ nonZeroDivisors R) : e a ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff] at ha ⊢
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h0 : a * e.symm x = 0 := e.injective (by simp [hx])
    simpa using congrArg e (ha.1 _ h0)
  · have h0 : e.symm x * a = 0 := e.injective (by simp [hx])
    simpa using congrArg e (ha.2 _ h0)

theorem eq_of_pow_dvd_of_not_pow_succ_dvd {R : Type*} [CommMonoid R] {p g : R} {a b : ℕ}
    (ha : p ^ a ∣ g) (ha' : ¬ p ^ (a + 1) ∣ g) (hb : p ^ b ∣ g) (hb' : ¬ p ^ (b + 1) ∣ g) : a = b := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact ha' ((pow_dvd_pow p (Nat.succ_le_of_lt h)).trans hb)
  · exact hb' ((pow_dvd_pow p (Nat.succ_le_of_lt h)).trans ha)

theorem pow_exact_dvd_unit_mul_prod {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} (x : Fin m → R)
    (hp : ∀ i, Prime (x i)) (hne : ∀ i j, i ≠ j → ¬ x i ∣ x j) (e : Rˣ) (a : Fin m → ℕ) (i : Fin m) :
    x i ^ a i ∣ (e : R) * ∏ j, x j ^ a j ∧ ¬ x i ^ (a i + 1) ∣ (e : R) * ∏ j, x j ^ a j := by
  classical
  have hsplit : (e : R) * ∏ j, x j ^ a j =
      x i ^ a i * ((e : R) * ∏ j ∈ Finset.univ.erase i, x j ^ a j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ a j) (Finset.mem_univ i)]; ring
  rw [hsplit]
  refine ⟨dvd_mul_right _ _, fun h => ?_⟩
  rw [pow_succ] at h
  have hne0 : x i ^ a i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
  have h2 : x i ∣ (e : R) * ∏ j ∈ Finset.univ.erase i, x j ^ a j := (mul_dvd_mul_iff_left hne0).mp h
  rcases (hp i).dvd_or_dvd h2 with h3 | h3
  · exact (hp i).not_isUnit (isUnit_of_dvd_unit h3 e.isUnit)
  · obtain ⟨j, hj, h4⟩ := ((hp i).dvd_finsetProd_iff _).mp h3
    exact hne i j (Finset.ne_of_mem_erase hj).symm ((hp i).dvd_of_dvd_pow h4)

theorem idealAt_eq_top_of_notMem {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y)
    (hy : y ∉ (I.support : Set Y)) : idealAt I y = ⊤ := by
  by_contra h
  apply hy
  have h1 := (ThirdBlowup.fromSpecStalk_mem_support_iff I y (IsLocalRing.closedPoint _)).mpr
    (IsLocalRing.le_maximalIdeal h)
  rwa [Scheme.fromSpecStalk_closedPoint] at h1

theorem isInvertibleAt_of_notMem {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y)
    (hy : y ∉ (I.support : Set Y)) : IsInvertibleAt I y :=
  ⟨1, one_mem _, by rw [idealAt_eq_top_of_notMem I y hy, Ideal.span_singleton_one]⟩

theorem isInvertibleAt_comap_of_isOpenImmersion {Y X : Scheme.{u}} (h : Y ⟶ X) [IsOpenImmersion h]
    (I : X.IdealSheafData) (y : Y) (hI : IsInvertibleAt I (h.base y)) :
    IsInvertibleAt (I.comap h) y := by
  obtain ⟨f, hf, hIf⟩ := hI
  refine ⟨(h.stalkMap y).hom f, ringEquiv_mem_nonZeroDivisors
    (asIso (h.stalkMap y)).commRingCatIsoToRingEquiv hf, ?_⟩
  rw [ThirdBlowup.idealAt_comap, hIf, Ideal.map_span, Set.image_singleton]

theorem idealAt_eq_of_idealAt_comap_eq {Y X : Scheme.{u}} (h : Y ⟶ X) [IsOpenImmersion h]
    (I J : X.IdealSheafData) (y : Y) (hIJ : idealAt (I.comap h) y = idealAt (J.comap h) y) :
    idealAt I (h.base y) = idealAt J (h.base y) := by
  rw [ThirdBlowup.idealAt_comap, ThirdBlowup.idealAt_comap] at hIJ
  have hb : Function.Bijective (h.stalkMap y).hom :=
    (asIso (h.stalkMap y)).commRingCatIsoToRingEquiv.bijective
  rw [← Ideal.comap_map_of_bijective _ hb (I := idealAt I (h.base y)), hIJ,
    Ideal.comap_map_of_bijective _ hb]

theorem isInvertibleAt_finset_prod_pow {Y : Scheme.{u}} {ι : Type*} (F : Finset ι)
    (I : ι → Y.IdealSheafData) (n : ι → ℕ) (y : Y) (h : ∀ i ∈ F, IsInvertibleAt (I i) y) :
    IsInvertibleAt (∏ i ∈ F, I i ^ n i) y := by
  classical
  choose! a ha hIa using h
  refine ⟨∏ i ∈ F, a i ^ n i, prod_mem fun i hi => pow_mem (ha i hi) _, ?_⟩
  rw [IdealAtTools.idealAt_finset_prod]
  rw [Finset.prod_congr rfl fun i hi => by
    rw [IdealAtTools.idealAt_pow, hIa i hi, Ideal.span_singleton_pow]]
  exact Ideal.prod_span_singleton _ _

abbrev offOpen {M M₃ : Scheme.{u}} (π : M₃ ⟶ M) (Z : Closeds M) : M₃.Opens := π ⁻¹ᵁ complOpens Z

abbrev offMap {M M₃ : Scheme.{u}} (π : M₃ ⟶ M) (Z : Closeds M) : (offOpen π Z).toScheme ⟶ M :=
  (offOpen π Z).ι ≫ π

instance isOpenImmersion_offMap {M M₃ : Scheme.{u}} (π : M₃ ⟶ M) (Z : Closeds M)
    [IsIso (π ∣_ complOpens Z)] : IsOpenImmersion (offMap π Z) := by
  rw [offMap, ← morphismRestrict_ι]; infer_instance

theorem exists_offMap_eq {M M₃ : Scheme.{u}} (π : M₃ ⟶ M) (Z : Closeds M) [IsIso (π ∣_ complOpens Z)]
    (y : M) (hy : y ∉ (Z : Set M)) : ∃ v : (offOpen π Z).toScheme, (offMap π Z).base v = y := by
  let u : (complOpens Z).toScheme := ⟨y, hy⟩
  refine ⟨(inv (π ∣_ complOpens Z)).base u, ?_⟩
  have h1 : (offMap π Z).base ((inv (π ∣_ complOpens Z)).base u) =
      (complOpens Z).ι.base ((inv (π ∣_ complOpens Z) ≫ (π ∣_ complOpens Z)).base u) := by
    rw [offMap, ← morphismRestrict_ι]; rfl
  rw [h1, IsIso.inv_hom_id]; rfl

theorem isIso_stalkMap_of_notMem {M M₃ : Scheme.{u}} (π : M₃ ⟶ M) (Z : Closeds M)
    [IsIso (π ∣_ complOpens Z)] (w : M₃) (hw : π.base w ∉ (Z : Set M)) : IsIso (π.stalkMap w) := by
  let v : (offOpen π Z).toScheme := ⟨w, hw⟩
  have h := Scheme.Hom.stalkMap_comp (offOpen π Z).ι π v
  have : IsIso (π.stalkMap ((offOpen π Z).ι.base v) ≫ (offOpen π Z).ι.stalkMap v) := by
    rw [← h]; exact (inferInstance : IsIso ((offMap π Z).stalkMap v))
  exact IsIso.of_isIso_comp_right (π.stalkMap ((offOpen π Z).ι.base v)) ((offOpen π Z).ι.stalkMap v)

theorem isInvertibleAt_offOpen {M M₃ : Scheme.{u}} (E Z : Closeds M) (π : M₃ ⟶ M)
    [IsIso (π ∣_ complOpens Z)]
    (hsnc : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E))
    (J₄ : M₃.IdealSheafData)
    (hinv : ∀ x : M₃, IsStrictNormalCrossingsAt
      (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π (Z ⊔ E))) x →
      ∃ f ∈ nonZeroDivisors (M₃.presheaf.stalk x), idealAt J₄ x = Ideal.span {f})
    (v : (offOpen π Z).toScheme) : IsInvertibleAt (J₄.comap (offOpen π Z).ι) v := by
  apply isInvertibleAt_comap_of_isOpenImmersion
  apply hinv
  apply (snc_isStrictNormalCrossingsAt_comap_iff (offOpen π Z).ι _ v).mp
  have key : (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π (Z ⊔ E))).comap (offOpen π Z).ι =
      (Scheme.IdealSheafData.vanishingIdeal (Z ⊔ E)).comap (offMap π Z) := by
    rw [snc_comap_vanishingIdeal, snc_comap_vanishingIdeal]
    congr 1
  rw [key]
  apply (snc_isStrictNormalCrossingsAt_comap_iff (offMap π Z) _ v).mpr
  have hv : (offMap π Z).base v ∈ complOpens Z := v.2
  refine sncAtOfEqOnOpen M E (Z ⊔ E) (complOpens Z) ?_ _ hv (hsnc _)
  ext y
  simp only [complOpens, TopologicalSpace.Opens.coe_mk, Set.mem_inter_iff, Set.mem_compl_iff,
    TopologicalSpace.Closeds.coe_sup, Set.mem_union, SetLike.mem_coe]
  tauto

def closureCloseds {M : Scheme.{u}} (s : Set M) : Closeds M := ⟨closure s, isClosed_closure⟩

theorem coe_closureCloseds {M : Scheme.{u}} {s : Set M} (hs : IsClosed s) :
    (closureCloseds s : Set M) = s := hs.closure_eq

theorem exists_components {M : Scheme.{u}} [IsNoetherian M] (E : Closeds M) :
    ∃ F : Finset (Set M), (∀ s ∈ F, Maximal (fun t : Set M => IsIrreducible t ∧ t ⊆ (E : Set M)) s) ∧
      ∀ y ∈ (E : Set M), ∃ s ∈ F, y ∈ s := by
  classical
  obtain ⟨𝒮, hfin, hcl, hirr, hE⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible E.isClosed
  have hsub : ∀ c : Set M, IsIrreducible c → c ⊆ (E : Set M) → ∃ t ∈ 𝒮, c ⊆ t := by
    intro c hc hcE
    obtain ⟨z, hz, hcz⟩ := isIrreducible_iff_sUnion_isClosed.mp hc hfin.toFinset
      (fun z hz => hcl z (hfin.mem_toFinset.mp hz)) (by rw [hfin.coe_toFinset, ← hE]; exact hcE)
    exact ⟨z, hfin.mem_toFinset.mp hz, hcz⟩
  have hmax : ∀ t ∈ 𝒮, (∀ t' ∈ 𝒮, t ⊆ t' → t' ⊆ t) →
      Maximal (fun t : Set M => IsIrreducible t ∧ t ⊆ (E : Set M)) t := by
    intro t ht htmax
    refine ⟨⟨hirr t ht, by rw [hE]; exact Set.subset_sUnion_of_mem ht⟩, fun c hc htc => ?_⟩
    obtain ⟨t', ht', hct'⟩ := hsub c hc.1 hc.2
    exact hct'.trans (htmax t' ht' (htc.trans hct'))
  refine ⟨hfin.toFinset.filter
      (fun t => Maximal (fun t : Set M => IsIrreducible t ∧ t ⊆ (E : Set M)) t),
    fun s hs => (Finset.mem_filter.mp hs).2, fun y hy => ?_⟩
  have hT : {t | t ∈ 𝒮 ∧ y ∈ t}.Finite := hfin.subset fun t ht => ht.1
  have hne : {t | t ∈ 𝒮 ∧ y ∈ t}.Nonempty := by
    rw [hE] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    exact ⟨t, ht, hyt⟩
  obtain ⟨m, hm⟩ := hT.exists_maximal hne
  refine ⟨m, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hm.1.1,
    hmax m hm.1.1 fun t' ht' hmt' => ?_⟩, hm.1.2⟩
  exact hm.2 ⟨ht', hmt' hm.1.2⟩ hmt'

theorem subset_of_idealAt_le {M : Scheme.{u}} {s s' : Set M} (hs : IsIrreducible s) (hsc : IsClosed s)
    (hs'c : IsClosed s') {x : M} (hx : x ∈ s)
    (h : idealAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s')) x ≤
      idealAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s)) x) : s ⊆ s' := by
  have hη := hs.isGenericPoint_genericPoint_closure
  rw [hsc.closure_eq] at hη
  obtain ⟨Q, hQ⟩ : hs.genericPoint ∈ Set.range (M.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]; exact hη.specializes hx
  obtain ⟨U, hxU⟩ := Exponent.exists_affineOpen_mem x
  have h1 : M.fromSpecStalk x Q ∈ ((closureCloseds s : Closeds M) : Set M) := by
    rw [hQ, coe_closureCloseds hsc]; exact hη.mem
  have h2 := GoodPoints.map_le_of_fromSpecStalk_mem _ U hxU Q h1
  rw [← idealAt_eq_map_germ] at h2
  have h3 := GoodPoints.fromSpecStalk_mem_of_map_le (closureCloseds s') U hxU Q
    (by rw [← idealAt_eq_map_germ]; exact h.trans h2)
  rw [hQ, coe_closureCloseds hs'c] at h3
  rw [← hη.def]
  exact closure_minimal (Set.singleton_subset_iff.mpr h3) hs'c

theorem idealAt_component_eq {M : Scheme.{u}} {E : Closeds M} {x : M}
    [IsRegularLocalRing (M.presheaf.stalk x)] (U : M.affineOpens) (hx : x ∈ U.1) {n : ℕ}
    (f : Fin n → Γ(M, U.1)) (S : Finset (Fin n))
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun i => M.presheaf.germ U.1 x hx (f i)))
    (hE : (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ i ∈ S, f i})
    {s : Set M} (hs : Maximal (fun t : Set M => IsIrreducible t ∧ t ⊆ (E : Set M)) s) (hxs : x ∈ s) :
    ∃ i ∈ S, idealAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s)) x =
      Ideal.span {M.presheaf.germ U.1 x hx (f i)} := by
  have hsc : IsClosed s := GoodPoints.isClosed_of_maximal_isIrreducible E.isClosed hs
  obtain ⟨i, hiS, hi⟩ := GoodPoints.component_ideal_eq_span_germ U hx f S hf hE (closureCloseds s)
    (by rw [coe_closureCloseds hsc]; exact hs) (by rw [coe_closureCloseds hsc]; exact hxs)
  exact ⟨i, hiS, by rw [idealAt_eq_map_germ _ U x hx]; exact hi⟩

theorem isInvertibleAt_component {M : Scheme.{u}} (E : Closeds M) (hreg : IsRegular M)
    (hsnc : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E)) {s : Set M}
    (hs : Maximal (fun t : Set M => IsIrreducible t ∧ t ⊆ (E : Set M)) s) (x : M) :
    IsInvertibleAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s)) x := by
  have hsc : IsClosed s := GoodPoints.isClosed_of_maximal_isIrreducible E.isClosed hs
  by_cases hxs : x ∈ s
  · have : IsRegularLocalRing (M.presheaf.stalk x) := hreg x
    have : IsDomain (M.presheaf.stalk x) := isDomain_of_isRegularLocalRing _
    obtain ⟨-, U, hxU, n, f, S, hf, hEU⟩ := hsnc x
    obtain ⟨i, -, hi⟩ := idealAt_component_eq U hxU f S hf hEU hs hxs
    exact ⟨_, mem_nonZeroDivisors_of_ne_zero (ne_zero_of_isRegularSystemOfParameters hf i), hi⟩
  · exact isInvertibleAt_of_notMem _ x (by
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, coe_closureCloseds hsc]; exact hxs)

theorem idealAt_eq_prod_components {M Y : Scheme.{u}} (E : Closeds M) (hreg : IsRegular M)
    (hsnc : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E))
    (F : Finset (Set M)) (hF : ∀ s ∈ F, Maximal (fun t : Set M => IsIrreducible t ∧ t ⊆ (E : Set M)) s)
    (hcover : ∀ y ∈ (E : Set M), ∃ s ∈ F, y ∈ s) (n : Set M → ℕ)
    (g : Y ⟶ M) [IsOpenImmersion g] (J : Y.IdealSheafData)
    (hJsupp : ∀ q ∈ (J.support : Set Y), g.base q ∈ (E : Set M)) (v : Y) (hJv : IsInvertibleAt J v)
    (hn : ∀ s ∈ F, g.base v ∈ s → ∀ d γ : Y.presheaf.stalk v,
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (closureCloseds s)).comap g) v = Ideal.span {d} →
        idealAt J v = Ideal.span {γ} → d ^ n s ∣ γ ∧ ¬ d ^ (n s + 1) ∣ γ) :
    idealAt J v = idealAt ((∏ s ∈ F, Scheme.IdealSheafData.vanishingIdeal (closureCloseds s) ^ n s).comap g) v := by
  classical
  have : IsRegularLocalRing (M.presheaf.stalk (g.base v)) := hreg _
  have : IsDomain (M.presheaf.stalk (g.base v)) := isDomain_of_isRegularLocalRing _
  let φ := (asIso (g.stalkMap v)).commRingCatIsoToRingEquiv
  have : IsRegularLocalRing (Y.presheaf.stalk v) := IsRegularLocalRing.of_ringEquiv φ
  have : IsDomain (Y.presheaf.stalk v) := isDomain_of_isRegularLocalRing _
  obtain ⟨-, U, hxU, m, f, S, hf, hEU⟩ := hsnc (g.base v)
  obtain ⟨f', hf'eq⟩ : ∃ f' : Fin m → Y.presheaf.stalk v,
      ∀ i, f' i = (g.stalkMap v).hom (M.presheaf.germ U.1 (g.base v) hxU (f i)) := ⟨_, fun _ => rfl⟩
  have hf'R : IsRegularSystemOfParameters (Y.presheaf.stalk v) m f' := by
    have h := snc_isRegularSystemOfParameters_map_ringEquiv φ hf
    convert h using 2 with i
    exact hf'eq i
  obtain ⟨γ, -, hJγ⟩ := hJv

  have hEv : idealAt ((Scheme.IdealSheafData.vanishingIdeal E).comap g) v =
      Ideal.span {∏ i ∈ S, f' i} := by
    rw [ThirdBlowup.idealAt_comap, idealAt_eq_map_germ _ U _ hxU, hEU, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, map_prod, map_prod]
    simp only [hf'eq]
  have hrad : ∏ i ∈ S, f' i ∈ (Ideal.span {γ}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hle, hP⟩
    have h1 := (ThirdBlowup.fromSpecStalk_mem_support_iff J v ⟨P, hP⟩).mpr (by rw [hJγ]; exact hle)
    have h2 := hJsupp _ h1
    have h3 := (ThirdBlowup.fromSpecStalk_mem_support_iff
      ((Scheme.IdealSheafData.vanishingIdeal E).comap g) v ⟨P, hP⟩).mp (by
        rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_comap, ← SetLike.mem_coe,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact h2)
    rw [hEv, Ideal.span_le, Set.singleton_subset_iff] at h3
    exact h3
  obtain ⟨a, e, ha, hγeq⟩ := eq_unit_mul_prod_pow_of_prod_mem_radical hf'R S γ hrad
  have hcomp : ∀ s ∈ F, g.base v ∈ s → ∃ i ∈ S,
      idealAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s)) (g.base v) =
        Ideal.span {M.presheaf.germ U.1 (g.base v) hxU (f i)} :=
    fun s hs hxs => idealAt_component_eq U hxU f S hf hEU (hF s hs) hxs
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  ·
    have hone : ∀ s ∈ F,
        idealAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s) ^ n s) (g.base v) = 1 := by
      intro s hs
      have hxs : g.base v ∉ s := fun hxs => by
        obtain ⟨i, -, -⟩ := hcomp s hs hxs
        exact hm.elim i
      have hsc := GoodPoints.isClosed_of_maximal_isIrreducible E.isClosed (hF s hs)
      rw [IdealAtTools.idealAt_pow, idealAt_eq_top_of_notMem _ _ (by
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, coe_closureCloseds hsc]; exact hxs),
        Ideal.top_pow, Ideal.one_eq_top]
    rw [ThirdBlowup.idealAt_comap, IdealAtTools.idealAt_finset_prod, Finset.prod_eq_one hone,
      Ideal.one_eq_top, Ideal.map_top, hJγ, hγeq, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Ideal.span_singleton_eq_top.mpr e.isUnit]
  choose! ι hιS hιspan using hcomp
  have hprime : ∀ i, Prime (f' i) := prime_of_isRegularSystemOfParameters hf'R
  have hne : ∀ i j, i ≠ j → ¬ f' i ∣ f' j := fun i j hij hdvd =>
    not_mem_span_singleton_of_isRegularSystemOfParameters hf'R (Ne.symm hij)
      (Ideal.mem_span_singleton.mpr hdvd)

  have hexp : ∀ s ∈ F, g.base v ∈ s → a (ι s) = n s := by
    intro s hs hxs
    have hd : idealAt ((Scheme.IdealSheafData.vanishingIdeal (closureCloseds s)).comap g) v =
        Ideal.span {f' (ι s)} := by
      rw [ThirdBlowup.idealAt_comap, hιspan s hs hxs, Ideal.map_span, Set.image_singleton, hf'eq]
    obtain ⟨h1, h2⟩ := hn s hs hxs _ _ hd hJγ
    obtain ⟨h3, h4⟩ := pow_exact_dvd_unit_mul_prod f' hprime hne e a (ι s)
    rw [← hγeq] at h3 h4
    exact eq_of_pow_dvd_of_not_pow_succ_dvd h3 h4 h1 h2

  have hinj : ∀ s ∈ F, ∀ s' ∈ F, g.base v ∈ s → g.base v ∈ s' → ι s = ι s' → s = s' := by
    intro s hs s' hs' hxs hxs' hii
    have hsc := GoodPoints.isClosed_of_maximal_isIrreducible E.isClosed (hF s hs)
    have hs'c := GoodPoints.isClosed_of_maximal_isIrreducible E.isClosed (hF s' hs')
    have heq : idealAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s)) (g.base v) =
        idealAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s')) (g.base v) := by
      rw [hιspan s hs hxs, hιspan s' hs' hxs', hii]
    have h1 := subset_of_idealAt_le (hF s hs).1.1 hsc hs'c hxs heq.symm.le
    exact le_antisymm h1 ((hF s hs).2 (hF s' hs').1 h1)

  have hsurj : ∀ i, a i ≠ 0 → ∃ s ∈ F, g.base v ∈ s ∧ ι s = i := by
    intro i hai
    have hiS : i ∈ S := by
      by_contra h
      exact hai (ha i h)
    have hpi := prime_of_isRegularSystemOfParameters hf i
    have hpr : (Ideal.span {M.presheaf.germ U.1 (g.base v) hxU (f i)}).IsPrime :=
      (Ideal.span_singleton_prime hpi.ne_zero).mpr hpi
    let Q : PrimeSpectrum (M.presheaf.stalk (g.base v)) := ⟨_, hpr⟩
    have hξE : M.fromSpecStalk (g.base v) Q ∈ (E : Set M) := by
      apply GoodPoints.fromSpecStalk_mem_of_map_le E U hxU Q
      show _ ≤ Ideal.span _
      rw [hEU, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton, map_prod]
      exact Finset.dvd_prod_of_mem _ hiS
    obtain ⟨s, hs, hξs⟩ := hcover _ hξE
    have hsc := GoodPoints.isClosed_of_maximal_isIrreducible E.isClosed (hF s hs)
    have hxs : g.base v ∈ s := (GoodPoints.fromSpecStalk_specializes Q).mem_closed hsc hξs
    refine ⟨s, hs, hxs, ?_⟩
    by_contra hne'
    have h1 := GoodPoints.map_le_of_fromSpecStalk_mem (closureCloseds s) U hxU Q
      (by rw [coe_closureCloseds hsc]; exact hξs)
    rw [← idealAt_eq_map_germ, hιspan s hs hxs] at h1
    change Ideal.span _ ≤ Ideal.span _ at h1
    rw [Ideal.span_singleton_le_span_singleton] at h1
    exact not_mem_span_singleton_of_isRegularSystemOfParameters hf hne' (Ideal.mem_span_singleton.mpr h1)

  have hFx : ∀ s ∈ F, idealAt (Scheme.IdealSheafData.vanishingIdeal (closureCloseds s) ^ n s) (g.base v) =
      if g.base v ∈ s then Ideal.span {M.presheaf.germ U.1 (g.base v) hxU (f (ι s)) ^ n s} else 1 := by
    intro s hs
    rw [IdealAtTools.idealAt_pow]
    split_ifs with hxs
    · rw [hιspan s hs hxs, Ideal.span_singleton_pow]
    · have hsc := GoodPoints.isClosed_of_maximal_isIrreducible E.isClosed (hF s hs)
      rw [idealAt_eq_top_of_notMem _ _ (by
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, coe_closureCloseds hsc]; exact hxs),
        Ideal.top_pow, Ideal.one_eq_top]
  have hprod : idealAt (∏ s ∈ F, Scheme.IdealSheafData.vanishingIdeal (closureCloseds s) ^ n s) (g.base v) =
      ∏ s ∈ F.filter (fun s => g.base v ∈ s),
        Ideal.span {M.presheaf.germ U.1 (g.base v) hxU (f (ι s)) ^ n s} := by
    rw [IdealAtTools.idealAt_finset_prod, Finset.prod_filter]
    exact Finset.prod_congr rfl hFx
  have hsub : ∏ i, f' i ^ a i = ∏ i ∈ (F.filter (fun s => g.base v ∈ s)).image ι, f' i ^ a i := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    have : a i = 0 := by
      by_contra h
      obtain ⟨s, hs, hxs, rfl⟩ := hsurj i h
      exact hi (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hxs⟩, rfl⟩)
    rw [this, pow_zero]
  rw [ThirdBlowup.idealAt_comap, hprod, Ideal.prod_span_singleton, Ideal.map_span, Set.image_singleton,
    hJγ, hγeq, Ideal.span_singleton_mul_left_unit e.isUnit, hsub, Finset.prod_image (fun s hs s' hs' h =>
      hinj s (Finset.mem_filter.mp hs).1 s' (Finset.mem_filter.mp hs').1 (Finset.mem_filter.mp hs).2
        (Finset.mem_filter.mp hs').2 h), map_prod]
  refine congrArg (fun x => Ideal.span {x}) (Finset.prod_congr rfl fun s hs => ?_)
  rw [Finset.mem_filter] at hs
  rw [hexp s hs.1 hs.2, hf'eq, map_pow]

theorem secondCallCartierOffZ : SecondCallCartierOffZ.{u} := by
  intro _ _ _ _ M E X Z hset M₁ M₂ M₃ a₁ p₁ a₂ p₂ a₃ p₃ hthird W p₄ J₄ hslr
  classical
  obtain ⟨⟨hnoeth, -, -⟩, hreg, hsnc, -, -, -⟩ := hset
  have := hnoeth
  obtain ⟨-, -, -, -, -, -, hiso, hcart, -⟩ := hthird
  have hsupp := hslr.1
  have hinv := hslr.2.2.2.2.2.1
  clear hslr
  generalize p₃ ≫ p₂ ≫ p₁ = π at hiso hcart hsupp hinv ⊢
  have := hiso
  have : IsLocallyNoetherian (offOpen π Z).toScheme := isLocallyNoetherian_of_isOpenImmersion (offMap π Z)
  obtain ⟨F, hF, hcover⟩ := exists_components E
  have hJ : ∀ v : (offOpen π Z).toScheme, IsInvertibleAt (J₄.comap (offOpen π Z).ι) v :=
    isInvertibleAt_offOpen E Z π hsnc J₄ hinv

  have hex : ∀ s : Set M, ∃ k : ℕ, s ∈ F → ¬ s ⊆ (Z : Set M) →
      ∀ v : (offOpen π Z).toScheme, (offMap π Z).base v ∈ s →
      ∀ d γ : (offOpen π Z).toScheme.presheaf.stalk v,
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (closureCloseds s)).comap (offMap π Z)) v =
          Ideal.span {d} →
        idealAt (J₄.comap (offOpen π Z).ι) v = Ideal.span {γ} → d ^ k ∣ γ ∧ ¬ d ^ (k + 1) ∣ γ := by
    intro s
    by_cases hs : s ∈ F ∧ ¬ s ⊆ (Z : Set M)
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    obtain ⟨hsF, hsZ⟩ := hs
    obtain ⟨y, hys, hyZ⟩ := Set.not_subset.mp hsZ
    obtain ⟨v₀, hv₀⟩ := exists_offMap_eq π Z y hyZ
    have hv₀D : (offMap π Z).base v₀ ∈ closure s := hv₀ ▸ subset_closure hys
    have hirr : IsIrreducible (((closureCloseds s).preimage (offMap π Z).continuous : Closeds _) :
        Set (offOpen π Z).toScheme) :=
      (hF s hsF).1.1.closure.preimage (offMap π Z).isOpenEmbedding ⟨_, hv₀D, v₀, rfl⟩
    obtain ⟨k, hk⟩ := constantExponentAlongDivisor (offOpen π Z).toScheme ⊥
      ((closureCloseds s).preimage (offMap π Z).continuous) (J₄.comap (offOpen π Z).ι) hirr
      (fun h => by simpa using h (show v₀ ∈ (((closureCloseds s).preimage (offMap π Z).continuous :
        Closeds _) : Set (offOpen π Z).toScheme) from hv₀D))
      (fun y _ _ => ⟨by
          have := hreg ((offMap π Z).base y)
          exact IsRegularLocalRing.of_ringEquiv (asIso ((offMap π Z).stalkMap y)).commRingCatIsoToRingEquiv,
        by
          rw [← snc_comap_vanishingIdeal]
          exact isInvertibleAt_comap_of_isOpenImmersion _ _ _
            (isInvertibleAt_component E hreg hsnc (hF s hsF) _)⟩)
      (fun y _ => hJ y)
    refine ⟨k, fun _ _ v hv d γ hd hγ => hk v (subset_closure hv) (by simp) d γ ?_ hγ⟩
    rwa [snc_comap_vanishingIdeal] at hd
  choose n hn using hex
  refine ⟨(∏ s ∈ F, Scheme.IdealSheafData.vanishingIdeal (closureCloseds s) ^ n s).comap π, ?_, ?_⟩
  · apply isEffectiveCartier_comap_of_isIso_off Z π hreg hcart
    apply IdealAtTools.isEffectiveCartier_of_forall_isInvertibleAt
    intro x
    exact isInvertibleAt_finset_prod_pow F _ n x fun s hs =>
      isInvertibleAt_component E hreg hsnc (hF s hs) x
  · intro U hU
    apply IdealAtTools.ideal_eq_of_forall_idealAt_eq
    intro w hw
    have hwZ : π.base w ∉ (Z : Set M) := Set.disjoint_left.mp hU hw
    let v : (offOpen π Z).toScheme := ⟨w, hwZ⟩
    have hsuppv : ∀ q ∈ ((J₄.comap (offOpen π Z).ι).support : Set (offOpen π Z).toScheme),
        (offMap π Z).base q ∈ (E : Set M) := by
      intro q hq
      have h1 : (offOpen π Z).ι.base q ∈ J₄.support := Scheme.IdealSheafData.mem_support_comap.mp hq
      have h2 := hsupp h1
      have h3 : (offMap π Z).base q ∉ (Z : Set M) := q.2
      rcases (show π.base ((offOpen π Z).ι.base q) ∈ (Z : Set M) ∪ (E : Set M) from h2) with h | h
      · exact absurd h h3
      · exact h
    have hcore := idealAt_eq_prod_components E hreg hsnc F hF hcover n (offMap π Z)
      (J₄.comap (offOpen π Z).ι) hsuppv v (hJ v)
      (fun s hs hxs d γ hd hγ => hn s hs (fun hsub => hwZ (hsub hxs)) v hxs d γ hd hγ)
    rw [Scheme.IdealSheafData.comap_comp] at hcore
    exact idealAt_eq_of_idealAt_comap_eq (offOpen π Z).ι _ _ v hcore

end Together.Embedded.CartierOffZ
