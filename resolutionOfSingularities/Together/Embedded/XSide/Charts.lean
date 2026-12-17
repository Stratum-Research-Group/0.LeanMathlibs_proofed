import Mathlib
import Desingularization.Statements
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Together.Embedded.ELeaves
import Together.Embedded.XSide.Parts
import Together.Embedded.XSide.Common
import Together.Embedded.XSide.Small
import Together.Embedded.GoodPoints
import Together.Embedded.FinalCall
import Together.Embedded.ThirdBlowup.Stalks
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.PLeaves.Snc
import Together.Embedded.XSide.ChartsGood

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.XSide.ChartsOfFactorProof

open Desingularization Together.Embedded IsLocalRing
open Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem charts_index_eq {R : Type u} [CommRing R] [IsRegularLocalRing R] {k : ℕ} {v : Fin k → R}
    (hv : IsRegularSystemOfParameters R k v) {i j : Fin k} (h : v i ∈ Ideal.span {v j}) : i = j := by
  by_contra hij
  apply GoodPoints.not_mem_span_compl_of_isRegularSystemOfParameters hv i
  refine Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem v ?_)) h
  simpa using Ne.symm hij

theorem charts_not_sq_dvd {A : Type u} [CommRing A] [IsRegularLocalRing A] {m : ℕ} {z : Fin m → A}
    (hz : IsRegularSystemOfParameters A m z) (S : Finset (Fin m)) (hS : S.card ≤ 1) {Y t : A}
    (hY : Ideal.span {Y} = Ideal.span {∏ i ∈ S, z i}) (ht : t ∈ maximalIdeal A) (hdvd : t ^ 2 ∣ Y) :
    False := by
  have htu : ¬ IsUnit t := (mem_maximalIdeal t).mp ht
  have hassoc : Associated Y (∏ i ∈ S, z i) := Ideal.span_singleton_eq_span_singleton.mp hY
  have hd : t ^ 2 ∣ ∏ i ∈ S, z i := hdvd.trans hassoc.dvd
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hd
    exact htu ((isUnit_pow_iff two_ne_zero).mp (isUnit_of_dvd_one hd))
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.prod_singleton] at hd
    have hp : Prime (z i) := prime_of_isRegularSystemOfParameters hz i
    obtain ⟨c, hc⟩ := hd
    have hdiv : z i ∣ t * (t * c) := ⟨1, by rw [mul_one, hc]; ring⟩
    rcases hp.dvd_or_dvd hdiv with ⟨d, hdd⟩ | ⟨d, hdd⟩
    · have h0 : z i * (1 - z i * d ^ 2 * c) = 0 := by linear_combination hc + c * (t + z i * d) * hdd
      rcases mul_eq_zero.mp h0 with h | h
      · exact hp.ne_zero h
      · exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨d ^ 2 * c, by linear_combination -h⟩)
    · have h0 : t * c * (1 - t * d) = 0 := by linear_combination hdd + d * hc
      rcases mul_eq_zero.mp h0 with h | h
      · exact hp.ne_zero (by rw [hc]; linear_combination t * h)
      · exact htu (isUnit_iff_exists_inv.mpr ⟨d, by linear_combination -h⟩)

theorem charts_sep {R A A' : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
    [CommRing A'] [IsLocalRing A'] (σ : R →+* A) (σ' : R →+* A') {I J : Ideal R} {d : R}
    (hIJ : I ⊔ J = Ideal.span {d}) (hJ : J.map σ = ⊤) (hI : I.map σ ≤ maximalIdeal A)
    (hI' : I.map σ' = ⊤) (hJ' : J.map σ' ≤ maximalIdeal A') : False := by
  have hd : d ∈ I ⊔ J := hIJ ▸ Ideal.mem_span_singleton_self d
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp hd
  have hiI : i ∈ Ideal.span {d} := hIJ ▸ Ideal.mem_sup_left hi
  have hjJ : j ∈ Ideal.span {d} := hIJ ▸ Ideal.mem_sup_right hj
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp hiI
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hjJ
  by_cases hd0 : d = 0
  · have hJ0 : J = ⊥ := by
      rw [hd0, Ideal.span_singleton_eq_bot.mpr rfl] at hIJ
      exact eq_bot_iff.mpr (hIJ ▸ le_sup_right)
    rw [hJ0, Ideal.map_bot] at hJ
    exact bot_ne_top hJ
  have hsum : α + β = 1 := by
    have h1 : (α + β - 1) * d = 0 := by linear_combination hα + hβ + hij
    rcases mul_eq_zero.mp h1 with h | h
    · linear_combination h
    · exact absurd h hd0
  rcases isUnit_or_isUnit_of_add_one hsum with hu | hu
  · have hdI : d ∈ I := by
      obtain ⟨u, rfl⟩ := hu
      have : d = (↑u⁻¹ : R) * i := by rw [← hα, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]; exact I.mul_mem_left _ hi
    have hJI : J ≤ I := le_trans le_sup_right (hIJ ▸ (Ideal.span_le.mpr (by simpa using hdI)))
    have := (Ideal.map_mono hJI).trans hI
    rw [hJ] at this
    exact (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp this)
  · have hdJ : d ∈ J := by
      obtain ⟨u, rfl⟩ := hu
      have : d = (↑u⁻¹ : R) * j := by rw [← hβ, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]; exact J.mul_mem_left _ hj
    have hIJ' : I ≤ J := le_trans le_sup_left (hIJ ▸ (Ideal.span_le.mpr (by simpa using hdJ)))
    have := (Ideal.map_mono hIJ').trans hJ'
    rw [hI'] at this
    exact (maximalIdeal.isMaximal A').ne_top (top_le_iff.mp this)

theorem charts_mem_iff {Y : Scheme.{u}} (C : Closeds Y) (y : Y) (Q : PrimeSpectrum (Y.presheaf.stalk y)) :
    (Y.fromSpecStalk y).base Q ∈ (C : Set Y) ↔
      idealAt (Scheme.IdealSheafData.vanishingIdeal C) y ≤ Q.asIdeal := by
  have h := ThirdBlowup.fromSpecStalk_mem_support_iff (Scheme.IdealSheafData.vanishingIdeal C) y Q
  rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h

theorem charts_idealAt_eq_top {Y : Scheme.{u}} (K : Y.IdealSheafData) (y : Y)
    (hy : y ∉ (K.support : Set Y)) : idealAt K y = ⊤ := by
  by_contra h
  apply hy
  have h2 := (ThirdBlowup.fromSpecStalk_mem_support_iff K y (closedPoint _)).mpr (le_maximalIdeal h)
  rwa [Scheme.fromSpecStalk_closedPoint] at h2

theorem charts_le_radical {Y : Scheme.{u}} (K : Y.IdealSheafData) (C : Closeds Y)
    (hKC : (K.support : Set Y) ⊆ C) (y : Y) :
    idealAt (Scheme.IdealSheafData.vanishingIdeal C) y ≤ (idealAt K y).radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro Q ⟨hKQ, hQ⟩
  have h1 := (ThirdBlowup.fromSpecStalk_mem_support_iff K y ⟨Q, hQ⟩).mpr hKQ
  exact (charts_mem_iff C y ⟨Q, hQ⟩).mp (hKC h1)

theorem charts_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) [IsIso (f ∣_ V)] (x : X)
    (hx : f.base x ∈ V) : IsIso (f.stalkMap x) := by
  have hx' : x ∈ f ⁻¹ᵁ V := hx
  have : IsOpenImmersion ((f ⁻¹ᵁ V).ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  let x' : (f ⁻¹ᵁ V).toScheme := show (f ⁻¹ᵁ V) from ⟨x, hx'⟩
  have h2 : IsIso (((f ⁻¹ᵁ V).ι ≫ f).stalkMap x') := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at h2
  have h3 : IsIso ((f ⁻¹ᵁ V).ι.stalkMap x') :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (f ⁻¹ᵁ V).ι)).2 x'
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h3 h2

theorem charts_idealAt_sup {Y : Scheme.{u}} (A B : Y.IdealSheafData) (y : Y) :
    idealAt (A ⊔ B) y = idealAt A y ⊔ idealAt B y := by
  obtain ⟨U, hU⟩ := Exponent.exists_affineOpen_mem y
  rw [idealAt_eq_map_germ _ U y hU, idealAt_eq_map_germ _ U y hU, idealAt_eq_map_germ _ U y hU,
    Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup]

theorem charts_germ_mem_maximalIdeal {Y : Scheme.{u}} {U : Y.Opens} {y : Y} (hy : y ∈ U) (s : Γ(Y, U))
    (Q : PrimeSpectrum (Y.presheaf.stalk y)) (hs : Y.presheaf.germ U y hy s ∈ Q.asIdeal) :
    (Y.presheaf.stalkSpecializes (GoodPoints.fromSpecStalk_specializes Q)).hom (Y.presheaf.germ U y hy s) ∈
      maximalIdeal (Y.presheaf.stalk ((Y.fromSpecStalk y).base Q)) := by
  have hmem : (Y.fromSpecStalk y).base Q ∈ U := (GoodPoints.fromSpecStalk_specializes Q).mem_open U.isOpen hy
  rw [Exponent.germ_stalkSpecializes_apply' hy (GoodPoints.fromSpecStalk_specializes Q) s]
  rw [mem_maximalIdeal, mem_nonunits_iff, ← Y.mem_basicOpen s _ hmem]
  have hz := (GoodPoints.fromSpecStalk_mem_zeroLocus_iff hy s Q).mpr hs
  rw [Scheme.mem_zeroLocus_iff] at hz
  exact hz s rfl

end Together.Embedded.XSide.ChartsOfFactorProof

namespace Together.Embedded.XSide.ChartsOfFactorProof

open Desingularization Together.Embedded IsLocalRing
open Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem charts_generic_unique {W : Scheme.{u}} {w : W} [IsRegularLocalRing (W.presheaf.stalk w)] {e : ℕ}
    {xs : Fin e → W.presheaf.stalk w} (hx : IsRegularSystemOfParameters _ e xs) (J : Finset (Fin e))
    (B : Closeds W)
    (hB : idealAt (Scheme.IdealSheafData.vanishingIdeal B) w = Ideal.span {∏ i ∈ J, xs i})
    (j : Fin e) (hQ : (Ideal.span {xs j}).IsPrime) {η : W}
    (hη : η ⤳ W.fromSpecStalk w ⟨Ideal.span {xs j}, hQ⟩) (hηB : η ∈ (B : Set W)) :
    η = W.fromSpecStalk w ⟨Ideal.span {xs j}, hQ⟩ := by
  have hηw : η ⤳ w := hη.trans (GoodPoints.fromSpecStalk_specializes _)
  obtain ⟨Q', rfl⟩ : η ∈ Set.range (W.fromSpecStalk w) := by
    rw [Scheme.range_fromSpecStalk]; exact hηw
  have hsp := ((W.fromSpecStalk w).isEmbedding.isInducing.specializes_iff).mp hη
  have hle' : Q'.asIdeal ≤ Ideal.span {xs j} :=
    (PrimeSpectrum.le_iff_specializes (x := (Q' : PrimeSpectrum (W.presheaf.stalk w)))
      (y := ⟨Ideal.span {xs j}, hQ⟩)).mpr hsp
  have hBQ := (charts_mem_iff B w Q').mp hηB
  rw [hB, Ideal.span_le, Set.singleton_subset_iff] at hBQ
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := Q'.isPrime)).mp hBQ
  have hij : i = j := charts_index_eq hx (hle' hi)
  subst hij
  have hge : Ideal.span {xs i} ≤ Q'.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)
  have : Q' = ⟨Ideal.span {xs i}, hQ⟩ := PrimeSpectrum.ext (le_antisymm hle' hge)
  rw [this]

theorem charts_lift {W Y : Scheme.{u}} (ψ : W ⟶ Y) (V : Y.Opens) [IsIso (ψ ∣_ V)] {ξ : W} (hξ : ψ ξ ∈ V)
    {δ : Y} (hδ : δ ∈ V) (hsp : δ ⤳ ψ ξ) : ∃ δW : W, δW ⤳ ξ ∧ ψ δW = δ := by
  have hξ' : ξ ∈ ψ ⁻¹ᵁ V := hξ
  let ξV : (ψ ⁻¹ᵁ V).toScheme := show (ψ ⁻¹ᵁ V) from ⟨ξ, hξ'⟩
  let δV : V.toScheme := show V from ⟨δ, hδ⟩
  obtain ⟨δW, hδW⟩ := (ψ ∣_ V).surjective δV
  have hhξ : (ψ ∣_ V) ξV = show V from ⟨ψ ξ, hξ⟩ := Subtype.ext (morphismRestrict_base_coe ψ V ξV)
  have hspV : (ψ ∣_ V) δW ⤳ (ψ ∣_ V) ξV := by
    rw [hhξ, hδW]
    exact (Topology.IsInducing.subtypeVal.specializes_iff).mp hsp
  have h2 : δW ⤳ ξV := ((ψ ∣_ V).isOpenEmbedding.isInducing.specializes_iff).mp hspV
  refine ⟨δW.1, h2.map continuous_subtype_val, ?_⟩
  have h3 := morphismRestrict_base_coe ψ V δW
  rw [hδW] at h3
  exact h3.symm

theorem charts_inj {W Y : Scheme.{u}} (ψ : W ⟶ Y) (V : Y.Opens) [IsIso (ψ ∣_ V)] {a b : W} (ha : ψ a ∈ V)
    (hb : ψ b ∈ V) (hab : ψ a = ψ b) : a = b := by
  have ha' : a ∈ ψ ⁻¹ᵁ V := ha
  have hb' : b ∈ ψ ⁻¹ᵁ V := hb
  let aV : (ψ ⁻¹ᵁ V).toScheme := show (ψ ⁻¹ᵁ V) from ⟨a, ha'⟩
  let bV : (ψ ⁻¹ᵁ V).toScheme := show (ψ ⁻¹ᵁ V) from ⟨b, hb'⟩
  have h : (ψ ∣_ V) aV = (ψ ∣_ V) bV := by
    apply Subtype.ext
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
    exact hab
  have := (ψ ∣_ V).isOpenEmbedding.injective h
  exact congrArg Subtype.val this

theorem charts_component {M : Scheme.{u}} (E : Closeds M) {η : M} (hη : η ∈ (E : Set M)) :
    ∃ C ∈ irreducibleComponents (E : Set M), ∀ z : M, η ⤳ z → z ∈ Subtype.val '' C := by
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ({⟨η, hη⟩} : Set (E : Set M)) isIrreducible_singleton
  refine ⟨C, hC, fun z hz => ?_⟩
  have hzE : z ∈ (E : Set M) := hz.mem_closed E.2 hη
  have hsp : (⟨η, hη⟩ : (E : Set M)) ⤳ ⟨z, hzE⟩ :=
    (Topology.IsInducing.subtypeVal.specializes_iff).mp hz
  exact ⟨⟨z, hzE⟩, hsp.mem_closed (isClosed_of_mem_irreducibleComponents C hC) (hsub rfl), rfl⟩

end Together.Embedded.XSide.ChartsOfFactorProof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Together.Embedded.XSide.ChartsOfFactorProof

open Desingularization Together.Embedded IsLocalRing
open Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem charts_mem_support_comap {W M : Scheme.{u}} (φ : W ⟶ M) (C : Closeds M) (ξ : W) :
    ξ ∈ (((Scheme.IdealSheafData.vanishingIdeal C).comap φ).support : Set W) ↔ φ ξ ∈ (C : Set M) := by
  rw [Scheme.IdealSheafData.support_comap]
  simp [Scheme.IdealSheafData.coe_support_vanishingIdeal]

theorem charts_psi_iso {M T W : Scheme.{u}} {X Z : Closeds M} (g : T ⟶ reducedSubscheme X) (p : W ⟶ T)
    [hgiso : IsIso (g ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z))]
    [hpiso : IsIso (p ∣_ complOpens (preimageCloseds (g ≫ reducedSubschemeι X) Z))] :
    IsIso ((p ≫ g) ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z)) := by
  have e1 : g ⁻¹ᵁ complOpens (preimageCloseds (reducedSubschemeι X) Z) =
      complOpens (preimageCloseds (g ≫ reducedSubschemeι X) Z) := rfl
  have : IsIso (p ∣_ g ⁻¹ᵁ complOpens (preimageCloseds (reducedSubschemeι X) Z)) := by rw [e1]; exact hpiso
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' this hgiso

theorem charts_psi_stalk_iso {M T W : Scheme.{u}} {X Z : Closeds M} (g : T ⟶ reducedSubscheme X) (p : W ⟶ T)
    [IsIso (g ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z))]
    [IsIso (p ∣_ complOpens (preimageCloseds (g ≫ reducedSubschemeι X) Z))] (ξ : W)
    (hξ : (p ≫ g ≫ reducedSubschemeι X) ξ ∉ (Z : Set M)) : IsIso ((p ≫ g).stalkMap ξ) := by
  have h1 := charts_isIso_stalkMap p (complOpens (preimageCloseds (g ≫ reducedSubschemeι X) Z)) ξ hξ
  have h2 := charts_isIso_stalkMap g (complOpens (preimageCloseds (reducedSubschemeι X) Z)) (p ξ) hξ
  rw [Scheme.Hom.stalkMap_comp]
  exact IsIso.comp_isIso' h2 h1

theorem charts_map_sp {Y T W : Scheme.{u}} (g : T ⟶ Y) (p : W ⟶ T) (K : Y.IdealSheafData) {ξ w : W}
    (h : ξ ⤳ w) :
    (((idealAt K (g (p w))).map (g.stalkMap (p w)).hom).map (p.stalkMap w).hom).map
        (W.presheaf.stalkSpecializes h).hom =
      ((idealAt K (g (p ξ))).map (g.stalkMap (p ξ)).hom).map (p.stalkMap ξ).hom := by
  rw [← ThirdBlowup.idealAt_comap K g (p w), ← ThirdBlowup.idealAt_comap _ p w,
    ← Exponent.idealAt_eq_map_stalkSpecializes _ h, ThirdBlowup.idealAt_comap, ThirdBlowup.idealAt_comap]

theorem charts_eta_spec {W M : Scheme.{u}} (φ : W ⟶ M) (w : W) (Q : PrimeSpectrum (W.presheaf.stalk w))
    (s : M.presheaf.stalk (φ w)) (hP : (Ideal.span {s}).IsPrime) (hs : (φ.stalkMap w).hom s ∈ Q.asIdeal) :
    M.fromSpecStalk (φ w) ⟨_, hP⟩ ⤳ φ (W.fromSpecStalk w Q) := by
  have key : φ (W.fromSpecStalk w Q) =
      M.fromSpecStalk (φ w) (PrimeSpectrum.comap (φ.stalkMap w).hom Q) := by
    have := congrArg (fun h => h.base Q) (Scheme.SpecMap_stalkMap_fromSpecStalk φ (x := w))
    exact this.symm
  rw [key]
  have hle : (⟨_, hP⟩ : PrimeSpectrum (M.presheaf.stalk (φ w))) ≤ PrimeSpectrum.comap (φ.stalkMap w).hom Q := by
    show Ideal.span {s} ≤ Ideal.comap (φ.stalkMap w).hom Q.asIdeal
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs)
  exact ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map (M.fromSpecStalk (φ w)).continuous

section Context

variable {M : Scheme.{u}} {E X Z : Closeds M} {T W : Scheme.{u}} {g : T ⟶ reducedSubscheme X} {p : W ⟶ T}
  {w : W} {UW : W.affineOpens} (hwU : w ∈ UW.1) {e : ℕ} {y : Fin e → Γ(W, UW.1)}
  {xs : Fin e → W.presheaf.stalk w} (hxs : ∀ i, xs i = W.presheaf.germ UW.1 w hwU (y i))
  [IsRegularLocalRing (W.presheaf.stalk w)]
  (hxr : IsRegularSystemOfParameters (W.presheaf.stalk w) e xs) {J : Finset (Fin e)}
  (hB : idealAt (Scheme.IdealSheafData.vanishingIdeal
    (preimageCloseds (p ≫ g ≫ reducedSubschemeι X) (Z ⊔ E))) w = Ideal.span {∏ i ∈ J, xs i})
  {a : Fin e → ℕ}
  (hZw : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p ≫ g ≫ reducedSubschemeι X)) w =
    Ideal.span {∏ i, xs i ^ a i})
  {n : ℕ} {S : Finset (Fin n)} {yl : Fin n → W.presheaf.stalk w}
  (hEw : idealAt ((Scheme.IdealSheafData.vanishingIdeal E).comap (p ≫ g ≫ reducedSubschemeι X)) w =
    Ideal.span {∏ l ∈ S, yl l})
  {c : Fin n → Fin e → ℕ} {el : Fin n → (W.presheaf.stalk w)ˣ}
  (hyl : ∀ l ∈ S, yl l = el l * ∏ i, xs i ^ c l i)

include hxr hZw in

theorem charts_notMem_Z (j : Fin e) (haj : a j = 0) (hQ : (Ideal.span {xs j}).IsPrime) :
    (p ≫ g ≫ reducedSubschemeι X) (W.fromSpecStalk w ⟨_, hQ⟩) ∉ (Z : Set M) := by
  intro hz
  have h1 := (ThirdBlowup.fromSpecStalk_mem_support_iff _ w ⟨_, hQ⟩).mp
    ((charts_mem_support_comap (p ≫ g ≫ reducedSubschemeι X) Z _).mpr hz)
  rw [hZw, Ideal.span_le, Set.singleton_subset_iff] at h1
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ)).mp h1
  by_cases hai : a i = 0
  · rw [hai, pow_zero] at hi
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr hi)
  · have h2 := hQ.mem_of_pow_mem _ hi
    have h3 := charts_index_eq hxr h2
    subst h3
    exact hai haj

omit [IsRegularLocalRing (W.presheaf.stalk w)] in
include hEw hyl in

theorem charts_mem_E (l : Fin n) (hl : l ∈ S) (j : Fin e) (hcl : 1 ≤ c l j)
    (hQ : (Ideal.span {xs j}).IsPrime) :
    (p ≫ g ≫ reducedSubschemeι X) (W.fromSpecStalk w ⟨_, hQ⟩) ∈ (E : Set M) := by
  apply (charts_mem_support_comap (p ≫ g ≫ reducedSubschemeι X) E _).mp
  apply (ThirdBlowup.fromSpecStalk_mem_support_iff _ w ⟨_, hQ⟩).mpr
  rw [hEw, Ideal.span_le, Set.singleton_subset_iff]
  apply Ideal.mem_span_singleton.mpr
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem yl hl)
  rw [hyl l hl]
  refine dvd_trans ?_ (dvd_mul_left _ _)
  exact (dvd_pow_self (xs j) (by omega)).trans (Finset.dvd_prod_of_mem (fun i => xs i ^ c l i) (Finset.mem_univ j))

variable (hS : EmbeddedSetting M E X Z) (hW : IsRegular W)
  [hgiso : IsIso (g ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z))]
  [hpiso : IsIso (p ∣_ complOpens (preimageCloseds (g ≫ reducedSubschemeι X) Z))]

include hS hW hxs hxr hB hZw hEw hyl in

theorem charts_K13 (j : Fin e) (haj : a j = 0) : ∑ l ∈ S, c l j ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨l, hl, hcl⟩ : ∃ l ∈ S, 1 ≤ c l j := by
    by_contra h
    push Not at h
    have : ∑ l ∈ S, c l j = 0 := Finset.sum_eq_zero (fun l hl => by have := h l hl; omega)
    omega
  have hQ : (Ideal.span {xs j}).IsPrime :=
    GoodPoints.isPrime_span_singleton_of_isRegularSystemOfParameters hxr j
  have hZξ := charts_notMem_Z hxr hZw j haj hQ
  have hEξ := charts_mem_E hEw hyl l hl j hcl hQ
  have hiso := charts_psi_stalk_iso g p _ hZξ
  obtain ⟨m, z, S', hz, hEξ'⟩ := chartsGood_E_at hS g p hW (W.fromSpecStalk w ⟨_, hQ⟩) hZξ hiso
  haveI : IsRegularLocalRing (W.presheaf.stalk (W.fromSpecStalk w ⟨_, hQ⟩)) := hW _
  have hξw : W.fromSpecStalk w ⟨_, hQ⟩ ⤳ w := GoodPoints.fromSpecStalk_specializes _
  have hcard : S'.card ≤ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hc
    have hP : (Ideal.span {z i1}).IsPrime :=
      GoodPoints.isPrime_span_singleton_of_isRegularSystemOfParameters hz i1
    have h1 : W.fromSpecStalk _ ⟨_, hP⟩ ⤳ W.fromSpecStalk w ⟨_, hQ⟩ := GoodPoints.fromSpecStalk_specializes _
    have h2 := (ThirdBlowup.fromSpecStalk_mem_support_iff
      ((Scheme.IdealSheafData.vanishingIdeal E).comap (p ≫ g ≫ reducedSubschemeι X)) _ ⟨_, hP⟩).mpr (by
        rw [hEξ', Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem z hi1))
    rw [charts_mem_support_comap] at h2
    have h3 : W.fromSpecStalk _ ⟨_, hP⟩ ∈
        (preimageCloseds (p ≫ g ≫ reducedSubschemeι X) (Z ⊔ E) : Set W) := by
      show (p ≫ g ≫ reducedSubschemeι X) _ ∈ ((Z ⊔ E : Closeds M) : Set M)
      rw [Closeds.coe_sup]
      exact Or.inr h2
    have h4 := charts_generic_unique hxr J _ hB j hQ h1 h3
    have h5 : W.fromSpecStalk _ ⟨_, hP⟩ = W.fromSpecStalk _ (closedPoint _) :=
      h4.trans Scheme.fromSpecStalk_closedPoint.symm
    have h6 := (W.fromSpecStalk _).isEmbedding.injective h5
    have h7 : Ideal.span {z i1} = maximalIdeal _ := congrArg PrimeSpectrum.asIdeal h6
    have h8 : z i2 ∈ maximalIdeal _ := by rw [← hz.1]; exact Ideal.subset_span ⟨i2, rfl⟩
    rw [← h7] at h8
    exact hne (charts_index_eq hz h8).symm
  have hdvd : xs j ^ 2 ∣ ∏ l ∈ S, yl l := by
    have h1 : ∏ l ∈ S, xs j ^ c l j ∣ ∏ l ∈ S, yl l := by
      apply Finset.prod_dvd_prod_of_dvd
      intro l hl
      rw [hyl l hl]
      exact (Finset.dvd_prod_of_mem (fun i => xs i ^ c l i) (Finset.mem_univ j)).mul_left _
    rw [Finset.prod_pow_eq_pow_sum] at h1
    exact (pow_dvd_pow _ hlt).trans h1
  have hspan : Ideal.span {(W.presheaf.stalkSpecializes hξw).hom (∏ l ∈ S, yl l)} =
      Ideal.span {∏ i ∈ S', z i} := by
    rw [← hEξ', Exponent.idealAt_eq_map_stalkSpecializes _ hξw, hEw, Ideal.map_span, Set.image_singleton]
  have ht : (W.presheaf.stalkSpecializes hξw).hom (xs j) ∈ maximalIdeal _ := by
    have ht0 := charts_germ_mem_maximalIdeal hwU (y j) ⟨_, hQ⟩
      (by rw [← hxs j]; exact Ideal.mem_span_singleton_self _)
    rw [← hxs j] at ht0
    exact ht0
  exact charts_not_sq_dvd hz S' hcard hspan ht (by rw [← map_pow]; exact map_dvd _ hdvd)

omit [IsRegularLocalRing (W.presheaf.stalk w)] in

theorem charts_comp_apply (v : W) :
    (p ≫ g ≫ reducedSubschemeι X) v = reducedSubschemeι X ((p ≫ g) v) := rfl

include hxr hB in

theorem charts_D_of_point {Θ : (reducedSubscheme X).IdealSheafData} {r : ℕ}
    {D : Fin r → Closeds (reducedSubscheme X)} (hF : FactorProps E X Z Θ D) (j : Fin e)
    (hQ : (Ideal.span {xs j}).IsPrime)
    (hZξ : (p ≫ g ≫ reducedSubschemeι X) (W.fromSpecStalk w ⟨_, hQ⟩) ∉ (Z : Set M))
    (hEξ : (p ≫ g ≫ reducedSubschemeι X) (W.fromSpecStalk w ⟨_, hQ⟩) ∈ (E : Set M)) :
    ∃ t, (p ≫ g) (W.fromSpecStalk w ⟨_, hQ⟩) ∈ (D t : Set (reducedSubscheme X)) ∧
      closure {(p ≫ g) (W.fromSpecStalk w ⟨_, hQ⟩)} = (D t : Set (reducedSubscheme X)) := by
  have hψ := charts_psi_iso (X := X) (Z := Z) g p
  obtain ⟨U', hxU', n', f', S', -, hE', hSt, -⟩ := hF.2.2.1 ((p ≫ g) (W.fromSpecStalk w ⟨_, hQ⟩)) hZξ
  have hle := Exponent.idealAt_le_maximalIdeal (I := Scheme.IdealSheafData.vanishingIdeal
    (preimageCloseds (reducedSubschemeι X) E)) (x := (p ≫ g) (W.fromSpecStalk w ⟨_, hQ⟩))
    (by rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hEξ)
  rw [idealAt_eq_map_germ _ U' _ hxU', hE', Ideal.map_span, Set.image_singleton, map_prod] at hle
  have hprod := hle (Ideal.mem_span_singleton_self _)
  obtain ⟨i, hi, hinu⟩ : ∃ i ∈ S', (reducedSubscheme X).presheaf.germ U'.1 _ hxU' (f' i) ∈ maximalIdeal _ := by
    by_contra h
    push Not at h
    apply (mem_maximalIdeal _).mp hprod
    exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun i hi => (notMem_maximalIdeal.mp (h i hi)))
  obtain ⟨t, ht⟩ := hSt i hi
  have hxt : (p ≫ g) (W.fromSpecStalk w ⟨_, hQ⟩) ∈ (D t : Set (reducedSubscheme X)) := by
    by_contra hnot
    have htop := charts_idealAt_eq_top (Scheme.IdealSheafData.vanishingIdeal (D t)) _
      (by rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hnot)
    rw [idealAt_eq_map_germ _ U' _ hxU', ht, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_eq_top] at htop
    exact (mem_maximalIdeal _).mp hinu htop
  refine ⟨t, hxt, ?_⟩
  have hirr := (hF.2.1 t).1
  obtain ⟨δ, hcl⟩ : ∃ δ, closure ({δ} : Set (reducedSubscheme X)) = (D t : Set (reducedSubscheme X)) := by
    refine ⟨hirr.genericPoint, ?_⟩
    have := hirr.isGenericPoint_genericPoint_closure
    rw [(D t).isClosed.closure_eq] at this
    exact this
  have hδD : δ ∈ (D t : Set (reducedSubscheme X)) := by
    rw [← hcl]; exact subset_closure (Set.mem_singleton _)
  have hδx : δ ⤳ (p ≫ g) (W.fromSpecStalk w ⟨_, hQ⟩) := by
    rw [specializes_iff_mem_closure, hcl]; exact hxt
  have hδZ : δ ∈ complOpens (preimageCloseds (reducedSubschemeι X) Z) := by
    intro hδ
    apply (hF.2.1 t).2.1
    rw [← hcl]
    exact closure_minimal (Set.singleton_subset_iff.mpr hδ) (preimageCloseds (reducedSubschemeι X) Z).isClosed
  obtain ⟨δW, hδW, hψδ⟩ := @charts_lift W (reducedSubscheme X) (p ≫ g)
    (complOpens (preimageCloseds (reducedSubschemeι X) Z)) hψ _ hZξ _ hδZ hδx
  have hδB : δW ∈ (preimageCloseds (p ≫ g ≫ reducedSubschemeι X) (Z ⊔ E) : Set W) := by
    show (p ≫ g ≫ reducedSubschemeι X) δW ∈ ((Z ⊔ E : Closeds M) : Set M)
    rw [Closeds.coe_sup, charts_comp_apply, hψδ]
    exact Or.inr ((hF.2.1 t).2.2 hδD)
  have heq := charts_generic_unique hxr J _ hB j hQ hδW hδB
  rw [← hcl, ← hψδ, heq]

include hS hW hxs hxr hB hZw hEw hyl in

theorem charts_K2 {Θ : (reducedSubscheme X).IdealSheafData} {r : ℕ}
    {D : Fin r → Closeds (reducedSubscheme X)} (hF : FactorProps E X Z Θ D)
    {Ψ : (reducedSubscheme X).IdealSheafData}
    (hΨ : (Ψ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z)
    (hg : IsBlowup g (Ψ * Θ * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)))
    {UM : M.affineOpens} (hyM : (p ≫ g ≫ reducedSubschemeι X) w ∈ UM.1) {f : Fin n → Γ(M, UM.1)}
    (hfr : IsRegularSystemOfParameters (M.presheaf.stalk ((p ≫ g ≫ reducedSubschemeι X) w)) n
      (fun i => M.presheaf.germ UM.1 _ hyM (f i)))
    (hEU : (Scheme.IdealSheafData.vanishingIdeal E).ideal UM = Ideal.span {∏ l ∈ S, f l})
    (hylf : ∀ l, yl l = ((p ≫ g ≫ reducedSubschemeι X).stalkMap w).hom (M.presheaf.germ UM.1 _ hyM (f l)))
    (l : Fin n) (hl : l ∈ S) (j j' : Fin e) (haj : a j = 0) (haj' : a j' = 0) (hcj : 1 ≤ c l j)
    (hcj' : 1 ≤ c l j') : j = j' := by
  by_contra hne
  have hψ := charts_psi_iso (X := X) (Z := Z) g p
  haveI : IsRegularLocalRing (M.presheaf.stalk ((p ≫ g ≫ reducedSubschemeι X) w)) := hS.2.1 _
  have hQ : (Ideal.span {xs j}).IsPrime :=
    GoodPoints.isPrime_span_singleton_of_isRegularSystemOfParameters hxr j
  have hQ' : (Ideal.span {xs j'}).IsPrime :=
    GoodPoints.isPrime_span_singleton_of_isRegularSystemOfParameters hxr j'
  have hZξ := charts_notMem_Z hxr hZw j haj hQ
  have hZξ' := charts_notMem_Z hxr hZw j' haj' hQ'
  have hEξ := charts_mem_E hEw hyl l hl j hcj hQ
  have hEξ' := charts_mem_E hEw hyl l hl j' hcj' hQ'
  obtain ⟨t, hxt, hclt⟩ := charts_D_of_point hxr hB hF j hQ hZξ hEξ
  obtain ⟨t', hxt', hclt'⟩ := charts_D_of_point hxr hB hF j' hQ' hZξ' hEξ'
  by_cases htt : t = t'
  · subst htt
    have hxx : (p ≫ g) (W.fromSpecStalk w ⟨_, hQ⟩) = (p ≫ g) (W.fromSpecStalk w ⟨_, hQ'⟩) :=
      (inseparable_iff_closure_eq.mpr (hclt.trans hclt'.symm)).eq
    have hξξ := @charts_inj W (reducedSubscheme X) (p ≫ g) _ hψ _ _ hZξ hZξ' hxx
    have h1 := (W.fromSpecStalk w).isEmbedding.injective hξξ
    have h2 : Ideal.span {xs j} = Ideal.span {xs j'} := congrArg PrimeSpectrum.asIdeal h1
    have h3 : xs j ∈ Ideal.span {xs j'} := h2 ▸ Ideal.mem_span_singleton_self _
    exact hne (charts_index_eq hxr h3)
  · have hPl : (Ideal.span {M.presheaf.germ UM.1 _ hyM (f l)}).IsPrime :=
      GoodPoints.isPrime_span_singleton_of_isRegularSystemOfParameters hfr l
    have hηE : M.fromSpecStalk _ ⟨_, hPl⟩ ∈ (E : Set M) := by
      apply (charts_mem_iff E _ _).mpr
      rw [idealAt_eq_map_germ _ UM _ hyM, hEU, Ideal.map_span, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff, map_prod]
      exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem _ hl)
    obtain ⟨C, hC, hCsub⟩ := charts_component E hηE
    have hspec : ∀ (j0 : Fin e) (hQ0 : (Ideal.span {xs j0}).IsPrime), 1 ≤ c l j0 →
        M.fromSpecStalk _ ⟨_, hPl⟩ ⤳ (p ≫ g ≫ reducedSubschemeι X) (W.fromSpecStalk w ⟨_, hQ0⟩) := by
      intro j0 hQ0 hc0
      apply charts_eta_spec
      show ((p ≫ g ≫ reducedSubschemeι X).stalkMap w).hom (M.presheaf.germ UM.1 _ hyM (f l)) ∈
        Ideal.span {xs j0}
      rw [← hylf l, hyl l hl]
      exact Ideal.mem_span_singleton.mpr (((dvd_pow_self (xs j0) (by omega)).trans
        (Finset.dvd_prod_of_mem (fun i => xs i ^ c l i) (Finset.mem_univ j0))).mul_left _)
    have hDC : ∀ (τ : Fin r) (v : reducedSubscheme X), closure {v} = (D τ : Set (reducedSubscheme X)) →
        M.fromSpecStalk _ ⟨_, hPl⟩ ⤳ reducedSubschemeι X v →
        (reducedSubschemeι X) '' (D τ : Set (reducedSubscheme X)) ⊆ Subtype.val '' C := by
      rintro τ v hv hηv _ ⟨d, hd, rfl⟩
      apply hCsub
      have : v ⤳ d := by rw [specializes_iff_mem_closure, hv]; exact hd
      exact hηv.trans (this.map (reducedSubschemeι X).continuous)
    obtain ⟨hint, hcart⟩ := hF.2.2.2.2 C hC t t' htt (hDC t _ hclt (hspec j hQ hcj))
      (hDC t' _ hclt' (hspec j' hQ' hcj'))
    have hx_not : (p ≫ g) (W.fromSpecStalk w ⟨_, hQ⟩) ∉ (D t' : Set (reducedSubscheme X)) :=
      fun h => hZξ (hint ⟨hxt, h⟩)
    have hx'_not : (p ≫ g) (W.fromSpecStalk w ⟨_, hQ'⟩) ∉ (D t : Set (reducedSubscheme X)) :=
      fun h => hZξ' (hint ⟨h, hxt'⟩)
    obtain ⟨F, -, hF2⟩ := invertibleAtOfEffectiveCartier T _ (hcart Ψ T g hΨ hg) (p w)
    have hIJ : ((idealAt (Scheme.IdealSheafData.vanishingIdeal (D t)) (g (p w))).map
          (g.stalkMap (p w)).hom).map (p.stalkMap w).hom ⊔
        ((idealAt (Scheme.IdealSheafData.vanishingIdeal (D t')) (g (p w))).map
          (g.stalkMap (p w)).hom).map (p.stalkMap w).hom = Ideal.span {(p.stalkMap w).hom F} := by
      rw [← Ideal.map_sup, ← Ideal.map_sup, ← charts_idealAt_sup, ← ThirdBlowup.idealAt_comap, hF2,
        Ideal.map_span, Set.image_singleton]
    have hξw := GoodPoints.fromSpecStalk_specializes (⟨_, hQ⟩ : PrimeSpectrum (W.presheaf.stalk w))
    have hξw' := GoodPoints.fromSpecStalk_specializes (⟨_, hQ'⟩ : PrimeSpectrum (W.presheaf.stalk w))
    refine charts_sep (W.presheaf.stalkSpecializes hξw).hom (W.presheaf.stalkSpecializes hξw').hom hIJ
      ?_ ?_ ?_ ?_
    · rw [charts_map_sp g p _ hξw, charts_idealAt_eq_top _ _
        (by rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hx_not), Ideal.map_top, Ideal.map_top]
    · rw [charts_map_sp g p _ hξw]
      exact (Ideal.map_mono ((Ideal.map_mono (Exponent.idealAt_le_maximalIdeal
        (by rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hxt))).trans
        (map_maximalIdeal_le _))).trans (map_maximalIdeal_le _)
    · rw [charts_map_sp g p _ hξw', charts_idealAt_eq_top _ _
        (by rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hx'_not), Ideal.map_top, Ideal.map_top]
    · rw [charts_map_sp g p _ hξw']
      exact (Ideal.map_mono ((Ideal.map_mono (Exponent.idealAt_le_maximalIdeal
        (by rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hxt'))).trans
        (map_maximalIdeal_le _))).trans (map_maximalIdeal_le _)

end Context

end Together.Embedded.XSide.ChartsOfFactorProof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Together.Embedded.XSide.ChartsOfFactorProof

open Desingularization Together.Embedded IsLocalRing
open Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem chartsOfFactor_main : ChartsOfFactor.{u} := by
  intro _ _ hBC hBP M E X Z hS Θ r D hF Ψ T g hΨ hg W p hW hsnc hpiso w hw
  obtain ⟨-, -, hgiso, -, -, hSigc⟩ := common_blowup hBC hBP hS Ψ Θ hΨ hF.1 g hg
  haveI : IsRegularLocalRing (W.presheaf.stalk w) := hW w
  obtain ⟨-, UW, hwU, e, y, J, hxr0, hBU⟩ := hsnc w
  have hB : idealAt (Scheme.IdealSheafData.vanishingIdeal
      (preimageCloseds (p ≫ g ≫ reducedSubschemeι X) (Z ⊔ E))) w =
      Ideal.span {∏ i ∈ J, W.presheaf.germ UW.1 w hwU (y i)} := by
    rw [idealAt_eq_map_germ _ UW w hwU, hBU, Ideal.map_span, Set.image_singleton, map_prod]
  obtain ⟨F, -, hFz⟩ := invertibleAtOfEffectiveCartier T _ hSigc (p w)
  have hZ1 : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p ≫ g ≫ reducedSubschemeι X)) w =
      Ideal.span {(p.stalkMap w).hom F} := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ThirdBlowup.idealAt_comap, hFz,
      Ideal.map_span, Set.image_singleton]
  have hsubZ : (((Scheme.IdealSheafData.vanishingIdeal Z).comap (p ≫ g ≫ reducedSubschemeι X)).support :
      Set W) ⊆ preimageCloseds (p ≫ g ≫ reducedSubschemeι X) (Z ⊔ E) := by
    intro v hv
    rw [charts_mem_support_comap] at hv
    show (p ≫ g ≫ reducedSubschemeι X) v ∈ ((Z ⊔ E : Closeds M) : Set M)
    rw [Closeds.coe_sup]
    exact Or.inl hv
  have hsubE : (((Scheme.IdealSheafData.vanishingIdeal E).comap (p ≫ g ≫ reducedSubschemeι X)).support :
      Set W) ⊆ preimageCloseds (p ≫ g ≫ reducedSubschemeι X) (Z ⊔ E) := by
    intro v hv
    rw [charts_mem_support_comap] at hv
    show (p ≫ g ≫ reducedSubschemeι X) v ∈ ((Z ⊔ E : Closeds M) : Set M)
    rw [Closeds.coe_sup]
    exact Or.inr hv
  have hrad : ∏ i ∈ J, W.presheaf.germ UW.1 w hwU (y i) ∈ (Ideal.span {(p.stalkMap w).hom F}).radical := by
    rw [← hZ1]
    apply charts_le_radical _ _ hsubZ w
    rw [hB]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨a, es, -, hs⟩ := eq_unit_mul_prod_pow_of_prod_mem_radical hxr0 J _ hrad
  have hZw : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p ≫ g ≫ reducedSubschemeι X)) w =
      Ideal.span {∏ i, W.presheaf.germ UW.1 w hwU (y i) ^ a i} := by
    rw [hZ1, hs]
    exact Ideal.span_singleton_mul_left_unit es.isUnit _
  obtain ⟨-, UM, hyM, n, f, S, hfr, hEU⟩ := hS.2.2.1 ((p ≫ g ≫ reducedSubschemeι X) w)
  have hEw : idealAt ((Scheme.IdealSheafData.vanishingIdeal E).comap (p ≫ g ≫ reducedSubschemeι X)) w =
      Ideal.span {(∏ l ∈ S, ((p ≫ g ≫ reducedSubschemeι X).stalkMap w).hom
        (M.presheaf.germ UM.1 _ hyM (f l)))} := by
    rw [ThirdBlowup.idealAt_comap, idealAt_eq_map_germ _ UM _ hyM, hEU, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, map_prod, map_prod]
  have hmono : ∀ l ∈ S, ∃ (cl : Fin e → ℕ) (u : (W.presheaf.stalk w)ˣ),
      ((p ≫ g ≫ reducedSubschemeι X).stalkMap w).hom (M.presheaf.germ UM.1 _ hyM (f l)) =
        u * ∏ i, W.presheaf.germ UW.1 w hwU (y i) ^ cl i := by
    intro l hl
    have hr : ∏ i ∈ J, W.presheaf.germ UW.1 w hwU (y i) ∈ (Ideal.span
        {((p ≫ g ≫ reducedSubschemeι X).stalkMap w).hom (M.presheaf.germ UM.1 _ hyM (f l))}).radical := by
      apply Ideal.radical_mono (Ideal.span_singleton_le_span_singleton.mpr
        (Finset.dvd_prod_of_mem (fun l => ((p ≫ g ≫ reducedSubschemeι X).stalkMap w).hom
          (M.presheaf.germ UM.1 _ hyM (f l))) hl))
      rw [← hEw]
      apply charts_le_radical _ _ hsubE w
      rw [hB]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨cl, u, -, hu⟩ := eq_unit_mul_prod_pow_of_prod_mem_radical hxr0 J _ hr
    exact ⟨cl, u, hu⟩
  choose! c el hyl using hmono
  have hK13 := fun j haj => charts_K13 (hgiso := hgiso) (hpiso := hpiso) hwU (fun i => rfl) hxr0 hB hZw hEw
    hyl hS hW j haj
  have hK2 := fun l hl j j' haj haj' hcj hcj' => charts_K2 (hgiso := hgiso) (hpiso := hpiso) hwU
    (fun i => rfl) hxr0 hB hZw hEw hyl hS hW hF hΨ hg hyM hfr hEU (fun l => rfl) l hl j j' haj haj' hcj hcj'
  classical
  refine ⟨e, fun i => W.presheaf.germ UW.1 w hwU (y i), a, ∑ l ∈ S, ∑ i, c l i, hxr0, hZw, UM, hyM, n, f, S,
    fun l i => if a i = 0 then 0 else c l i,
    fun l => if h : ∃ j, a j = 0 ∧ 1 ≤ c l j then some h.choose else none, hfr, hEU, ?_, ?_, ?_, ?_⟩
  · intro l hl
    refine ⟨el l, (el l).isUnit, ?_⟩
    rw [hyl l hl, mul_assoc]
    congr 1
    beta_reduce
    by_cases h : ∃ j, a j = 0 ∧ 1 ≤ c l j
    · rw [dif_pos h]
      have hj0 := h.choose_spec
      have hc1 : c l h.choose = 1 := le_antisymm
        ((Finset.single_le_sum (f := fun l' => c l' h.choose) (fun _ _ => Nat.zero_le _) hl).trans
          (hK13 _ hj0.1)) hj0.2
      have hother : ∀ i, i ≠ h.choose → a i = 0 → c l i = 0 := by
        intro i hi hai
        by_contra hne
        exact hi (hK2 l hl i h.choose hai hj0.1 (by omega) hj0.2)
      have hfac : ∀ i, W.presheaf.germ UW.1 w hwU (y i) ^ c l i =
          W.presheaf.germ UW.1 w hwU (y i) ^ (if a i = 0 then 0 else c l i) *
            (if i = h.choose then W.presheaf.germ UW.1 w hwU (y i) else 1) := by
        intro i
        by_cases hai : a i = 0
        · by_cases hij : i = h.choose
          · rw [if_pos hai, if_pos hij, hij, hc1]
            simp
          · rw [if_pos hai, if_neg hij, hother i hij hai]
            simp
        · have hij : i ≠ h.choose := fun h' => hai (h' ▸ hj0.1)
          rw [if_neg hai, if_neg hij, mul_one]
      rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    · rw [dif_neg h]
      simp only [Option.elim, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hai : a i = 0
      · have : c l i = 0 := by
          by_contra hne
          exact h ⟨i, hai, by omega⟩
        rw [if_pos hai, this]
      · rw [if_neg hai]
  · intro l hl i
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with hai
    · exact Nat.zero_le _
    · have h1 : c l i ≤ ∑ l ∈ S, ∑ i, c l i :=
        (Finset.single_le_sum (f := fun i => c l i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun l => ∑ i, c l i) (fun _ _ => Nat.zero_le _) hl)
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hai))
  · intro l hl j hj
    simp only at hj
    split_ifs at hj with h
    · cases hj
      exact h.choose_spec.1
  · intro l hl l' hl' j hj hj'
    simp only at hj hj'
    split_ifs at hj with h
    split_ifs at hj' with h'
    cases hj
    have hjj : h'.choose = h.choose := Option.some.inj hj'
    by_contra hne
    have hsum := hK13 _ h.choose_spec.1
    have hpair : c l h.choose + c l' h.choose ≤ ∑ l ∈ S, c l h.choose := by
      rw [← Finset.sum_pair (f := fun k => c k h.choose) hne]
      exact Finset.sum_le_sum_of_subset (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hl
        · rw [Finset.mem_singleton.mp hk]; exact hl')
    have h1 := h.choose_spec.2
    have h2 := h'.choose_spec.2
    rw [hjj] at h2
    omega

end Together.Embedded.XSide.ChartsOfFactorProof

namespace Together.Embedded.XSide

theorem chartsOfFactor : ChartsOfFactor.{u} := ChartsOfFactorProof.chartsOfFactor_main

end Together.Embedded.XSide
