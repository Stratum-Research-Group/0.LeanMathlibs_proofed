import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.PLeaves.Spread
import Together.Embedded.PLeaves.IdealAt
import Desingularization.HironakaResolution.Schemes.IdealSheafData

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.ThirdBlowup

open Desingularization

theorem stalks_exists_away_map_eq {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime]
    (Ap : Type u) [CommRing Ap] [Algebra A Ap] [IsLocalization.AtPrime Ap p]
    (I J : Ideal A) (hI : I.FG) (hJ : J.FG)
    (hIJ : I.map (algebraMap A Ap) = J.map (algebraMap A Ap)) :
    ∃ t ∉ p, ∀ (At : Type u) [CommRing At] [Algebra A At] [IsLocalization.Away t At],
      I.map (algebraMap A At) = J.map (algebraMap A At) := by
  classical
  obtain ⟨G, rfl⟩ := hI
  obtain ⟨G', rfl⟩ := hJ
  have h1 : ∀ g ∈ G, ∃ s ∈ p.primeCompl, s * g ∈ Ideal.span (G' : Set A) := by
    intro g hg
    have : algebraMap A Ap g ∈ (Ideal.span (G' : Set A)).map (algebraMap A Ap) := by
      rw [← hIJ]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := p.primeCompl) (S := Ap) _ g).mp this
  have h2 : ∀ g ∈ G', ∃ s ∈ p.primeCompl, s * g ∈ Ideal.span (G : Set A) := by
    intro g hg
    have : algebraMap A Ap g ∈ (Ideal.span (G : Set A)).map (algebraMap A Ap) := by
      rw [hIJ]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := p.primeCompl) (S := Ap) _ g).mp this
  choose! s hsp hs using h1
  choose! s' hsp' hs' using h2
  refine ⟨(∏ g ∈ G, s g) * ∏ g ∈ G', s' g, ?_, ?_⟩
  · exact p.primeCompl.mul_mem (p.primeCompl.prod_mem fun g hg => hsp g hg)
      (p.primeCompl.prod_mem fun g hg => hsp' g hg)
  · intro At _ _ _
    have ht : IsUnit (algebraMap A At ((∏ g ∈ G, s g) * ∏ g ∈ G', s' g)) :=
      IsLocalization.Away.algebraMap_isUnit _
    have hunit : ∀ a, a ∣ (∏ g ∈ G, s g) * ∏ g ∈ G', s' g → IsUnit (algebraMap A At a) :=
      fun a ha => isUnit_of_dvd_unit (map_dvd _ ha) ht
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hu := hunit (s g) (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem s hg) _)
      rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hs g hg)
    · rw [Ideal.map_span (algebraMap A At) (G' : Set A), Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hu := hunit (s' g) (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem s' hg) _)
      rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hs' g hg)

theorem exists_basicOpen_ideal_eq_span_of_idealAt {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (K : Y.IdealSheafData) (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1) {n : ℕ} (h : Fin n → Γ(Y, U.1))
    (hK : idealAt K y = Ideal.span (Set.range fun i => Y.presheaf.germ U.1 y hy (h i))) :
    ∃ t : Γ(Y, U.1), y ∈ Y.basicOpen t ∧
      K.ideal (Y.affineBasicOpen t) =
        Ideal.span (Set.range fun i => (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom (h i)) := by
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have hloc := U.2.isLocalization_stalk ⟨y, hy⟩
  have hmap : (K.ideal U).map (algebraMap Γ(Y, U.1) (Y.presheaf.stalk y)) =
      (Ideal.span (Set.range h)).map (algebraMap Γ(Y, U.1) (Y.presheaf.stalk y)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rw [idealAt_eq_map_germ K U y hy] at hK
    exact hK
  obtain ⟨t, htp, ht⟩ := stalks_exists_away_map_eq (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
    (Y.presheaf.stalk y) (K.ideal U) (Ideal.span (Set.range h)) (IsNoetherian.noetherian _)
    (Submodule.fg_span (Set.finite_range h)) hmap
  have hyt : y ∈ Y.basicOpen t := by
    rw [Scheme.mem_basicOpen _ _ _ hy]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ _ t).mpr htp
  refine ⟨t, hyt, ?_⟩
  let _ : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen t) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom.toAlgebra
  have hAway : IsLocalization.Away t Γ(Y, Y.basicOpen t) := U.2.isLocalization_basicOpen t
  rw [← K.map_ideal_basicOpen]
  have := ht Γ(Y, Y.basicOpen t)
  rw [Ideal.map_span, ← Set.range_comp] at this
  exact this

theorem fromSpecStalk_mem_support_iff {Y : Scheme.{u}} (J : Y.IdealSheafData) (y : Y)
    (Q : PrimeSpectrum (Y.presheaf.stalk y)) :
    (Y.fromSpecStalk y).base Q ∈ (J.support : Set Y) ↔ idealAt J y ≤ Q.asIdeal := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hU' : IsAffineOpen U := hU
  let U' : Y.affineOpens := ⟨U, hU⟩
  have hfs : Y.fromSpecStalk y = Spec.map (Y.presheaf.germ U y hyU) ≫ hU'.fromSpec :=
    (hU'.fromSpecStalk_eq_fromSpecStalk hyU).symm
  rw [idealAt_eq_map_germ J U' y hyU, hfs]
  set P := (Spec.map (Y.presheaf.germ U y hyU)).base Q with hPdef
  change hU'.fromSpec.base P ∈ (J.support : Set Y) ↔ _
  have hPU : hU'.fromSpec.base P ∈ U := by
    have : hU'.fromSpec.base P ∈ Set.range hU'.fromSpec := ⟨P, rfl⟩
    rwa [hU'.range_fromSpec] at this
  have key : ∀ f : Γ(Y, U), hU'.fromSpec.base P ∈ Y.basicOpen f ↔ f ∉ P.asIdeal := by
    intro f
    have h1 := congrArg (fun V => P ∈ V) (hU'.fromSpec_preimage_basicOpen f)
    exact (Iff.of_eq h1).trans (PrimeSpectrum.mem_basicOpen _ _)
  have hP : P.asIdeal = Q.asIdeal.comap (Y.presheaf.germ U y hyU).hom := rfl
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U') hPU,
    Scheme.mem_zeroLocus_iff, Ideal.map_le_iff_le_comap, ← hP]
  refine ⟨fun H f hf => ?_, fun H f hf hfP => ?_⟩
  · by_contra hfP
    exact H f hf ((key f).mpr hfP)
  · exact (key f).mp hfP (H hf)

theorem idealAt_vanishingIdeal {Y : Scheme.{u}} (C : Closeds Y) (y : Y) :
    idealAt (Scheme.IdealSheafData.vanishingIdeal C) y =
      ⨅ (Q : PrimeSpectrum (Y.presheaf.stalk y)) (_ : (Y.fromSpecStalk y).base Q ∈ (C : Set Y)), Q.asIdeal := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hU' : IsAffineOpen U := hU
  let U' : Y.affineOpens := ⟨U, hU⟩
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal C).support : Set Y) = C :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal C
  have hrad : (idealAt (Scheme.IdealSheafData.vanishingIdeal C) y).IsRadical := by
    rw [idealAt_eq_map_germ _ U' y hyU]
    let _ := Y.presheaf.algebra_section_stalk (⟨y, hyU⟩ : U)
    have hloc := hU'.isLocalization_stalk ⟨y, hyU⟩
    have h1 : (Scheme.IdealSheafData.vanishingIdeal C).ideal U' =
        ((Scheme.IdealSheafData.vanishingIdeal C).ideal U').radical := by
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      exact (PrimeSpectrum.isRadical_vanishingIdeal _).radical.symm
    change (Ideal.map (algebraMap Γ(Y, U) (Y.presheaf.stalk y)) _).IsRadical
    rw [h1, IsLocalization.map_radical (M := (hU'.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl)]
    exact Ideal.radical_isRadical _
  apply le_antisymm
  · refine le_iInf₂ fun Q hQ => ?_
    rw [← fromSpecStalk_mem_support_iff, hsupp]
    exact hQ
  · rw [← hrad.radical, Ideal.radical_eq_sInf]
    refine le_sInf fun P hP => ?_
    obtain ⟨hle, hPp⟩ := hP
    have hQ : (Y.fromSpecStalk y).base (⟨P, hPp⟩ : PrimeSpectrum _) ∈ (C : Set Y) := by
      rw [← hsupp, fromSpecStalk_mem_support_iff]
      exact hle
    exact iInf₂_le (f := fun (Q : PrimeSpectrum (Y.presheaf.stalk y))
      (_ : (Y.fromSpecStalk y).base Q ∈ (C : Set Y)) => Q.asIdeal) ⟨P, hPp⟩ hQ

theorem idealAt_comap {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y) (x : X) :
    idealAt (J.comap f) x = (idealAt J (f.base x)).map (f.stalkMap x).hom := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V from hxV) (f ⁻¹ᵁ V).isOpen
  let U' : X.affineOpens := ⟨U, hU⟩
  let V' : Y.affineOpens := ⟨V, hV⟩
  have hUV' : (U' : X.Opens) ≤ f ⁻¹ᵁ (V' : Y.Opens) := hUV
  rw [idealAt_eq_map_germ _ U' x hxU, idealAt_eq_map_germ J V' (f.base x) hxV,
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE J f V' U' hUV', Ideal.map_map, Ideal.map_map,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 2
  rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]

theorem goodAt_of_idealAt {M : Scheme.{u}} [IsLocallyNoetherian M] {E X : Closeds M} {x : M}
    (U : M.affineOpens) (hx : x ∈ U.1) {n : ℕ} (f : Fin n → Γ(M, U.1)) (S T : Finset (Fin n))
    (hST : Disjoint S T)
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun i => M.presheaf.germ U.1 x hx (f i)))
    (hE : idealAt (Scheme.IdealSheafData.vanishingIdeal E) x =
      Ideal.span {∏ i ∈ S, M.presheaf.germ U.1 x hx (f i)})
    (hX : idealAt (Scheme.IdealSheafData.vanishingIdeal X) x =
      Ideal.span ((fun i => M.presheaf.germ U.1 x hx (f i)) '' (T : Set (Fin n)))) :
    GoodAt E X x := by
  classical

  obtain ⟨t₁, hxt₁, ht₁⟩ := stalkGeneratorSpreads M (Scheme.IdealSheafData.vanishingIdeal E) U x hx
    (∏ i ∈ S, f i) (by rw [hE, map_prod])
  let U₁ : M.affineOpens := M.affineBasicOpen t₁
  let r₁ : Γ(M, U.1) →+* Γ(M, U₁.1) := (M.presheaf.map (homOfLE (M.basicOpen_le t₁)).op).hom
  let f₁ : Fin n → Γ(M, U₁.1) := fun i => r₁ (f i)
  have hgerm₁ : ∀ i, M.presheaf.germ U₁.1 x hxt₁ (f₁ i) = M.presheaf.germ U.1 x hx (f i) :=
    fun i => M.presheaf.germ_res_apply _ _ _ _

  let h : Fin n → Γ(M, U₁.1) := fun i => if i ∈ T then f₁ i else 0
  have hspan : ∀ {R : Type u} [CommRing R] (φ : Γ(M, U₁.1) →+* R),
      Ideal.span (Set.range fun i => φ (h i)) = Ideal.span ((fun i => φ (f₁ i)) '' (T : Set (Fin n))) := by
    intro R _ φ
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ T
      · simp only [h, if_pos hi]; exact Ideal.subset_span ⟨i, hi, rfl⟩
      · simp only [h, if_neg hi, map_zero]; exact Ideal.zero_mem _
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Ideal.subset_span ⟨i, by simp only [h, if_pos (show i ∈ T from hi)]⟩
  obtain ⟨t₂, hxt₂, ht₂⟩ := exists_basicOpen_ideal_eq_span_of_idealAt
    (Scheme.IdealSheafData.vanishingIdeal X) U₁ x hxt₁ h (by
      rw [hX, hspan (M.presheaf.germ U₁.1 x hxt₁).hom]
      congr 1
      ext g
      simp only [Set.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hgerm₁ i⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hgerm₁ i).symm⟩)
  let r₂ := (M.presheaf.map (homOfLE (M.basicOpen_le t₂)).op).hom
  let f₂ : Fin n → Γ(M, (M.affineBasicOpen t₂).1) := fun i => r₂ (f₁ i)
  have hgerm₂ : ∀ i, M.presheaf.germ (M.affineBasicOpen t₂).1 x hxt₂ (f₂ i) =
      M.presheaf.germ U.1 x hx (f i) :=
    fun i => (M.presheaf.germ_res_apply _ _ _ _).trans (hgerm₁ i)
  refine ⟨M.affineBasicOpen t₂, hxt₂, n, f₂, S, T, hST, ?_, ?_, ?_⟩
  · convert hf using 2 with i
    exact hgerm₂ i
  · rw [← (Scheme.IdealSheafData.vanishingIdeal E).map_ideal_basicOpen U₁ t₂, ht₁]
    erw [Ideal.map_span]
    have hset : r₂ '' {r₁ (∏ i ∈ S, f i)} = {∏ i ∈ S, f₂ i} := by
      rw [Set.image_singleton]
      simp only [map_prod]
      rfl
    exact congrArg Ideal.span hset
  · rw [ht₂, hspan r₂]
    rfl

end Together.Embedded.ThirdBlowup
