import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMap
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealStalks

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

section

variable {O : Type u} [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O]

theorem exists_factor_dvd_of_dvd_mul_of_not_mem (p : Ideal O) [hp : p.IsPrime] (c : O) :
    c ≠ 0 → ∃ c₁ e : O, c = c₁ * e ∧ e ∉ p ∧ ∀ b ∉ p, ∀ x : O, c₁ ∣ b * x → c₁ ∣ x := by
  refine UniqueFactorizationMonoid.induction_on_prime c (fun h => absurd rfl h) (fun x hx _ => ?_)
    (fun a q ha hq ih _ => ?_)
  · exact ⟨1, x, (one_mul x).symm, fun h => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h hx),
      fun _ _ _ _ => one_dvd _⟩
  · obtain ⟨c₁, e, rfl, he, hc₁⟩ := ih ha
    by_cases hqp : q ∈ p
    · refine ⟨q * c₁, e, by ring, he, fun b hb x hx => ?_⟩
      have hqx : q ∣ b * x := dvd_trans (dvd_mul_right q c₁) hx
      rcases hq.dvd_or_dvd hqx with hqb | hqx'
      · obtain ⟨k, rfl⟩ := hqb
        exact absurd (p.mul_mem_right k hqp) hb
      · obtain ⟨x', rfl⟩ := hqx'
        have h' : q * c₁ ∣ q * (b * x') := by rwa [mul_left_comm] at hx
        exact mul_dvd_mul_left q (hc₁ b hb x' ((mul_dvd_mul_iff_left hq.ne_zero).1 h'))
    · exact ⟨c₁, q * e, by ring, fun h => (hp.mem_or_mem h).elim hqp he, hc₁⟩

theorem isInvertibleIdeal_of_localization_atPrime [IsNoetherianRing O] (I : Ideal O) {T : Type u} (R : T → Type u) [∀ t, CommRing (R t)]
    [∀ t, Algebra O (R t)] (p : T → Ideal O) [∀ t, (p t).IsPrime] [∀ t, IsLocalization.AtPrime (R t) (p t)]
    (hmem : ∀ f : O, (∀ t, algebraMap O (R t) f ∈ I.map (algebraMap O (R t))) → f ∈ I)
    (hinv : ∀ t, IsInvertibleIdeal (R t) (I.map (algebraMap O (R t)))) : IsInvertibleIdeal O I := by
  classical
  letI : NormalizedGCDMonoid O := Classical.arbitrary _
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian I : I.FG)
  have hIg : I ≤ Ideal.span {F.gcd id} := by
    rw [← hF]
    refine Submodule.span_le.2 fun f hf => ?_
    exact Ideal.mem_span_singleton.2 (Finset.gcd_dvd (f := id) hf)
  have hgI : F.gcd id ∈ I := by
    refine hmem _ fun t => ?_
    have := IsLocalization.AtPrime.isLocalRing (R t) (p t)
    obtain ⟨h, hh, hI⟩ := hinv t
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (p t).primeCompl h
    have hd : IsUnit (algebraMap O (R t) d) := IsLocalization.map_units (R t) d
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hcd
      exact nonZeroDivisors.ne_zero hh ((hd.mul_left_eq_zero).1 hcd)
    obtain ⟨c₁, e, rfl, he, hc₁⟩ := exists_factor_dvd_of_dvd_mul_of_not_mem (p t) c hc0
    have heu : IsUnit (algebraMap O (R t) e) :=
      IsLocalization.map_units (R t) (⟨e, he⟩ : (p t).primeCompl)
    have hspan : I.map (algebraMap O (R t)) = Ideal.span {algebraMap O (R t) c₁} := by
      rw [hI, ← Ideal.span_singleton_mul_right_unit hd, hcd, map_mul,
        Ideal.span_singleton_mul_right_unit heu]
    have hdiv : c₁ ∣ F.gcd id := by
      refine Finset.dvd_gcd fun f hf => ?_
      have hfI : f ∈ I := hF ▸ Submodule.subset_span hf
      have hfm := Ideal.mem_map_of_mem (algebraMap O (R t)) hfI
      rw [hspan, Ideal.mem_span_singleton] at hfm
      obtain ⟨x, hx⟩ := hfm
      obtain ⟨⟨x₀, d'⟩, hx₀⟩ := IsLocalization.surj (p t).primeCompl x
      have heq : algebraMap O (R t) (f * d') = algebraMap O (R t) (c₁ * x₀) := by
        rw [map_mul, map_mul, hx, mul_assoc, hx₀]
      obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists (p t).primeCompl (R t)).1 heq
      refine hc₁ (m * d') (fun h => ((inferInstance : (p t).IsPrime).mem_or_mem h).elim m.2 d'.2) f
        ⟨m * x₀, ?_⟩
      calc (m : O) * d' * f = m * (f * d') := by ring
        _ = m * (c₁ * x₀) := hm
        _ = c₁ * (m * x₀) := by ring
    rw [hspan]
    exact Ideal.mem_span_singleton.2 (map_dvd _ hdiv)
  have hg0 : F.gcd id ≠ 0 := by
    intro h0
    have hbot : I = ⊥ := by
      rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at hIg
      exact le_bot_iff.1 hIg
    by_cases hT : Nonempty T
    · obtain ⟨t⟩ := hT
      have := IsLocalization.AtPrime.isLocalRing (R t) (p t)
      obtain ⟨h, hh, hI⟩ := hinv t
      rw [hbot, Ideal.map_bot] at hI
      have h0' : h = 0 := by
        have hm := Ideal.mem_span_singleton_self h
        rw [← hI] at hm
        exact (Submodule.mem_bot _).1 hm
      exact nonZeroDivisors.ne_zero hh h0'
    · have h1 : (1 : O) ∈ I := hmem 1 fun t => (hT ⟨t⟩).elim
      rw [hbot] at h1
      exact one_ne_zero ((Submodule.mem_bot _).1 h1)
  exact ⟨F.gcd id, mem_nonZeroDivisors_of_ne_zero hg0,
    le_antisymm hIg (Ideal.span_le.2 (Set.singleton_subset_iff.2 hgI))⟩

end

section

theorem exists_specializes_of_mem_closure_image {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] [QuasiSober Z] {φ : Z → X}
    (hφ : Continuous φ) {P B : Set Z} (hP : IsOpen P) [TopologicalSpace.NoetherianSpace P] (hBP : B ⊆ P)
    (hB : closure B ∩ P ⊆ B) {y : X} (hy : y ∈ closure (φ '' B)) : ∃ z ∈ B, φ z ⤳ y := by
  have : TopologicalSpace.NoetherianSpace B := TopologicalSpace.NoetherianSpace.of_subset hBP
  obtain ⟨S, hS, hSup⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible (⊤ : TopologicalSpace.Closeds B)
  have hgen : ∀ k : S, ∃ z ∈ B, ∀ b : B,
      b ∈ ((k : TopologicalSpace.Closeds B) : Set B) → z ⤳ (b : Z) := by
    rintro ⟨k, hk⟩
    have hirr : IsIrreducible (((↑) : B → Z) '' (k : Set B)) :=
      (hS ⟨k, hk⟩).image _ continuous_subtype_val.continuousOn
    obtain ⟨z, hz⟩ := QuasiSober.sober hirr.closure isClosed_closure
    have hzP : z ∈ P := by
      rw [hz.mem_open_set_iff hP]
      obtain ⟨_, ⟨b, _, rfl⟩⟩ := hirr.nonempty
      exact ⟨b, subset_closure ⟨b, by assumption, rfl⟩, hBP b.2⟩
    have hKB : ((↑) : B → Z) '' (k : Set B) ⊆ B := by
      rintro _ ⟨b, _, rfl⟩
      exact b.2
    refine ⟨z, hB ⟨closure_mono hKB hz.mem, hzP⟩, fun b hb => ?_⟩
    rw [specializes_iff_mem_closure, hz.def]
    exact subset_closure ⟨b, hb, rfl⟩
  choose ζ hζB hζ using hgen
  have hcov : φ '' B ⊆ ⋃ k : S, closure {φ (ζ k)} := by
    rintro _ ⟨b, hb, rfl⟩
    have hmem : (⟨b, hb⟩ : B) ∈ ((S.sup id : TopologicalSpace.Closeds B) : Set B) := by
      rw [← hSup]; trivial
    rw [TopologicalSpace.Closeds.coe_finset_sup, Finset.sup_eq_iSup] at hmem
    obtain ⟨k, hk, hbk⟩ := Set.mem_iUnion₂.1 hmem
    exact Set.mem_iUnion.2 ⟨⟨k, hk⟩,
      specializes_iff_mem_closure.1 ((hζ ⟨k, hk⟩ ⟨b, hb⟩ hbk).map hφ)⟩
  have hcl : IsClosed (⋃ k : S, closure {φ (ζ k)}) :=
    isClosed_iUnion_of_finite fun k => isClosed_closure
  obtain ⟨k, hyk⟩ := Set.mem_iUnion.1 (closure_minimal hcov hcl hy)
  exact ⟨ζ k, hζB k, specializes_iff_mem_closure.2 hyk⟩

end

section

private theorem map_germ_ideal_congr {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (W W' : X.affineOpens) (h : W = W') (hW : x ∈ W.1) (hW' : x ∈ W'.1) :
    Ideal.map (X.presheaf.germ W.1 x hW).hom (I.ideal W)
      = Ideal.map (X.presheaf.germ W'.1 x hW').hom (I.ideal W') := by
  subst h
  rfl

private theorem map_germ_ideal_affineBasicOpen {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (f : Γ(X, U.1)) (hxU : x ∈ U.1)
    (hxf : x ∈ (X.affineBasicOpen f).1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U)
      = Ideal.map (X.presheaf.germ (X.affineBasicOpen f).1 x hxf).hom
          (I.ideal (X.affineBasicOpen f)) := by
  have hxf' : x ∈ X.basicOpen f := hxf
  have hgerm : (X.presheaf.germ (X.basicOpen f) x hxf').hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      = (X.presheaf.germ U.1 x hxU).hom := by
    rw [← CommRingCat.hom_comp, X.presheaf.germ_res]
  have h1 : Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom
      (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U))
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
    rw [Ideal.map_map, hgerm]
  rw [← h1]
  exact congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom J) (I.map_ideal_basicOpen U f)

private theorem map_germ_ideal_eq {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (V U : X.affineOpens) (hxV : x ∈ V.1) (hxU : x ∈ U.1) :
    Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V)
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
  obtain ⟨f, g, hfg, hxf⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hxV, hxU⟩
  have hxg : x ∈ X.basicOpen g := by rw [← hfg]; exact hxf
  have hW : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
  rw [map_germ_ideal_affineBasicOpen I x V f hxV hxf,
    map_germ_ideal_affineBasicOpen I x U g hxU hxg]
  exact map_germ_ideal_congr I x (X.affineBasicOpen f) (X.affineBasicOpen g) hW hxf hxg

theorem stalkIdeal_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) : stalkIdeal I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  unfold stalkIdeal
  refine le_antisymm (iSup₂_le fun V hxV => le_of_eq (map_germ_ideal_eq I x V U hxV hx)) ?_
  exact le_iSup₂_of_le (f := fun (V : X.affineOpens) (hxV : x ∈ (V : X.Opens)) =>
    (I.ideal V).map (X.presheaf.germ V.1 x hxV).hom) U hx le_rfl

private theorem germ_comp_appLE {X Y : Scheme.{u}} (h : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (e : V ≤ h ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) :
    (Y.presheaf.germ V y hy).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) (e hy)).hom := by
  have key : h.appLE U V e ≫ Y.presheaf.germ V y hy
      = X.presheaf.germ U (h.base y) (e hy) ≫ h.stalkMap y := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (Scheme.Hom.germ_stalkMap ..).symm
  simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom key

theorem stalkIdeal_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    stalkIdeal (I.comap h) y =
      Ideal.map (h.stalkMap y).hom (stalkIdeal I (h.base y)) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (show h.base y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, e⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show y ∈ h ⁻¹ᵁ U from hxU)
  have hcomp : (Y.presheaf.germ V y hyV).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) hxU).hom :=
    germ_comp_appLE h U V e y hyV
  rw [stalkIdeal_eq_map_germ (I.comap h) y ⟨V, hV⟩ hyV,
    stalkIdeal_eq_map_germ I (h.base y) ⟨U, hU⟩ hxU,
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE I h ⟨U, hU⟩ ⟨V, hV⟩ e,
    Ideal.map_map, Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ (I.ideal ⟨U, hU⟩)) hcomp

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealStalks
