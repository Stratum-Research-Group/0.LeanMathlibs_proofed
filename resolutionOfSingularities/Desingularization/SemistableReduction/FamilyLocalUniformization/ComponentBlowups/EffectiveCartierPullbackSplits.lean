import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.ComponentDecomposition
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals
universe u

theorem exists_not_mem_mul_eq_zero_of_iSup_eq_span {A : Type*} [CommRing A] {ι : Type*} (P : Ideal A) [hP : P.IsPrime] (f : A)
    (hf : f ∈ nonZeroDivisors A) (β κ : ι → Ideal A) (hβ : ⨆ i, β i = Ideal.span {f})
    (hβκ : ∀ i, β i * κ i = ⊥) : ∃ i, ∃ c, c ∉ P ∧ ∀ x ∈ κ i, c * x = 0 := by
  by_contra hcon
  push Not at hcon
  have hle : ∀ i, β i ≤ Ideal.span {f} * P := by
    intro i y hy
    have hyf : y ∈ Ideal.span {f} := hβ ▸ (le_iSup β i hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hyf
    rw [Ideal.mem_span_singleton_mul]
    refine ⟨z, ?_, mul_comm _ _⟩
    by_contra hzP
    obtain ⟨x, hx, hzx⟩ := hcon i z hzP
    apply hzx
    have h0 : z * f * x = 0 := by
      have := Ideal.mul_mem_mul hy hx
      rw [hβκ i, Ideal.mem_bot] at this
      exact this
    exact (mem_nonZeroDivisors_iff.mp hf).1 _ (by rw [← h0]; ring)
  have hf1 : f ∈ Ideal.span {f} * P := by
    have : Ideal.span {f} ≤ Ideal.span {f} * P := (le_of_eq hβ.symm).trans (iSup_le hle)
    exact this (Ideal.mem_span_singleton_self f)
  obtain ⟨p, hp, hfp⟩ := Ideal.mem_span_singleton_mul.mp hf1
  have h1 : 1 - p = 0 := (mem_nonZeroDivisors_iff.mp hf).1 _ (by rw [mul_sub, mul_one, hfp, sub_self])
  rw [sub_eq_zero] at h1
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (h1 ▸ hp))

variable {T : Scheme.{u}}

def VanishesOn (I : T.IdealSheafData) (W : T.Opens) : Prop :=
  ∀ U : T.affineOpens, (U : T.Opens) ≤ W → I.ideal U = ⊥

theorem vanishesOn_sSup (I : T.IdealSheafData) (S : Set T.Opens) (h : ∀ W ∈ S, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.VanishesOn I W) : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.VanishesOn I (sSup S) := by
  intro U hU
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_bot]
  apply T.IsSheaf.section_ext
  intro x hx
  obtain ⟨W, hWS, hxW⟩ := Opens.mem_sSup.mp (hU hx)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ := (T.isBasis_affineOpens).exists_subset_of_mem_open
    (Set.mem_inter hxW hx) (W ⊓ U.1).isOpen
  have hVU : V ≤ U.1 := fun z hz => (hVle hz).2
  have hVW : V ≤ W := fun z hz => (hVle hz).1
  refine ⟨V, hVU, hxV, ?_⟩
  have h1 := I.ideal_le_comap_ideal (U := ⟨V, hV⟩) (V := U) hVU hy
  rw [Ideal.mem_comap, h W hWS ⟨V, hV⟩ hVW, Ideal.mem_bot] at h1
  rw [map_zero]
  exact h1

theorem vanishesOn_of_comap_eq_bot (I : T.IdealSheafData) (W : T.Opens) (h : I.comap W.ι = ⊥) : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.VanishesOn I W := by
  intro U hU
  have hA : IsAffineOpen (W.ι ⁻¹ᵁ U.1) :=
    U.2.preimage_of_isOpenImmersion W.ι (by rw [Scheme.Opens.opensRange_ι]; exact hU)
  have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I W.ι ⟨_, hA⟩
  rw [h, Scheme.IdealSheafData.ideal_bot] at h1
  have heq : W.ι ''ᵁ (W.ι ⁻¹ᵁ U.1) = U.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hU
  let U' : T.affineOpens := ⟨W.ι ''ᵁ (W.ι ⁻¹ᵁ U.1), hA.image_of_isOpenImmersion W.ι⟩
  have h2 : I.ideal U' = ⊥ := by
    have hsurj : Function.Surjective (W.ι.appIso (W.ι ⁻¹ᵁ U.1)).inv.hom :=
      (ConcreteCategory.bijective_of_isIso (W.ι.appIso (W.ι ⁻¹ᵁ U.1)).inv).2
    have h3 := Ideal.map_comap_of_surjective _ hsurj (I.ideal U')
    rw [← h3, show Ideal.comap _ (I.ideal U') = ⊥ from h1.symm, Ideal.map_bot]
  have hU' : U' = U := Subtype.ext heq
  rw [hU'] at h2
  exact h2

theorem comap_eq_bot_of_vanishesOn (I : T.IdealSheafData) (W : T.Opens) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.VanishesOn I W) : I.comap W.ι = ⊥ := by
  refine le_bot_iff.mp ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    h ⟨_, U.2.image_of_isOpenImmersion _⟩
      ((W.ι.image_le_opensRange _).trans (Scheme.Opens.opensRange_ι W).le)]
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_bot] at hx
  rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (W.ι.appIso U).inv).1).mp hx

theorem le_ker_iff_comap_le_bot {X Y : Scheme.{u}} (q : Y.IdealSheafData) (h : X ⟶ Y) : q ≤ h.ker ↔ q.comap h ≤ ⊥ := by
  rw [← Scheme.IdealSheafData.map_bot]
  exact Scheme.IdealSheafData.le_map_iff_comap_le

theorem comap_bot {X Y : Scheme.{u}} (h : X ⟶ Y) : (⊥ : Y.IdealSheafData).comap h = ⊥ :=
  (Scheme.IdealSheafData.map_gc h).l_bot

theorem mul_le_inf {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ I ⊓ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  exact Ideal.mul_le_inf

theorem vanishesOn_basicOpen_of_mul_eq_zero (I : T.IdealSheafData) (U₀ : T.affineOpens) (c : Γ(T, U₀.1))
    (hc : ∀ x ∈ I.ideal U₀, c * x = 0) : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.VanishesOn I (T.basicOpen c) := by
  intro U hU
  have hle : (U : T.Opens) ≤ U₀.1 := hU.trans (T.basicOpen_le c)
  rw [← I.map_ideal (U := U) (V := U₀) hle, Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  rw [RingHom.mem_ker]
  have hunit := T.toRingedSpace.isUnit_res_basicOpen c
  have h0 : (T.presheaf.map (homOfLE (T.basicOpen_le c)).op).hom x = 0 := by
    have h0 := congrArg (T.presheaf.map (homOfLE (T.basicOpen_le c)).op).hom (hc x hx)
    rw [map_mul, map_zero] at h0
    exact (hunit.mul_right_eq_zero).mp h0
  have key : (T.presheaf.map (homOfLE hU).op).hom ((T.presheaf.map (homOfLE (T.basicOpen_le c)).op).hom x) = 0 := by
    rw [h0, map_zero]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp] at key
  exact key

theorem ideal_affineBasicOpen_ne_bot_of_span_nonZeroDivisor (A : T.IdealSheafData) (U₀ : T.affineOpens) (f : Γ(T, U₀.1))
    (hf : f ∈ nonZeroDivisors Γ(T, U₀.1)) (hU₀ : A.ideal U₀ = Ideal.span {f}) (h : Γ(T, U₀.1)) (t : T)
    (ht : t ∈ U₀.1) (hth : t ∈ T.basicOpen h) (hzero : A.ideal (T.affineBasicOpen h) = ⊥) : False := by
  have h1 := A.map_ideal_basicOpen U₀ h
  rw [hU₀, Ideal.map_span, Set.image_singleton] at h1
  have h3 : (T.presheaf.map (homOfLE (T.basicOpen_le h)).op).hom f = 0 :=
    (Ideal.span_singleton_eq_bot (α := Γ(T, T.basicOpen h))).mp (h1.trans hzero)
  have := U₀.2.isLocalization_basicOpen h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers h) Γ(T, T.basicOpen h) f).mp h3
  have hhn : h ^ n = 0 := (mem_nonZeroDivisors_iff.mp hf).2 _ hn
  rw [Scheme.mem_basicOpen _ _ _ ht] at hth
  have := hth.pow n
  rw [← map_pow, hhn, map_zero] at this
  exact not_isUnit_zero this

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
universe u
open Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals Scheme.IdealSheafData

theorem effectiveCartierPullbackSplits : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.EffectiveCartierPullbackSplits.{u} := by
  intro X _ m q a T g hq ha hE
  classical
  let b : Fin m → X.IdealSheafData := fun i => a ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k
  have hbq : ∀ i j, j ≠ i → b j ≤ q i := fun i j hji =>
    inf_le_right.trans (iInf₂_le (f := fun k (_ : k ≠ j) => q k) i hji.symm)
  have hbqi : ∀ i, b i * q i = ⊥ := by
    intro i
    rw [eq_bot_iff, ← hq]
    refine (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.mul_le_inf _ _).trans (le_iInf fun k => ?_)
    by_cases hk : k = i
    · subst hk; exact inf_le_right
    · exact inf_le_left.trans (hbq k i (Ne.symm hk))
  let Q : Fin m → T.IdealSheafData := fun i => (q i).comap g
  let B : Fin m → T.IdealSheafData := fun i => (b i).comap g
  have hA : a.comap g = ⨆ i, B i := by
    calc a.comap g = (⨆ i, b i).comap g := congrArg (fun J => J.comap g) ha
      _ = ⨆ i, B i := comap_iSup g _
  have hBQ : ∀ i, B i * Q i = ⊥ := by
    intro i
    show (b i).comap g * (q i).comap g = ⊥
    rw [← comap_mul, hbqi, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.comap_bot]
  have hBQ' : ∀ i j, j ≠ i → B j ≤ Q i := fun i j h => comap_mono g (hbq i j h)
  refine ⟨fun i => sSup {W | VanishesOn (Q i) W}, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨U₀, f, ht, hf, hU₀⟩ := hE t
    let P : Ideal Γ(T, U₀.1) :=
      Ideal.comap (T.presheaf.germ U₀.1 t ht).hom (IsLocalRing.maximalIdeal _)
    obtain ⟨i, c, hcP, hc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.exists_not_mem_mul_eq_zero_of_iSup_eq_span P f hf (fun i => (B i).ideal U₀) (fun i => (Q i).ideal U₀)
      (by rw [← hU₀, hA, ideal_iSup, iSup_apply]) (fun i => congrArg (fun J => J.ideal U₀) (hBQ i))
    refine ⟨i, Opens.mem_sSup.mpr ⟨T.basicOpen c, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.vanishesOn_basicOpen_of_mul_eq_zero (Q i) U₀ c hc, ?_⟩⟩
    rw [Scheme.mem_basicOpen _ _ _ ht]
    exact IsLocalRing.notMem_maximalIdeal.mp hcP
  · intro i j hij
    rw [disjoint_iff, eq_bot_iff]
    rintro t ⟨hti, htj⟩
    obtain ⟨W, hW, htW⟩ := Opens.mem_sSup.mp hti
    obtain ⟨W', hW', htW'⟩ := Opens.mem_sSup.mp htj
    obtain ⟨U₀, f, ht, hf, hU₀⟩ := hE t
    obtain ⟨h, hhle, hth⟩ := U₀.2.exists_basicOpen_le (V := W ⊓ W') ⟨t, htW, htW'⟩ ht
    exfalso
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.ideal_affineBasicOpen_ne_bot_of_span_nonZeroDivisor (a.comap g) U₀ f hf hU₀ h t ht hth ?_
    rw [hA, ideal_iSup, iSup_apply, eq_bot_iff, iSup_le_iff]
    intro k
    have hWi : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.VanishesOn (Q i) W := hW
    have hWj : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.VanishesOn (Q j) W' := hW'
    by_cases hk : k = i
    · subst hk
      refine (le_of_eq ?_).trans (ideal_mono (hBQ' j k hij) _) |>.trans_eq ?_
      · rfl
      · exact hWj _ (hhle.trans inf_le_right)
    · refine (ideal_mono (hBQ' i k hk) _).trans_eq ?_
      exact hWi _ (hhle.trans inf_le_left)
  · intro i
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.le_ker_iff_comap_le_bot, comap_comp]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.comap_eq_bot_of_vanishesOn _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.vanishesOn_sSup _ _ fun W hW => hW)).le
  · intro i V' hV'
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.le_ker_iff_comap_le_bot, comap_comp] at hV'
    exact le_sSup (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.VanishingIdeals.vanishesOn_of_comap_eq_bot _ _ (le_bot_iff.mp hV'))

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
