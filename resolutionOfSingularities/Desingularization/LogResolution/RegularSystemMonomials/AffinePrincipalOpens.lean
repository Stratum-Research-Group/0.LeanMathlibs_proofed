import Mathlib
open AlgebraicGeometry CategoryTheory
namespace Desingularization.LogResolution.RegularSystemMonomials
universe u

private lemma res_res_aux {W : Scheme.{u}} {O₁ O₂ O₃ : W.Opens} (h₁ : O₁ ≤ O₂) (h₂ : O₂ ≤ O₃)
    (h₃ : O₁ ≤ O₃) (x : Γ(W, O₃)) :
    (W.presheaf.map (homOfLE h₁).op).hom ((W.presheaf.map (homOfLE h₂).op).hom x) =
      (W.presheaf.map (homOfLE h₃).op).hom x := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

private lemma germ_res_aux {W : Scheme.{u}} {O₁ O₂ : W.Opens} (h : O₁ ≤ O₂) (w : W)
    (hw : w ∈ O₁) (hw' : w ∈ O₂) (x : Γ(W, O₂)) :
    (W.presheaf.germ O₁ w hw).hom ((W.presheaf.map (homOfLE h).op).hom x) =
      (W.presheaf.germ O₂ w hw').hom x := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_res]

private lemma exists_mem_span_singleton_eq_aux {R : Type*} [CommRing R] [IsLocalRing R]
    (S : Set R) (g : R) (h0 : (0 : R) ∈ S) (h : Ideal.span S = Ideal.span {g}) :
    ∃ s ∈ S, Ideal.span {s} = Ideal.span {g} := by
  have hg : g ∈ Submodule.span R S := by
    change g ∈ Ideal.span S
    rw [h]; exact Ideal.subset_span rfl
  obtain ⟨n, f, c, hc⟩ := Submodule.mem_span_set'.1 hg
  have hd : ∀ i, ∃ a, a * g = (c i : R) := fun i =>
    Ideal.mem_span_singleton'.1 (h ▸ Ideal.subset_span (c i).2)
  choose d hd using hd
  have key : (∑ i, f i * d i) * g = g := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hd i, mul_assoc]
  by_cases hu : ∃ i, IsUnit (d i)
  · obtain ⟨i, hi⟩ := hu
    refine ⟨c i, (c i).2, ?_⟩
    rw [← hd i]
    exact Ideal.span_singleton_mul_left_unit hi g
  · push Not at hu
    have hm : (∑ i, f i * d i) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
        ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hu i)))
    have h1 : IsUnit (1 - ∑ i, f i * d i) := by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (∑ i, f i * d i) with h2 | h2
      · exact absurd h2 (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hm))
      · exact h2
    have hg0 : g = 0 := by
      have h3 : (1 - ∑ i, f i * d i) * g = 0 := by rw [sub_mul, one_mul, key, sub_self]
      exact h1.mul_right_eq_zero.1 h3
    exact ⟨0, h0, by rw [hg0]⟩

theorem exists_affineOpen_ideal_eq_span_singleton {W : Scheme.{u}} [IsLocallyNoetherian W] (J : W.IdealSheafData) (w : W)
    (V : W.affineOpens) (hw : w ∈ V.1) (g : W.presheaf.stalk w)
    (h : Ideal.span ((W.presheaf.germ V.1 w hw).hom '' (J.ideal V : Set Γ(W, V.1))) = Ideal.span {g}) :
    ∃ (U : W.affineOpens) (hU : w ∈ U.1) (f : Γ(W, U.1)),
      J.ideal U = Ideal.span {f} ∧ Ideal.span {(W.presheaf.germ U.1 w hU).hom f} = Ideal.span {g} := by
  classical
  have h0 : (0 : W.presheaf.stalk w) ∈
      (W.presheaf.germ V.1 w hw).hom '' (J.ideal V : Set Γ(W, V.1)) :=
    ⟨0, (J.ideal V).zero_mem, map_zero _⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hag⟩ := exists_mem_span_singleton_eq_aux _ g h0 h
  have hN : ∀ (N : Ideal Γ(W, V.1)) (hNfg : N.FG), N ≤ J.ideal V →
      ∃ (O : W.Opens) (_ : w ∈ O) (hOV : O ≤ V.1), ∀ x ∈ N, ∃ c : Γ(W, O),
        c * (W.presheaf.map (homOfLE hOV).op).hom a = (W.presheaf.map (homOfLE hOV).op).hom x := by
    intro N hNfg
    induction N, hNfg using Submodule.fg_induction with
    | singleton x =>
      intro hx
      have hxJ : x ∈ J.ideal V := hx (Submodule.mem_span_singleton_self x)
      have hgx : (W.presheaf.germ V.1 w hw).hom x ∈
          Ideal.span {(W.presheaf.germ V.1 w hw).hom a} := by
        rw [hag, ← h]; exact Ideal.subset_span ⟨x, hxJ, rfl⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hgx
      obtain ⟨O₁, hw₁, c₁, hc₁⟩ := W.presheaf.exists_germ_eq c
      have hw₂ : w ∈ O₁ ⊓ V.1 := ⟨hw₁, hw⟩
      have e : (W.presheaf.germ (O₁ ⊓ V.1) w hw₂).hom
            ((W.presheaf.map (homOfLE (inf_le_left : O₁ ⊓ V.1 ≤ O₁)).op).hom c₁ *
              (W.presheaf.map (homOfLE (inf_le_right : O₁ ⊓ V.1 ≤ V.1)).op).hom a) =
          (W.presheaf.germ (O₁ ⊓ V.1) w hw₂).hom
            ((W.presheaf.map (homOfLE (inf_le_right : O₁ ⊓ V.1 ≤ V.1)).op).hom x) := by
        rw [map_mul, germ_res_aux _ _ _ hw₁, germ_res_aux _ _ _ hw, germ_res_aux _ _ _ hw]
        rw [← hc]
        congr 1
      obtain ⟨O, hwO, i₁, i₂, e'⟩ := W.presheaf.germ_eq w hw₂ hw₂ _ _ e
      have hO₂ : O ≤ O₁ ⊓ V.1 := i₁.le
      obtain rfl : i₁ = homOfLE hO₂ := Subsingleton.elim _ _
      obtain rfl : i₂ = homOfLE hO₂ := Subsingleton.elim _ _
      have hOV : O ≤ V.1 := hO₂.trans inf_le_right
      have hOO₁ : O ≤ O₁ := hO₂.trans inf_le_left
      have e'' : (W.presheaf.map (homOfLE hOO₁).op).hom c₁ *
          (W.presheaf.map (homOfLE hOV).op).hom a = (W.presheaf.map (homOfLE hOV).op).hom x := by
        have e3 := e'
        change (W.presheaf.map (homOfLE hO₂).op).hom _ = (W.presheaf.map (homOfLE hO₂).op).hom _ at e3
        rwa [map_mul, res_res_aux _ _ hOO₁, res_res_aux _ _ hOV, res_res_aux _ _ hOV] at e3
      refine ⟨O, hwO, hOV, fun y hy => ?_⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine ⟨(W.presheaf.map (homOfLE hOO₁).op).hom c₁ * (W.presheaf.map (homOfLE hOV).op).hom r, ?_⟩
      rw [smul_eq_mul, map_mul (W.presheaf.map (homOfLE hOV).op).hom r x, ← e'']
      ring
    | sup N₁ N₂ _ _ ih₁ ih₂ =>
      intro hle
      obtain ⟨O₁, hw₁, hO₁, h₁⟩ := ih₁ (le_sup_left.trans hle)
      obtain ⟨O₂, hw₂, hO₂, h₂⟩ := ih₂ (le_sup_right.trans hle)
      have hOV : O₁ ⊓ O₂ ≤ V.1 := inf_le_left.trans hO₁
      refine ⟨O₁ ⊓ O₂, ⟨hw₁, hw₂⟩, hOV, fun y hy => ?_⟩
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨c₁, hc₁⟩ := h₁ y₁ hy₁
      obtain ⟨c₂, hc₂⟩ := h₂ y₂ hy₂
      refine ⟨(W.presheaf.map (homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁)).op).hom c₁ +
        (W.presheaf.map (homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂)).op).hom c₂, ?_⟩
      rw [add_mul, map_add]
      congr 1
      · rw [← res_res_aux inf_le_left hO₁ hOV, ← res_res_aux inf_le_left hO₁ hOV y₁, ← map_mul, hc₁]
      · rw [← res_res_aux inf_le_right hO₂ hOV, ← res_res_aux inf_le_right hO₂ hOV y₂, ← map_mul, hc₂]
  have : IsNoetherianRing Γ(W, V.1) := IsLocallyNoetherian.component_noetherian V
  have hfg : (J.ideal V).FG := IsNoetherian.noetherian _
  obtain ⟨O, hwO, hOV, hO⟩ := hN _ hfg le_rfl
  obtain ⟨f, hfO, hwf⟩ := V.2.exists_basicOpen_le ⟨w, hwO⟩ hw
  have hUV : W.affineBasicOpen f ≤ V := W.affineBasicOpen_le f
  have hUV' : (W.affineBasicOpen f).1 ≤ V.1 := hUV
  have hUO : (W.affineBasicOpen f).1 ≤ O := hfO
  refine ⟨W.affineBasicOpen f, hwf, (W.presheaf.map (homOfLE hUV').op).hom a, ?_, ?_⟩
  · rw [← J.map_ideal' (homOfLE hUV').op]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨c, hc⟩ := hO x hx
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      refine ⟨(W.presheaf.map (homOfLE hUO).op).hom c, ?_⟩
      rw [← res_res_aux hUO hOV hUV', ← res_res_aux hUO hOV hUV' x, ← map_mul, hc]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ ha
  · rw [germ_res_aux hUV' w hwf hw a]
    exact hag

end Desingularization.LogResolution.RegularSystemMonomials
