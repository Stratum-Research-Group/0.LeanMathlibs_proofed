import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.StatementFive
import Together.Embedded.ELeaves
import Together.Embedded.FinalParts.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.BlowupMulCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.IdealSheafSpanSingleton

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.Division

open Desingularization

theorem colon_map_of_isLocalization {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] (K L : Ideal R) (hL : L.FG) :
    (K.colon (L : Set R)).map (algebraMap R A) =
      (K.map (algebraMap R A)).colon ((L.map (algebraMap R A) : Ideal A) : Set A) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Submodule.mem_colon]
    intro s hs
    have h1 : Ideal.span {r} * L ≤ K := by
      rw [Ideal.span_singleton_mul_le_iff]
      intro z hz
      exact (Submodule.mem_colon.mp hr) z hz
    have h2 : algebraMap R A r * s ∈ Ideal.span {algebraMap R A r} * L.map (algebraMap R A) :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hs
    have h5 : Ideal.span {algebraMap R A r} = (Ideal.span {r}).map (algebraMap R A) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [h5, ← Ideal.map_mul] at h2
    exact Ideal.map_mono h1 h2
  · intro z hz
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    dsimp only at hz ⊢
    obtain ⟨t, rfl⟩ := hL
    have key : ∀ l ∈ t, ∃ m ∈ M, m * r * l ∈ K := by
      intro l hl
      have hl' : algebraMap R A l ∈ (Ideal.span (t : Set R)).map (algebraMap R A) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span hl)
      have h3 := (Submodule.mem_colon.mp hz) _ hl'
      have h4 : algebraMap R A (r * l) ∈ K.map (algebraMap R A) := by
        have : algebraMap R A (r * l) =
            algebraMap R A (s : R) * (IsLocalization.mk' A r s • algebraMap R A l) := by
          rw [smul_eq_mul, ← mul_assoc, mul_comm (algebraMap R A (s : R)), IsLocalization.mk'_spec,
            map_mul]
        rw [this]
        exact Ideal.mul_mem_left _ _ h3
      obtain ⟨⟨k, c⟩, hk⟩ := (IsLocalization.mem_map_algebraMap_iff M A).mp h4
      obtain ⟨d, hd⟩ := (IsLocalization.eq_iff_exists M A).mp ((map_mul (algebraMap R A) _ _).trans hk)
      refine ⟨(d : R) * c, Submonoid.mul_mem _ d.2 c.2, ?_⟩
      have : ((d : R) * c) * r * l = (d : R) * k.1 := by
        rw [← hd]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ k.2
    choose! m hmM hm using key
    set μ : R := ∏ l ∈ t, m l with hμ
    have hμM : μ ∈ M := Submonoid.prod_mem _ hmM
    have hcol : μ * r ∈ K.colon ((Ideal.span (t : Set R) : Ideal R) : Set R) := by
      rw [Ideal.colon_span, Submodule.mem_colon]
      intro l hl
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m hl
      have : (μ * r) • l = c * (m l * r * l) := by
        rw [smul_eq_mul, hμ, hc]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (hm l hl)
    have heq : IsLocalization.mk' A r s =
        algebraMap R A (μ * r) * IsLocalization.mk' A (1 : R) (⟨μ, hμM⟩ * s) := by
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_eq_iff_eq]
      simp only [Submonoid.coe_mul]
      ring_nf
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hcol)

noncomputable def idealSheafColon {X : Scheme.{u}} [IsLocallyNoetherian X] (K L : X.IdealSheafData) :
    X.IdealSheafData where
  ideal U := (K.ideal U).colon (L.ideal U : Set Γ(X, U))
  map_ideal_basicOpen U f := by
    let _ : Algebra Γ(X, U) Γ(X, X.basicOpen f) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_of_eq_basicOpen _ _ rfl
    have := IsLocallyNoetherian.component_noetherian U
    have h := colon_map_of_isLocalization (A := Γ(X, X.basicOpen f)) (.powers f) (K.ideal U)
      (L.ideal U) (IsNoetherian.noetherian _)
    refine h.trans ?_
    rw [← K.map_ideal_basicOpen, ← L.map_ideal_basicOpen]
    rfl

theorem idealSheafColon_ideal {X : Scheme.{u}} [IsLocallyNoetherian X] (K L : X.IdealSheafData)
    (U : X.affineOpens) :
    (idealSheafColon K L).ideal U = (K.ideal U).colon (L.ideal U : Set Γ(X, U)) := rfl

theorem mul_idealSheafColon_of_le {X : Scheme.{u}} [IsLocallyNoetherian X] (K L : X.IdealSheafData)
    (hL : Desingularization.IsEffectiveCartier L) (hKL : K ≤ L) : L * idealSheafColon K L = K := by
  choose U f hxU _ hU using hL
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ fun x => ?_
  · exact eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hxU y⟩
  · change L.ideal (U x) * (K.ideal (U x)).colon (L.ideal (U x) : Set Γ(X, (U x).1)) = K.ideal (U x)
    rw [hU x]
    apply le_antisymm
    · rw [Ideal.span_singleton_mul_le_iff]
      intro a ha
      rw [Ideal.mem_colon_span_singleton] at ha
      rw [mul_comm]
      exact ha
    · intro r hr
      have hr' : r ∈ Ideal.span {f x} := by
        rw [← hU x]
        exact hKL (U x) hr
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr'
      rw [mul_comm a]
      refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
      rw [Ideal.mem_colon_span_singleton]
      exact hr

theorem exists_pow_mul_le_of_forall_pow_mem_colon {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S K L : Ideal R) (h : ∀ s ∈ S, ∃ n : ℕ, s ^ n ∈ L.colon (K : Set R)) :
    ∃ N : ℕ, S ^ N * K ≤ L := by
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := S) (J := L.colon (K : Set R))
    (fun s hs => h s hs) (IsNoetherian.noetherian S)
  refine ⟨N, ?_⟩
  rw [Ideal.mul_le]
  intro r hr k hk
  exact (Submodule.mem_colon.mp (hN hr)) k hk

theorem exists_pow_mem_colon_of_map_le {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (s : R)
    [IsLocalization.Away s A] (K L : Ideal R) (hK : K.FG)
    (hle : K.map (algebraMap R A) ≤ L.map (algebraMap R A)) :
    ∃ n : ℕ, s ^ n ∈ L.colon (K : Set R) := by
  have htop : (L.colon (K : Set R)).map (algebraMap R A) = ⊤ := by
    rw [colon_map_of_isLocalization (.powers s) L K hK, eq_top_iff]
    intro _ _
    rw [Submodule.mem_colon]
    intro k hk
    exact Ideal.mul_mem_left _ _ (hle hk)
  have h1 : (1 : A) ∈ (L.colon (K : Set R)).map (algebraMap R A) := by rw [htop]; trivial
  obtain ⟨⟨x, c⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (.powers s) A).mp h1
  rw [one_mul] at hx
  obtain ⟨d, hd⟩ := (IsLocalization.eq_iff_exists (.powers s) A).mp hx
  obtain ⟨a, ha⟩ := d.2
  obtain ⟨b, hb⟩ := c.2
  simp only at ha hb hd
  refine ⟨a + b, ?_⟩
  have : s ^ (a + b) = (d : R) * x.1 := by
    rw [pow_add, ha, hb, hd]
  rw [this]
  exact Ideal.mul_mem_left _ _ x.2

theorem exists_pow_mul_le_of_le_off_support {X : Scheme.{u}} [IsNoetherian X] (S K L : X.IdealSheafData)
    (h : ∀ U : X.affineOpens, Disjoint (U.1 : Set X) (S.support : Set X) → K.ideal U ≤ L.ideal U) :
    ∃ N : ℕ, S ^ N * K ≤ L := by
  have hloc : ∀ U : X.affineOpens, ∃ N : ℕ, S.ideal U ^ N * K.ideal U ≤ L.ideal U := by
    intro U
    have := IsLocallyNoetherian.component_noetherian U
    apply exists_pow_mul_le_of_forall_pow_mem_colon
    intro s hs
    let _ : Algebra Γ(X, U) Γ(X, X.basicOpen s) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
    have : IsLocalization.Away s Γ(X, X.basicOpen s) := U.2.isLocalization_of_eq_basicOpen _ _ rfl
    apply exists_pow_mem_colon_of_map_le (A := Γ(X, X.basicOpen s)) s _ _ (IsNoetherian.noetherian _)
    have hdisj : Disjoint ((X.affineBasicOpen s).1 : Set X) (S.support : Set X) := by
      rw [Set.disjoint_left]
      intro x hx hxS
      have hxU : x ∈ U.1 := X.basicOpen_le s hx
      have hxS' : x ∈ S.support := hxS
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hxS'
      exact hxS' s hs hx
    have h2 := h _ hdisj
    rw [← K.map_ideal_basicOpen, ← L.map_ideal_basicOpen] at h2
    exact h2
  choose N hN using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U.1 : Set X))
    (fun U => U.1.isOpen) (by
      intro x _
      have hx : x ∈ (⨆ U : X.affineOpens, U.1) := by rw [iSup_affineOpens_eq_top]; trivial
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)
  refine ⟨t.sup N, ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (fun i : t => (i : X.affineOpens)) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩
  · intro i
    change S.ideal i.1 ^ t.sup N * K.ideal i.1 ≤ L.ideal i.1
    refine le_trans (Ideal.mul_mono_left (Ideal.pow_le_pow_right (Finset.le_sup i.2))) (hN i.1)

theorem support_idealSheafColon_subset {X : Scheme.{u}} [IsLocallyNoetherian X] (S K L : X.IdealSheafData)
    (N : ℕ) (h : ∀ U : X.affineOpens, Disjoint (U.1 : Set X) (S.support : Set X) → L.ideal U ≤ K.ideal U) :
    ((idealSheafColon (S ^ N * K) L).support : Set X) ⊆ S.support := by
  intro x hx
  by_contra hxS
  have hxtop : x ∈ (⨆ U : X.affineOpens, U.1) := by rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp hxtop
  have hxS' : ¬ x ∈ S.support := hxS
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hxS'
  push Not at hxS'
  obtain ⟨s, hs, hxs⟩ := hxS'
  have := IsLocallyNoetherian.component_noetherian U
  let _ : Algebra Γ(X, U) Γ(X, X.basicOpen s) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have : IsLocalization.Away s Γ(X, X.basicOpen s) := U.2.isLocalization_of_eq_basicOpen _ _ rfl
  have hdisj : Disjoint ((X.affineBasicOpen s).1 : Set X) (S.support : Set X) := by
    rw [Set.disjoint_left]
    intro y hy hyS
    have hyU : y ∈ U.1 := X.basicOpen_le s hy
    have hyS' : y ∈ S.support := hyS
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU, Scheme.mem_zeroLocus_iff] at hyS'
    exact hyS' s hs hy
  have h2 := h _ hdisj
  rw [← K.map_ideal_basicOpen, ← L.map_ideal_basicOpen] at h2
  obtain ⟨n, hn⟩ := exists_pow_mem_colon_of_map_le (A := Γ(X, X.basicOpen s)) s (L.ideal U) (K.ideal U)
    (IsNoetherian.noetherian _) h2
  have hf : s ^ (N + n + 1) ∈ (idealSheafColon (S ^ N * K) L).ideal U := by
    rw [idealSheafColon_ideal, Submodule.mem_colon]
    intro l hl
    have hl' : s ^ n * l ∈ K.ideal U := (Submodule.mem_colon.mp hn) l hl
    have : s ^ (N + n + 1) • l = s ^ N * (s * (s ^ n * l)) := by rw [smul_eq_mul]; ring
    rw [this]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hs N) (Ideal.mul_mem_left _ _ hl')
  have hx' : x ∈ (idealSheafColon (S ^ N * K) L).support := hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hx'
  exact hx' _ hf (by rw [Scheme.basicOpen_pow _ _ (Nat.succ_pos _)]; exact hxs)

theorem exists_division_of_eq_off_support {X : Scheme.{u}} [IsNoetherian X] (S K L : X.IdealSheafData)
    (hL : Desingularization.IsEffectiveCartier L)
    (h : ∀ U : X.affineOpens, Disjoint (U.1 : Set X) (S.support : Set X) → K.ideal U = L.ideal U) :
    ∃ N : ℕ, L * idealSheafColon (S ^ N * K) L = S ^ N * K ∧
      ((idealSheafColon (S ^ N * K) L).support : Set X) ⊆ S.support := by
  obtain ⟨N, hN⟩ := exists_pow_mul_le_of_le_off_support S K L (fun U hU => (h U hU).le)
  refine ⟨N, mul_idealSheafColon_of_le _ _ hL hN, ?_⟩
  have hKL : ∀ U : X.affineOpens, Disjoint (U.1 : Set X) (S.support : Set X) → L.ideal U ≤ K.ideal U :=
    fun U hU => (h U hU).ge
  exact support_idealSheafColon_subset S K L N hKL

def BlowupMulOfComapCartier : Prop :=
  ∀ (Y W : Scheme.{u}) (b : W ⟶ Y) (J E : Y.IdealSheafData), IsBlowup b J →
    IsEffectiveCartier (E.comap b) → IsBlowup b (E * J)

def BlowupOfBlowupMulCartier : Prop :=
  ∀ (Y W : Scheme.{u}) [IsLocallyNoetherian Y] (ρ : W ⟶ Y) (l a : Y.IdealSheafData), IsEffectiveCartier l →
    IsBlowup ρ (l * a) → IsBlowup ρ a

theorem isBlowup_pow_mul_of_comap_cartier (hMul : BlowupMulOfComapCartier.{u}) {Y W : Scheme.{u}}
    (b : W ⟶ Y) (J S : Y.IdealSheafData) (hb : IsBlowup b J) (hS : IsEffectiveCartier (S.comap b)) :
    ∀ k : ℕ, IsBlowup b (S ^ k * J)
  | 0 => by rw [pow_zero, one_mul]; exact hb
  | k + 1 => by
    rw [pow_succ', mul_assoc]
    exact hMul Y W b _ S (isBlowup_pow_mul_of_comap_cartier hMul b J S hb hS k) hS

theorem isBlowup_of_mul_eq_pow_mul (hMul : BlowupMulOfComapCartier.{u})
    (hDiv : BlowupOfBlowupMulCartier.{u}) {Y W : Scheme.{u}} [IsLocallyNoetherian Y] (ρ : W ⟶ Y)
    (J S L J' : Y.IdealSheafData) (k : ℕ) (hρ : IsBlowup ρ J) (hS : IsEffectiveCartier (S.comap ρ))
    (hL : IsEffectiveCartier L) (hEq : L * J' = S ^ k * J) : IsBlowup ρ J' := by
  have h := isBlowup_pow_mul_of_comap_cartier hMul ρ J S hρ hS k
  rw [← hEq] at h
  exact hDiv Y W ρ L J' hL h

end Together.Embedded.Division

namespace Together.Embedded

open Desingularization Division

theorem colonByInvertible : ColonByInvertible.{u} := by
  intro Y _ K L hL hKL
  exact ⟨idealSheafColon K L, fun U => rfl, mul_idealSheafColon_of_le K L hL hKL⟩

end Together.Embedded

namespace Together.Embedded.Exponent

open Desingularization

theorem idealAt_le_maximalIdeal {X : Scheme.{u}} {I : X.IdealSheafData} {x : X} (hx : x ∈ I.support) :
    idealAt I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  unfold idealAt
  refine iSup₂_le fun U hxU => ?_
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hx
  exact hx f hf ((X.mem_basicOpen f x hxU).mpr hu)

theorem germ_stalkSpecializes_apply' {X : Scheme.{u}} {U : X.Opens} {x y : X} (hy : y ∈ U) (h : x ⤳ y)
    (f : Γ(X, U)) :
    (X.presheaf.stalkSpecializes h).hom (X.presheaf.germ U y hy f) =
      X.presheaf.germ U x (h.mem_open U.isOpen hy) f := by
  have := congrArg (fun φ => φ.hom f) (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hy h)
  exact this

theorem idealAt_eq_map_stalkSpecializes {X : Scheme.{u}} (I : X.IdealSheafData) {x y : X} (h : x ⤳ y) :
    idealAt I x = (idealAt I y).map (X.presheaf.stalkSpecializes h).hom := by
  apply le_antisymm
  · unfold idealAt
    refine iSup₂_le fun U hxU => ?_
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap]
    have hytop : y ∈ (⨆ V : X.affineOpens, V.1) := by rw [iSup_affineOpens_eq_top]; trivial
    obtain ⟨U', hyU'⟩ := TopologicalSpace.Opens.mem_iSup.mp hytop
    have hxU' : x ∈ U'.1 := h.mem_open U'.1.isOpen hyU'
    obtain ⟨f', g', hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 U'.2 x ⟨hxU, hxU'⟩

    have hVU : X.basicOpen g' ≤ U.1 := hfg ▸ X.basicOpen_le f'
    have hxV : x ∈ X.basicOpen g' := hfg ▸ hxf
    have hres : X.presheaf.map (homOfLE hVU).op f ∈ I.ideal (X.affineBasicOpen g') :=
      I.ideal_le_comap_ideal (U := X.affineBasicOpen g') (V := U) hVU hf
    rw [← I.map_ideal_basicOpen] at hres
    let _ : Algebra Γ(X, U'.1) Γ(X, X.basicOpen g') :=
      (X.presheaf.map (homOfLE (X.basicOpen_le g')).op).hom.toAlgebra
    have : IsLocalization.Away g' Γ(X, X.basicOpen g') := U'.2.isLocalization_of_eq_basicOpen _ _ rfl
    obtain ⟨⟨i, c⟩, hic⟩ := (IsLocalization.mem_map_algebraMap_iff (.powers g') Γ(X, X.basicOpen g')).mp hres

    have hgerm := congrArg (X.presheaf.germ (X.basicOpen g') x hxV).hom hic
    simp only [map_mul, RingHom.algebraMap_toAlgebra] at hgerm
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      TopCat.Presheaf.germ_res, TopCat.Presheaf.germ_res] at hgerm
    have hunit : IsUnit (X.presheaf.germ U'.1 x hxU' (c : Γ(X, U'.1))) := by
      obtain ⟨m, hm⟩ := c.2
      rw [← hm, map_pow]
      exact ((X.mem_basicOpen g' x hxU').mp hxV).pow m
    have hi : X.presheaf.germ U'.1 x hxU' i ∈ (idealAt I y).map (X.presheaf.stalkSpecializes h).hom := by
      rw [← germ_stalkSpecializes_apply' hyU' h]
      refine Ideal.mem_map_of_mem _ ?_
      exact Ideal.mem_iSup_of_mem U' (Ideal.mem_iSup_of_mem hyU' (Ideal.mem_map_of_mem _ i.2))
    have : X.presheaf.germ U.1 x hxU f =
        X.presheaf.germ U'.1 x hxU' i * hunit.unit⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec]
      exact hgerm
    rw [this]
    exact Ideal.mul_mem_right _ _ hi
  · rw [Ideal.map_le_iff_le_comap]
    unfold idealAt
    refine iSup₂_le fun U hyU => ?_
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, Ideal.mem_comap, germ_stalkSpecializes_apply' hyU h]
    exact Ideal.mem_iSup_of_mem U (Ideal.mem_iSup_of_mem (h.mem_open U.1.isOpen hyU)
      (Ideal.mem_map_of_mem _ hf))

theorem exists_affineOpen_mem {X : Scheme.{u}} (y : X) : ∃ U : X.affineOpens, y ∈ U.1 := by
  have hytop : y ∈ (⨆ V : X.affineOpens, V.1) := by rw [iSup_affineOpens_eq_top]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hytop

theorem exists_mul_eq_of_specializes {X : Scheme.{u}} {x y : X} (h : x ⤳ y) (w : X.presheaf.stalk x) :
    ∃ a t : X.presheaf.stalk y, IsUnit ((X.presheaf.stalkSpecializes h).hom t) ∧
      w * (X.presheaf.stalkSpecializes h).hom t = (X.presheaf.stalkSpecializes h).hom a := by
  obtain ⟨U, hyU⟩ := exists_affineOpen_mem y
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hyU
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl w
  refine ⟨X.presheaf.germ U.1 y hyU a, X.presheaf.germ U.1 y hyU t, ?_, ?_⟩
  · rw [germ_stalkSpecializes_apply']
    exact IsLocalization.map_units (M := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
      (X.presheaf.stalk x) t
  · rw [germ_stalkSpecializes_apply', germ_stalkSpecializes_apply']
    exact IsLocalization.mk'_spec (X.presheaf.stalk x) a t

theorem exists_mul_eq_zero_of_specializes {X : Scheme.{u}} {x y : X} (h : x ⤳ y) (z : X.presheaf.stalk y)
    (hz : (X.presheaf.stalkSpecializes h).hom z = 0) :
    ∃ s : X.presheaf.stalk y, IsUnit ((X.presheaf.stalkSpecializes h).hom s) ∧ s * z = 0 := by
  obtain ⟨U, hyU⟩ := exists_affineOpen_mem y
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hyU
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyU⟩
  have hy : IsLocalization.AtPrime (X.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨y, hyU⟩
  have hx : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨⟨b, r⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl z
  have h1 := IsLocalization.mk'_spec (X.presheaf.stalk y) b r
  have hr : IsUnit (X.presheaf.germ U.1 y hyU (r : Γ(X, U.1))) :=
    IsLocalization.map_units (M := (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl)
      (X.presheaf.stalk y) r
  have h2 : X.presheaf.germ U.1 x hxU b = 0 := by
    have := congrArg (X.presheaf.stalkSpecializes h).hom h1
    rw [map_mul, hz, zero_mul] at this
    change 0 = (X.presheaf.stalkSpecializes h).hom (X.presheaf.germ U.1 y hyU b) at this
    rw [germ_stalkSpecializes_apply'] at this
    exact this.symm
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) b).mp h2
  refine ⟨X.presheaf.germ U.1 y hyU c * X.presheaf.germ U.1 y hyU r, ?_, ?_⟩
  · rw [map_mul, germ_stalkSpecializes_apply']
    refine IsUnit.mul ?_ (hr.map _)
    exact IsLocalization.map_units (M := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
      (X.presheaf.stalk x) c
  · have h3 : X.presheaf.germ U.1 y hyU (c : Γ(X, U.1)) * X.presheaf.germ U.1 y hyU b = 0 := by
      rw [← map_mul, hc, map_zero]
    change X.presheaf.germ U.1 y hyU c * X.presheaf.germ U.1 y hyU r *
      IsLocalization.mk' (X.presheaf.stalk y) b r = 0
    rw [mul_assoc, mul_comm (X.presheaf.germ U.1 y hyU r)]
    change X.presheaf.germ U.1 y hyU c * (IsLocalization.mk' (X.presheaf.stalk y) b r *
      algebraMap Γ(X, U.1) (X.presheaf.stalk y) r) = 0
    rw [h1]
    exact h3

theorem pow_dvd_of_pow_dvd_mul {R : Type*} [CommRing R] {d s g : R} (hd : Prime d)
    (hnzd : d ∈ nonZeroDivisors R) (hs : ¬ d ∣ s) : ∀ k : ℕ, d ^ k ∣ s * g → d ^ k ∣ g
  | 0, _ => by simp
  | k + 1, h => by
    have h' : d ^ k ∣ s * g := dvd_trans (pow_dvd_pow d (Nat.le_succ k)) h
    obtain ⟨m, rfl⟩ := pow_dvd_of_pow_dvd_mul hd hnzd hs k h'
    obtain ⟨q, hq⟩ := h
    have hk : d ^ k ∈ nonZeroDivisors R := pow_mem hnzd k
    have h2 : s * m = d * q :=
      (mul_cancel_left_mem_nonZeroDivisors hk).mp (by linear_combination hq)
    have h3 : d ∣ m := (hd.dvd_or_dvd ⟨q, h2⟩).resolve_left hs
    obtain ⟨m', rfl⟩ := h3
    exact ⟨m', by ring⟩

theorem exists_pow_dvd_not_dvd {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d g : R}
    (hd : d ∈ IsLocalRing.maximalIdeal R) (hg : g ≠ 0) : ∃ n : ℕ, d ^ n ∣ g ∧ ¬ d ^ (n + 1) ∣ g := by
  by_contra H
  push Not at H
  have hall : ∀ n : ℕ, d ^ n ∣ g := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact H n ih
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  apply hg
  have : g ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := by
    refine Ideal.mem_iInf.mpr fun n => ?_
    obtain ⟨c, hc⟩ := hall n
    rw [hc]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hd n)
  rw [hbot] at this
  exact this

theorem pow_dvd_iff_of_span_eq {R : Type*} [CommRing R] {a a' b b' : R}
    (ha : Ideal.span {a} = Ideal.span {a'}) (hb : Ideal.span {b} = Ideal.span {b'}) (k : ℕ) :
    a ^ k ∣ b ↔ a' ^ k ∣ b' := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow,
    ← Ideal.span_singleton_pow, ha, ← Ideal.span_singleton_le_iff_mem, ← Ideal.span_singleton_le_iff_mem, hb]

theorem idealAt_vanishingIdeal_eq_comap {X : Scheme.{u}} (D : Closeds X) {ξ y : X}
    (hgen : IsGenericPoint ξ (D : Set X)) (hyD : y ∈ (D : Set X)) :
    idealAt (Scheme.IdealSheafData.vanishingIdeal D) y =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk ξ)).comap
        (X.presheaf.stalkSpecializes (hgen.specializes hyD)).hom := by
  apply le_antisymm
  · rw [← Ideal.map_le_iff_le_comap, ← idealAt_eq_map_stalkSpecializes]
    apply idealAt_le_maximalIdeal
    exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mpr le_rfl hgen.mem
  · intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    obtain ⟨U, hyU⟩ := exists_affineOpen_mem y
    have hξU : ξ ∈ U.1 := (hgen.specializes hyD).mem_open U.1.isOpen hyU
    let _ : Algebra Γ(X, U.1) (X.presheaf.stalk y) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyU⟩
    have : IsLocalization.AtPrime (X.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      U.2.isLocalization_stalk ⟨y, hyU⟩
    obtain ⟨⟨a, t⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl x
    dsimp only at hx ⊢
    have h1 := IsLocalization.mk'_spec (X.presheaf.stalk y) a t
    have ht : IsUnit (X.presheaf.germ U.1 y hyU (t : Γ(X, U.1))) :=
      IsLocalization.map_units (M := (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl)
        (X.presheaf.stalk y) t
    have hamem : a ∈ (Scheme.IdealSheafData.vanishingIdeal D).ideal U := by
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
      intro q hq
      by_contra haq
      have hqb : q ∈ PrimeSpectrum.basicOpen a := haq
      rw [← U.2.fromSpec_preimage_basicOpen] at hqb
      have hξa : ξ ∈ X.basicOpen a :=
        (hgen.specializes hq).mem_open (X.basicOpen a).isOpen hqb
      apply hx
      have hgu : IsUnit (X.presheaf.germ U.1 ξ hξU a) := (X.mem_basicOpen a ξ hξU).mp hξa
      have h2 := congrArg (X.presheaf.stalkSpecializes (hgen.specializes hyD)).hom h1
      rw [map_mul] at h2
      change _ * (X.presheaf.stalkSpecializes (hgen.specializes hyD)).hom (X.presheaf.germ U.1 y hyU t) =
        (X.presheaf.stalkSpecializes (hgen.specializes hyD)).hom (X.presheaf.germ U.1 y hyU a) at h2
      rw [germ_stalkSpecializes_apply', germ_stalkSpecializes_apply'] at h2
      rw [← h2] at hgu
      exact isUnit_of_mul_isUnit_left hgu
    have hga : X.presheaf.germ U.1 y hyU a ∈ idealAt (Scheme.IdealSheafData.vanishingIdeal D) y :=
      Ideal.mem_iSup_of_mem U (Ideal.mem_iSup_of_mem hyU (Ideal.mem_map_of_mem _ hamem))
    have : IsLocalization.mk' (X.presheaf.stalk y) a t = X.presheaf.germ U.1 y hyU a * ↑ht.unit⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec]
      exact h1
    rw [this]
    exact Ideal.mul_mem_right _ _ hga

theorem constantExponent : ConstantExponentAlongDivisor.{u} := by
  intro Y _ C D J hirr hDC hD hJ
  have hgen : IsGenericPoint hirr.genericPoint (D : Set Y) := hirr.isGenericPoint_genericPoint D.2
  set ξ := hirr.genericPoint with hξdef
  have hξD : ξ ∈ (D : Set Y) := hgen.mem
  have hξC : ξ ∉ (C : Set Y) := by
    intro hξ
    apply hDC
    rw [← hgen.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hξ) C.2
  obtain ⟨-, dξ, hdξ, hdξeq⟩ := hD ξ hξD hξC
  obtain ⟨gξ, hgξ, hgξeq⟩ := hJ ξ hξC
  have hsuppξ : ξ ∈ (Scheme.IdealSheafData.vanishingIdeal D).support := by
    exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mpr le_rfl hξD
  have hdmax : dξ ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk ξ) :=
    idealAt_le_maximalIdeal hsuppξ (by rw [hdξeq]; exact Ideal.mem_span_singleton_self _)
  have hg0 : gξ ≠ 0 := nonZeroDivisors.ne_zero hgξ
  obtain ⟨n, hn1, hn2⟩ := exists_pow_dvd_not_dvd hdmax hg0
  refine ⟨n, fun y hyD hyC d g hd hg => ?_⟩
  have hsp : ξ ⤳ y := hgen.specializes hyD
  have hdspan : Ideal.span {(Y.presheaf.stalkSpecializes hsp).hom d} = Ideal.span {dξ} := by
    rw [← hdξeq, idealAt_eq_map_stalkSpecializes _ hsp, hd, Ideal.map_span, Set.image_singleton]
  have hgspan : Ideal.span {(Y.presheaf.stalkSpecializes hsp).hom g} = Ideal.span {gξ} := by
    rw [← hgξeq, idealAt_eq_map_stalkSpecializes _ hsp, hg, Ideal.map_span, Set.image_singleton]
  obtain ⟨-, f, hf, hfeq⟩ := hD y hyD hyC
  have hdnzd : d ∈ nonZeroDivisors (Y.presheaf.stalk y) := by
    have hfd : f ∈ Ideal.span {d} := by rw [← hd, hfeq]; exact Ideal.mem_span_singleton_self f
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hfd
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply (mem_nonZeroDivisors_iff_right.mp hf) x
    rw [← hc, ← mul_assoc, mul_comm x c, mul_assoc, hx, mul_zero]
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hdnzd
  have hprime : Prime d := by
    rw [← Ideal.span_singleton_prime hd0, ← hd, idealAt_vanishingIdeal_eq_comap D hgen hyD]
    exact Ideal.comap_isPrime _ _
  have hunit : ∀ s, IsUnit ((Y.presheaf.stalkSpecializes hsp).hom s) → ¬ d ∣ s := by
    intro s hs hds
    have hs' : s ∈ idealAt (Scheme.IdealSheafData.vanishingIdeal D) y := by
      rw [hd]; exact Ideal.mem_span_singleton.mpr hds
    rw [idealAt_vanishingIdeal_eq_comap D hgen hyD, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff] at hs'
    exact hs' hs
  have key : ∀ k : ℕ, d ^ k ∣ g ↔ dξ ^ k ∣ gξ := by
    intro k
    rw [← pow_dvd_iff_of_span_eq hdspan hgspan k]
    constructor
    · intro h
      rw [← map_pow]
      exact map_dvd _ h
    · intro h
      obtain ⟨w, hw⟩ := h
      obtain ⟨a, t, ht, hat⟩ := exists_mul_eq_of_specializes hsp w
      have hz : (Y.presheaf.stalkSpecializes hsp).hom (g * t - d ^ k * a) = 0 := by
        rw [map_sub, map_mul, map_mul, map_pow, hw, ← hat]
        ring
      obtain ⟨s, hs, hsz⟩ := exists_mul_eq_zero_of_specializes hsp _ hz
      have hdiv : d ^ k ∣ (s * t) * g := ⟨s * a, by linear_combination hsz⟩
      exact pow_dvd_of_pow_dvd_mul hprime hdnzd (hunit _ (by rw [map_mul]; exact hs.mul ht)) k hdiv
  exact ⟨(key n).mpr hn1, fun h => hn2 ((key (n + 1)).mp h)⟩

end Together.Embedded.Exponent

namespace Together.Embedded

theorem constantExponentAlongDivisor : ConstantExponentAlongDivisor.{u} := Exponent.constantExponent

end Together.Embedded

namespace Together.Embedded.Division

open Desingularization

theorem blowupMulOfComapCartier : BlowupMulOfComapCartier.{u} := fun _ _ _ _ _ h hE =>
  Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution.isBlowupAlongIdealSheaf_mul h hE

theorem blowupOfBlowupMulCartier : BlowupOfBlowupMulCartier.{u} := fun Y W _ ρ l a hl h =>
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isBlowup_of_isBlowup_mul_cartier
    Y W ρ l a hl h

theorem isRegularLocalRing_of_rsop {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}
    {x : Fin n → R} (hx : IsRegularSystemOfParameters R n x) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hx.2, ← hx.1]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range x)
  have h2 : (Set.range x).ncard ≤ n := by
    calc (Set.range x).ncard ≤ (Set.univ : Set (Fin n)).ncard := by
          rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
      _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact_mod_cast h1.trans h2

theorem isStrictNormalCrossingsAt_of_goodAt {M : Scheme.{u}} [IsLocallyNoetherian M] {E X : Closeds M} {x : M}
    (h : GoodAt E X x) : IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal E) x := by
  obtain ⟨U, hx, n, f, S, T, -, hrsop, hE, -⟩ := h
  exact ⟨isRegularLocalRing_of_rsop hrsop, U, hx, n, f, S, hrsop, hE⟩

theorem support_vanishingIdeal {Y : Scheme.{u}} (Z : Closeds Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by
  ext1; simp

end Together.Embedded.Division

namespace Together.Embedded

open Desingularization Division

theorem secondStrictCallWithDivision_of_parts (hA : CartierComapOfBlowupRegular.{u})
    (hC : ThirdStageCallHypotheses.{u}) (hD : SecondCallCartierOffZ.{u}) :
    SecondStrictCallWithDivision.{u} := by
  intro hSLR hBE hBC hBP M E X Z hset M₁ M₂ M₃ a₁ p₁ a₂ p₂ a₃ p₃ h3
  obtain ⟨hN, hQE, hRed, hSing, hInt, hFF⟩ := hC hSLR hBE hBC hBP M E X Z hset M₁ M₂ M₃ a₁ p₁ a₂ p₂ a₃ p₃ h3
  obtain ⟨J₄, W, p₄, hslr⟩ := hSLR M₃ hQE hRed (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E)) hSing hInt hFF
  obtain ⟨L, hL, hJL⟩ := hD hSLR hBE hBC hBP M E X Z hset M₁ M₂ M₃ a₁ p₁ a₂ p₂ a₃ p₃ h3 W p₄ J₄ hslr
  have hcart3 := h3.2.2.2.2.2.2.2.1
  have hgood3 := h3.2.2.2.2.2.2.2.2
  have hSsupp : (((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₃ ≫ p₂ ≫ p₁)).support : Set M₃) =
      (p₃ ≫ p₂ ≫ p₁).base ⁻¹' (Z : Set M) := by
    rw [Scheme.IdealSheafData.support_comap, support_vanishingIdeal]
    rfl
  obtain ⟨N, hmul, hsupp'⟩ := exists_division_of_eq_off_support
    ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₃ ≫ p₂ ≫ p₁)) J₄ L hL
    (fun U hU => hJL U (by rwa [hSsupp] at hU))
  have hSc := hA M₃ W ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₃ ≫ p₂ ≫ p₁)) J₄ p₄ hcart3
    hslr.2.1 hslr.2.2.2.1
  have hb' := isBlowup_of_mul_eq_pow_mul blowupMulOfComapCartier blowupOfBlowupMulCartier p₄ J₄ _ L _ N
    hslr.2.1 hSc hL hmul
  refine ⟨W, p₄, J₄, _, hslr, hb', ?_, ?_⟩
  · rw [← hSsupp]
    exact hsupp'
  · intro z hz
    exact isStrictNormalCrossingsAt_of_goodAt (hgood3 z hz)

end Together.Embedded
