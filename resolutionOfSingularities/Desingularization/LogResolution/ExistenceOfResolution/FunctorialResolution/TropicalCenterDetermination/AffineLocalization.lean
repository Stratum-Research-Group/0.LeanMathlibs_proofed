import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.PrimeIdealSets
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.AffineLocalization
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.complementCloseds {W : Scheme.{u}} (U : W.Opens) : Closeds W := ⟨(U : Set W)ᶜ, U.isOpen.isClosed_compl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_pow_vanishingIdeal_mul_le_affine {W : Scheme.{u}} [IsLocallyNoetherian W] (U : W.Opens) {K K' : W.IdealSheafData}
    (h : ∀ D : W.affineOpens, D.1 ≤ U → K.ideal D ≤ K'.ideal D) (V : W.affineOpens) :
    ∃ n : ℕ, (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.complementCloseds U)).ideal V ^ n * K.ideal V ≤ K'.ideal V := by
  have hnoeth : IsNoetherianRing Γ(W, V.1) := IsLocallyNoetherian.component_noetherian V
  set C : Ideal Γ(W, V.1) := (K'.ideal V).colon (K.ideal V : Set Γ(W, V.1)) with hC
  have hrad : (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.complementCloseds U)).ideal V ≤ C.radical := by
    intro g hg
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hCP, hP⟩
    by_contra hgP
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hg
    have hzU : V.2.fromSpec ⟨P, hP⟩ ∈ U := by
      by_contra hz
      exact hgP ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hg ⟨P, hP⟩ hz)
    have hzV : V.2.fromSpec ⟨P, hP⟩ ∈ V.1 :=
      V.2.range_fromSpec.subset (Set.mem_range_self _)
    obtain ⟨f, hfU, hzf⟩ := V.2.exists_basicOpen_le (V := U) ⟨_, hzU⟩ hzV
    have hfP : f ∉ P := by
      have : (⟨P, hP⟩ : PrimeSpectrum Γ(W, V.1)) ∈ V.2.fromSpec ⁻¹ᵁ W.basicOpen f := hzf
      rw [V.2.fromSpec_preimage_basicOpen] at this
      exact this
    have hD := h (W.affineBasicOpen f) hfU
    let F := W.presheaf.map (homOfLE (W.basicOpen_le f)).op
    let _ : Algebra Γ(W, V.1) Γ(W, W.basicOpen f) := F.hom.toAlgebra
    have hloc : IsLocalization.Away f Γ(W, W.basicOpen f) :=
      V.2.isLocalization_of_eq_basicOpen _ _ rfl
    have hK := K.map_ideal_basicOpen V f
    have hK' := K'.map_ideal_basicOpen V f
    have hpow : ∀ k ∈ K.ideal V, ∃ n : ℕ, f ^ n * k ∈ K'.ideal V := by
      intro k hk
      have h1 : algebraMap Γ(W, V.1) Γ(W, W.basicOpen f) k ∈
          (K'.ideal V).map (algebraMap Γ(W, V.1) Γ(W, W.basicOpen f)) := by
        have : F.hom k ∈ K.ideal (W.affineBasicOpen f) := by
          rw [← hK]; exact Ideal.mem_map_of_mem _ hk
        have := hD this
        rw [← hK'] at this
        exact this
      obtain ⟨m, ⟨n, rfl⟩, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (M := Submonoid.powers f) (S := Γ(W, W.basicOpen f)) (I := K'.ideal V) (x := k)).mp h1
      exact ⟨n, hm⟩
    obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (K.ideal V) : (K.ideal V).FG)
    choose! nf hnf using hpow
    let N := S.sup nf
    have hN : f ^ N ∈ C := by
      rw [hC, Submodule.mem_colon]
      intro k hk
      rw [← hS] at hk
      refine Submodule.span_induction (fun s hs => ?_) ?_ (fun x y _ _ hx hy => ?_)
        (fun a x _ hx => ?_) hk
      · have hsK : s ∈ K.ideal V := by rw [← hS]; exact Submodule.subset_span hs
        have := Ideal.mul_mem_left _ (f ^ (N - nf s)) (hnf s hsK)
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hs)] at this
        exact this
      · simp
      · rw [smul_add]; exact Ideal.add_mem _ hx hy
      · rw [smul_eq_mul] at hx ⊢
        rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ a hx
    exact hfP (hP.mem_of_pow_mem N (hCP hN))
  exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _) |>.imp fun n hn =>
    Ideal.mul_le.mpr fun r hr k hk => (Submodule.mem_colon.mp (hn hr)) k hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_pow_vanishingIdeal_mul_le {W : Scheme.{u}} [IsNoetherian W] (U : W.Opens) {K K' : W.IdealSheafData}
    (h : ∀ D : W.affineOpens, D.1 ≤ U → K.ideal D ≤ K'.ideal D) :
    ∃ n : ℕ, (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.complementCloseds U)) ^ n * K ≤ K' := by
  choose n hn using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_pow_vanishingIdeal_mul_le_affine U h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun V : W.affineOpens => ((V.1 : W.Opens) : Set W))
    (fun V => V.1.isOpen) (fun x _ => by
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
        W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩)
  refine ⟨s.sup n, ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (ι := s) (fun i => i.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  · intro i
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow, Pi.mul_apply,
      Pi.pow_apply]
    exact (Ideal.mul_mono_left (Ideal.pow_le_pow_right (Finset.le_sup i.2))).trans (hn i.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_top {W : Scheme.{u}} {φ : W.IdealSheafData → ENNReal} {c : W}
    (hc : ∀ K : W.IdealSheafData, φ K ≠ 0 ↔ c ∈ K.support) : φ ⊤ = 0 := by
  by_contra h
  have := (hc ⊤).mp h
  rw [Scheme.IdealSheafData.support_top] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_anti_of_ideal_le {W : Scheme.{u}} [IsNoetherian W] {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ) {c : W}
    (hc : ∀ K : W.IdealSheafData, φ K ≠ 0 ↔ c ∈ K.support) (U : W.affineOpens) (hcU : c ∈ U.1)
    {K K' : W.IdealSheafData} (h : K.ideal U ≤ K'.ideal U) : φ K' ≤ φ K := by
  have h' : ∀ D : W.affineOpens, D.1 ≤ U.1 → K.ideal D ≤ K'.ideal D := by
    intro D hD
    rw [← Scheme.IdealSheafData.map_ideal K (U := D) (V := U) hD,
      ← Scheme.IdealSheafData.map_ideal K' (U := D) (V := U) hD]
    exact Ideal.map_mono h
  obtain ⟨n, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_pow_vanishingIdeal_mul_le U.1 h'
  have hN : φ (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.complementCloseds U.1)) = 0 := by
    by_contra hne
    have := (hc _).mp hne
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_vanishingIdeal] at this
    exact this hcU
  have hNn : ∀ m : ℕ, φ (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.complementCloseds U.1) ^ m) = 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, Scheme.IdealSheafData.one_eq_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_top hc
    | succ m ih => rw [pow_succ, hφ.2, ih, hN, add_zero]
  calc φ K' ≤ φ (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.complementCloseds U.1) ^ n * K) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.antitone_apply hφ hn
    _ = φ K := by rw [hφ.2, hNn, zero_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_of_ideal_eq {W : Scheme.{u}} [IsNoetherian W] {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ) {c : W}
    (hc : ∀ K : W.IdealSheafData, φ K ≠ 0 ↔ c ∈ K.support) (U : W.affineOpens) (hcU : c ∈ U.1)
    {K K' : W.IdealSheafData} (h : K.ideal U = K'.ideal U) : φ K = φ K' :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_anti_of_ideal_le hφ hc U hcU h.ge) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_anti_of_ideal_le hφ hc U hcU h.le)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.comap_map_of_openImmersion {X Y : Scheme.{u}} (ι : X ⟶ Y) [IsOpenImmersion ι] [QuasiCompact ι]
    (K : X.IdealSheafData) : (K.map ι).comap ι = K := by
  refine Scheme.IdealSheafData.ext (funext fun W => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have H : CategoryTheory.IsPullback K.subschemeι (𝟙 _) ι (K.subschemeι ≫ ι) :=
    CategoryTheory.IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have e := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (K.subschemeι ≫ ι) K.subschemeι (𝟙 _) ι H W
  rw [Scheme.IdealSheafData.ker_subschemeι] at e
  rw [e]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.fromSpec_appLE_top_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (e) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE e).op = 𝟙 (Opposite.op ⊤) :=
    Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.comap_fromSpec_eq_specIdealSheaf {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) :
    I.comap hU.fromSpec = _root_.Desingularization.Blowup.specIdealSheaf (I.ideal ⟨U, hU⟩) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I hU.fromSpec ⟨U, hU⟩ _
      hU.fromSpec_preimage_self.ge,
    _root_.Desingularization.Blowup.specIdealSheaf_ideal_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.fromSpec_appLE_top_eq hU]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen {W : Scheme.{u}} (U : W.affineOpens) : IsAffineOpen (U.1 : W.Opens) := U.2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal {W : Scheme.{u}} (U : W.affineOpens) (J : Ideal Γ(W, U.1)) : W.IdealSheafData :=
  (_root_.Desingularization.Blowup.specIdealSheaf J).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal {W : Scheme.{u}} [QuasiSeparatedSpace W] (U : W.affineOpens) (J : Ideal Γ(W, U.1)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal U J).ideal U = J := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.comap_map_of_openImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec (_root_.Desingularization.Blowup.specIdealSheaf J)
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.comap_fromSpec_eq_specIdealSheaf _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U)] at h1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.mem_support_extendIdeal_span {W : Scheme.{u}} [QuasiSeparatedSpace W] (U : W.affineOpens) (s : Γ(W, U.1)) {x : W}
    (hx : x ∈ U.1) : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal U (Ideal.span {s})).support ↔ x ∉ W.basicOpen s := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, Scheme.zeroLocus_span,
    Scheme.zeroLocus_singleton]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.AffineLocalization
