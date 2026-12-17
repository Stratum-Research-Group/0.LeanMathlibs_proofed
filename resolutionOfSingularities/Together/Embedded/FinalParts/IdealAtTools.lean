import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.PLeaves.Spread
import Together.Embedded.PLeaves

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.IdealAtTools

open Desingularization

theorem exists_affineOpen_mem {X : Scheme.{u}} (y : X) : ∃ U : X.affineOpens, y ∈ U.1 := by
  have hytop : y ∈ (⨆ V : X.affineOpens, V.1) := by rw [iSup_affineOpens_eq_top]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hytop

theorem idealAt_mul {Y : Scheme.{u}} (A B : Y.IdealSheafData) (y : Y) :
    idealAt (A * B) y = idealAt A y * idealAt B y := by
  obtain ⟨U, hy⟩ := exists_affineOpen_mem y
  rw [idealAt_eq_map_germ _ U y hy, idealAt_eq_map_germ _ U y hy, idealAt_eq_map_germ _ U y hy]
  exact Ideal.map_mul _ _ _

theorem idealAt_pow {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ) (y : Y) :
    idealAt (A ^ n) y = idealAt A y ^ n := by
  obtain ⟨U, hy⟩ := exists_affineOpen_mem y
  rw [idealAt_eq_map_germ _ U y hy, idealAt_eq_map_germ _ U y hy]
  exact Ideal.map_pow _ _ _

theorem idealAt_top {Y : Scheme.{u}} (y : Y) : idealAt (⊤ : Y.IdealSheafData) y = ⊤ := by
  obtain ⟨U, hy⟩ := exists_affineOpen_mem y
  rw [idealAt_eq_map_germ _ U y hy]
  exact Ideal.map_top _

theorem idealAt_finset_prod {Y : Scheme.{u}} {ι : Type*} (s : Finset ι) (F : ι → Y.IdealSheafData) (y : Y) :
    idealAt (∏ i ∈ s, F i) y = ∏ i ∈ s, idealAt (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top]
    exact idealAt_top y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, idealAt_mul, ih]

theorem ideal_le_of_forall_idealAt_le {Y : Scheme.{u}} (K L : Y.IdealSheafData) (U : Y.affineOpens)
    (h : ∀ y ∈ U.1, idealAt K y ≤ idealAt L y) : K.ideal U ≤ L.ideal U := by
  intro a ha
  by_contra hna
  let I : Ideal Γ(Y, U.1) := (L.ideal U).colon {a}
  have hI : I ≠ ⊤ := by
    intro htop
    apply hna
    have h1 : (1 : Γ(Y, U.1)) ∈ I := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, one_smul] at h1
    exact h1
  obtain ⟨P, hPmax, hIP⟩ := I.exists_le_maximal hI
  let pt : PrimeSpectrum Γ(Y, U.1) := ⟨P, hPmax.isPrime⟩
  have hy : U.2.fromSpec pt ∈ U.1 := U.2.range_fromSpec.le ⟨pt, rfl⟩
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk (U.2.fromSpec pt)) :=
    Y.presheaf.algebra_section_stalk ⟨_, hy⟩
  have hloc : IsLocalization.AtPrime (Y.presheaf.stalk (U.2.fromSpec pt)) P := U.2.isLocalization_stalk' pt hy
  have hga : Y.presheaf.germ U.1 _ hy a ∈ idealAt L (U.2.fromSpec pt) :=
    h _ hy (by rw [idealAt_eq_map_germ K U _ hy]; exact Ideal.mem_map_of_mem _ ha)
  rw [idealAt_eq_map_germ L U _ hy] at hga
  obtain ⟨⟨l, s⟩, hls⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).mp hga
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Y.presheaf.stalk (U.2.fromSpec pt))).mp
    ((map_mul (algebraMap Γ(Y, U.1) (Y.presheaf.stalk (U.2.fromSpec pt))) a s).trans hls)
  have hcs : (c : Γ(Y, U.1)) * s ∈ I := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have : (c : Γ(Y, U.1)) * s * a = c * l := by rw [← hc]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ l.2
  rcases hPmax.isPrime.mem_or_mem (hIP hcs) with h1 | h1
  · exact c.2 h1
  · exact s.2 h1

theorem ideal_eq_of_forall_idealAt_eq {Y : Scheme.{u}} (K L : Y.IdealSheafData) (U : Y.affineOpens)
    (h : ∀ y ∈ U.1, idealAt K y = idealAt L y) : K.ideal U = L.ideal U :=
  le_antisymm (ideal_le_of_forall_idealAt_le K L U fun y hy => (h y hy).le)
    (ideal_le_of_forall_idealAt_le L K U fun y hy => (h y hy).ge)

theorem isEffectiveCartier_of_forall_isInvertibleAt {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (K : Y.IdealSheafData) (h : ∀ y : Y, Together.Embedded.IsInvertibleAt K y) : IsEffectiveCartier K := by
  intro y
  obtain ⟨f, hf, hfeq⟩ := h y
  obtain ⟨U, hy⟩ := exists_affineOpen_mem y
  have hAn : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have hloc : IsLocalization.AtPrime (Y.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hy⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨y, hy⟩
  have hfmem : f ∈ (K.ideal U).map (algebraMap Γ(Y, U.1) (Y.presheaf.stalk y)) := by
    have h1 := idealAt_eq_map_germ K U y hy
    rw [hfeq] at h1
    have h2 : f ∈ Ideal.span {f} := Ideal.mem_span_singleton_self f
    rw [h1] at h2
    exact h2
  obtain ⟨⟨k, s⟩, hks⟩ := (IsLocalization.mem_map_algebraMap_iff
    (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl _).mp hfmem
  have hsu : IsUnit (algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) (s : Γ(Y, U.1))) :=
    IsLocalization.map_units _ s
  have hgk : idealAt K y = Ideal.span {Y.presheaf.germ U.1 y hy k} := by
    rw [hfeq]
    change Ideal.span {f} = Ideal.span {algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) (k : Γ(Y, U.1))}
    rw [← hks, Ideal.span_singleton_mul_right_unit hsu]
  have hkn : algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) (k : Γ(Y, U.1)) ∈
      nonZeroDivisors (Y.presheaf.stalk y) := by
    rw [← hks]
    exact mul_mem hf hsu.mem_nonZeroDivisors
  obtain ⟨t, hyt, hKt⟩ := stalkGeneratorSpreads Y K U y hy k hgk

  obtain ⟨G, hG⟩ := IsNoetherian.noetherian ((⊥ : Ideal Γ(Y, U.1)).colon ({(k : Γ(Y, U.1))} : Set Γ(Y, U.1)))
  have hc : ∀ g ∈ G, ∃ c ∈ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl, c * g = 0 := by
    intro g hg
    have hgk : g * k = 0 := by
      have hmem : g ∈ (⊥ : Ideal Γ(Y, U.1)).colon ({(k : Γ(Y, U.1))} : Set Γ(Y, U.1)) :=
        hG ▸ Submodule.subset_span hg
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hmem
      exact hmem
    have h0 : algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) g = 0 := by
      apply (mem_nonZeroDivisors_iff_right.mp hkn)
      rw [← map_mul, hgk, map_zero]
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl _ g).mp h0
    exact ⟨c, c.2, hc⟩
  choose! c hcp hcg using hc
  have hs₀ : (∏ g ∈ G, c g) ∈ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl := Submonoid.prod_mem _ hcp
  have hkill : ∀ b : Γ(Y, U.1), b * k = 0 → (∏ g ∈ G, c g) * b = 0 := by
    intro b hb
    have hbmem : b ∈ (⊥ : Ideal Γ(Y, U.1)).colon ({(k : Γ(Y, U.1))} : Set Γ(Y, U.1)) := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, hb]
      exact Submodule.zero_mem _
    rw [← hG] at hbmem
    have hle : Submodule.span Γ(Y, U.1) (G : Set Γ(Y, U.1)) ≤
        (⊥ : Ideal Γ(Y, U.1)).colon ({∏ g ∈ G, c g} : Set Γ(Y, U.1)) := by
      rw [Submodule.span_le]
      intro g hg
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem c hg
      rw [hd, ← mul_assoc, mul_comm g, hcg g hg, zero_mul]
    have h3 := hle hbmem
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at h3
    rw [mul_comm]
    exact h3

  set s₀ := ∏ g ∈ G, c g with hs₀def
  have hys₀ : y ∈ Y.basicOpen s₀ :=
    (Y.mem_basicOpen s₀ y hy).mpr (IsLocalization.map_units (M := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl)
      (Y.presheaf.stalk y) ⟨s₀, hs₀⟩)
  have hyV : y ∈ Y.basicOpen (t * s₀) := by
    rw [Scheme.basicOpen_mul]
    exact ⟨hyt, hys₀⟩
  have hVt : Y.basicOpen (t * s₀) ≤ Y.basicOpen t := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_left
  have hKV : K.ideal (Y.affineBasicOpen (t * s₀)) =
      Ideal.span {(Y.presheaf.map (homOfLE (Y.basicOpen_le (t * s₀))).op).hom k} := by
    have hVt' : Y.affineBasicOpen (t * s₀) ≤ Y.affineBasicOpen t := by
      rw [← Subtype.coe_le_coe]
      simp only [Scheme.affineBasicOpen_coe]
      exact hVt
    have e1 := K.map_ideal hVt'
    rw [hKt] at e1
    refine e1.symm.trans ((Ideal.map_span _ _).trans ((congrArg Ideal.span Set.image_singleton).trans ?_))
    congr 2
    exact (congrArg (fun φ => CommRingCat.Hom.hom φ (k : Γ(Y, U.1)))
      (Y.presheaf.map_comp (homOfLE (Y.basicOpen_le t)).op (homOfLE hVt').op)).symm
  let _ : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen (t * s₀)) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le (t * s₀))).op).hom.toAlgebra
  have hlocV : IsLocalization.Away (t * s₀) Γ(Y, Y.basicOpen (t * s₀)) :=
    U.2.isLocalization_of_eq_basicOpen _ _ rfl
  have hNZD : algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen (t * s₀)) k ∈
      nonZeroDivisors Γ(Y, Y.basicOpen (t * s₀)) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (t * s₀)) x
    dsimp only at hx ⊢
    have h1 : algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen (t * s₀)) (a * k) = 0 := by
      rw [map_mul, ← IsLocalization.mk'_spec Γ(Y, Y.basicOpen (t * s₀)) a m]
      linear_combination (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen (t * s₀)) (m : Γ(Y, U.1))) * hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (t * s₀)) _ (a * k)).mp h1
    have h2 : s₀ * ((t * s₀) ^ n * a) = 0 := hkill _ (by rw [← hn]; ring)
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨(t * s₀) ^ (n + 1), n + 1, rfl⟩, ?_⟩
    change (t * s₀) ^ (n + 1) * a = 0
    calc (t * s₀) ^ (n + 1) * a = t * (s₀ * ((t * s₀) ^ n * a)) := by ring
      _ = 0 := by rw [h2, mul_zero]
  exact ⟨Y.affineBasicOpen (t * s₀), (Y.presheaf.map (homOfLE (Y.basicOpen_le (t * s₀))).op).hom k, hyV,
    hNZD, hKV⟩

end Together.Embedded.IdealAtTools
