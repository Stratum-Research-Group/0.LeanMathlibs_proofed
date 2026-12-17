import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.EventualEffectiveCartier
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupCompSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.EventualFiniteness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.exists_unit_factor {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S] (χ : R →+* S)
    (g : R) (𝔦 𝔨 : Ideal R) (hle : 𝔦 * 𝔨 ≤ Ideal.span {g})
    (hg : χ g ∈ (𝔦 * 𝔨).map χ) (hnzd : χ g ∈ nonZeroDivisors S) :
    ∃ i ∈ 𝔦, ∃ k ∈ 𝔨, ∃ q : R, i * k = g * q ∧ IsUnit (χ q) := by
  by_contra hcon
  push_neg at hcon
  have hsub : (𝔦 * 𝔨).map χ ≤ Ideal.span {χ g} * IsLocalRing.maximalIdeal S := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.mul_le.2 fun i hi k hk => ?_
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (hle (Ideal.mul_mem_mul hi hk))
    rw [Ideal.mem_comap, ← hq, map_mul, mul_comm (χ q)]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      ((IsLocalRing.mem_maximalIdeal _).2 (hcon i hi k hk q (by rw [← hq, mul_comm])))
  obtain ⟨z, hz, hzg⟩ := Ideal.mem_span_singleton_mul.1 (hsub hg)
  have h1 : z - 1 = 0 := mem_nonZeroDivisors_iff_right.1 hnzd _ (by rw [sub_mul, one_mul, mul_comm, hzg, sub_self])
  rw [sub_eq_zero] at h1
  exact (IsLocalRing.mem_maximalIdeal _).1 hz (h1 ▸ isUnit_one)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.principal_of_span_eq_pow_mul {R : Type*} [CommRing R] (g a : R) (𝔍 : Ideal R) (d : ℕ)
    (h : Ideal.span {g} = Ideal.span {a} ^ d * 𝔍) (hg : g ∈ nonZeroDivisors R) :
    ∃ j : R, j ∈ nonZeroDivisors R ∧ 𝔍 = Ideal.span {j} := by
  rw [Ideal.span_singleton_pow] at h
  obtain ⟨j, hj, hjg⟩ := Ideal.mem_span_singleton_mul.1 (h ▸ Ideal.mem_span_singleton_self g)
  have hmul : a ^ d * j ∈ nonZeroDivisors R := hjg ▸ hg
  have had : a ^ d ∈ nonZeroDivisors R := (mul_mem_nonZeroDivisors.1 hmul).1
  refine ⟨j, (mul_mem_nonZeroDivisors.1 hmul).2, le_antisymm (fun j' hj' => ?_) ((Ideal.span_singleton_le_iff_mem _).2 hj)⟩
  have hm : a ^ d * j' ∈ Ideal.span {g} := h ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hj'
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hm
  have h0 : (j' - t * j) * a ^ d = 0 := by
    rw [sub_mul, mul_comm j' _, ← ht, ← hjg]; ring
  rw [sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.1 had _ h0)]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.mem_nonZeroDivisors_of_mem_span {R : Type*} [CommRing R] {x y : R} (hy : y ∈ nonZeroDivisors R)
    (h : y ∈ Ideal.span {x}) : x ∈ nonZeroDivisors R := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact (mul_mem_nonZeroDivisors.1 hy).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.generator_mem_nonZeroDivisors {T : Scheme.{u}} {E : T.IdealSheafData} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor E) (U : T.affineOpens)
    (s : Γ(T, U.1)) (hs : E.ideal U = Ideal.span {s}) : s ∈ nonZeroDivisors Γ(T, U.1) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.eq_zero_of_germ_eq_zero U.1 x (fun z hz => ?_)
  obtain ⟨V, e, hzV, he, hEV⟩ := hE z
  obtain ⟨r₁, r₂, hr, hzr⟩ := exists_basicOpen_le_affine_inter U.2 V.2 z ⟨hz, hzV⟩
  obtain ⟨e', he', hEe'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_ideal_eq_span_of_basicOpen E V he hEV r₂ (T.affineBasicOpen r₁) hr
  have e1 := E.map_ideal_basicOpen U r₁
  rw [hs, Ideal.map_span, Set.image_singleton, hEe'] at e1
  have hρs : (T.presheaf.map (homOfLE (T.basicOpen_le r₁)).op).hom s ∈ nonZeroDivisors Γ(T, T.basicOpen r₁) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.mem_nonZeroDivisors_of_mem_span he' (e1 ▸ Ideal.mem_span_singleton_self e')
  have hρx : (T.presheaf.map (homOfLE (T.basicOpen_le r₁)).op).hom x = 0 :=
    mem_nonZeroDivisors_iff_right.1 hρs _ (by rw [← map_mul, hx, map_zero])
  rw [← TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE (T.basicOpen_le r₁)) z hzr, hρx, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.germ_mem_nonZeroDivisors {T : Scheme.{u}} (U : T.affineOpens) {s : Γ(T, U.1)} (hs : s ∈ nonZeroDivisors Γ(T, U.1))
    (z : T) (hz : z ∈ U.1) : T.presheaf.germ U.1 z hz s ∈ nonZeroDivisors (T.presheaf.stalk z) := by
  have hloc := U.2.isLocalization_stalk ⟨z, hz⟩
  let _ := TopCat.Presheaf.algebra_section_stalk T.presheaf (⟨z, hz⟩ : U.1)
  exact IsLocalization.map_nonZeroDivisors_le (U.2.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl _ ⟨s, hs, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.section_mem_nonZeroDivisors {T : Scheme.{u}} {E : T.IdealSheafData} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor E) (O : T.Opens)
    (s : Γ(T, O)) (hs : ∀ (W : T.affineOpens) (hW : W.1 ≤ O),
      E.ideal W = Ideal.span {(T.presheaf.map (homOfLE hW).op).hom s}) : s ∈ nonZeroDivisors Γ(T, O) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.eq_zero_of_germ_eq_zero O x (fun z hz => ?_)
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWO⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open hz O.2
  have hWO' : W ≤ O := hWO
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.generator_mem_nonZeroDivisors hE ⟨W, hW⟩ _ (hs ⟨W, hW⟩ hWO')
  have h2 : (T.presheaf.map (homOfLE hWO').op).hom x = 0 :=
    mem_nonZeroDivisors_iff_right.1 h1 _ (by rw [← map_mul, hx, map_zero])
  rw [← TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE hWO') z hzW, h2, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isIso_appLE_of_image_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {W : X.Opens} {V : Y.Opens} (hV : f ''ᵁ W = V) (e : W ≤ f ⁻¹ᵁ V) :
    IsIso (f.appLE V W e) := by
  subst hV
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isEffectiveCartier_comap_affineOpen {S : Scheme.{u}} (E : S.IdealSheafData) (V : S.affineOpens) (e : Γ(S, V.1))
    (he : e ∈ nonZeroDivisors Γ(S, V.1)) (hE : E.ideal V = Ideal.span {e}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (E.comap V.1.ι) := by
  intro x
  have hVa : IsAffine V.1.toScheme := V.2
  have e0 : (⊤ : V.1.toScheme.Opens) ≤ V.1.ι ⁻¹ᵁ V.1 := by simp
  have hi : IsIso (V.1.ι.appLE V.1 ⊤ e0) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isIso_appLE_of_image_eq _ (by simp) e0
  have key := E.comap_ideal_eq_map_appLE V.1.ι V ⟨⊤, isAffineOpen_top _⟩ e0
  rw [hE, Ideal.map_span, Set.image_singleton] at key
  exact ⟨⟨⊤, isAffineOpen_top _⟩, (V.1.ι.appLE V.1 ⊤ e0).hom e, trivial,
    _root_.Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (asIso (V.1.ι.appLE V.1 ⊤ e0)) he, key⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.exists_affine_principal_generators {X B W : Scheme.{u}} (b : B ⟶ X) (ν : W ⟶ B) (I K K' : X.IdealSheafData)
    (hKb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap b)) (hKW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap (ν ≫ b)))
    (hle : I * K' ≤ K) (heq : (I * K').comap (ν ≫ b) = K.comap (ν ≫ b)) (w : W) :
    ∃ (V : B.affineOpens) (a g : Γ(B, V.1)), ν w ∈ V.1 ∧ g ∈ nonZeroDivisors Γ(B, V.1) ∧
      (K.comap b).ideal V = Ideal.span {g} ∧ a ∈ nonZeroDivisors Γ(B, V.1) ∧
      (I.comap b).ideal V = Ideal.span {a} := by
  obtain ⟨_, ⟨UX, hUX, rfl⟩, hbUX, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (b (ν w))) isOpen_univ
  obtain ⟨U₀, g₀, hyU₀, hg₀, hK₀⟩ := hKb (ν w)
  obtain ⟨r, hrle, hyr⟩ := U₀.2.exists_basicOpen_le (V := b ⁻¹ᵁ UX) ⟨ν w, hbUX⟩ hyU₀
  let U : B.affineOpens := B.affineBasicOpen r
  obtain ⟨g, hg, hKU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_ideal_eq_span_of_basicOpen (K.comap b) U₀ hg₀ hK₀ r U rfl
  obtain ⟨_, ⟨U₂, hU₂, rfl⟩, hwU₂, hU₂le⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (show w ∈ (ν ⁻¹ᵁ U.1 : Set W) from hyr) (ν ⁻¹ᵁ U.1).2
  have hU₂le' : U₂ ≤ ν ⁻¹ᵁ U.1 := hU₂le
  set φ := (ν.appLE U.1 U₂ hU₂le').hom with hφ
  set ψ := (W.presheaf.germ U₂ w hwU₂).hom with hψ
  set 𝔦 := (I.comap b).ideal U with h𝔦
  set 𝔨 := (K'.comap b).ideal U with h𝔨
  have hle' : 𝔦 * 𝔨 ≤ Ideal.span {g} := by
    rw [← hKU]
    have h0 : (I * K').comap b ≤ K.comap b := Scheme.IdealSheafData.comap_mono b hle
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul] at h0
    exact Scheme.IdealSheafData.le_def.1 h0 U
  have hφg : (K.comap (ν ≫ b)).ideal ⟨U₂, hU₂⟩ = Ideal.span {φ g} := by
    rw [Scheme.IdealSheafData.comap_comp,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (K.comap b) ν U ⟨U₂, hU₂⟩ hU₂le', hKU,
      Ideal.map_span, Set.image_singleton]
  have hφprod : ((I * K').comap (ν ≫ b)).ideal ⟨U₂, hU₂⟩ = (𝔦 * 𝔨).map φ := by
    rw [Scheme.IdealSheafData.comap_comp,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE ((I * K').comap b) ν U ⟨U₂, hU₂⟩ hU₂le',
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  have hmem : φ g ∈ (𝔦 * 𝔨).map φ := by
    rw [← hφprod, heq, hφg]; exact Ideal.mem_span_singleton_self _
  have hnzd : ψ (φ g) ∈ nonZeroDivisors _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.germ_mem_nonZeroDivisors ⟨U₂, hU₂⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.generator_mem_nonZeroDivisors hKW ⟨U₂, hU₂⟩ _ hφg) w hwU₂
  obtain ⟨i, hi, k, hk, q, hik, hq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.exists_unit_factor (ψ.comp φ) g 𝔦 𝔨 hle'
    (by rw [← Ideal.map_map]; exact Ideal.mem_map_of_mem ψ hmem) hnzd
  have hqy : ν w ∈ B.basicOpen q := by
    rw [Scheme.mem_basicOpen B q (ν w) hyr]
    have h1 : ψ (φ q) = ν.stalkMap w (B.presheaf.germ U.1 (ν w) hyr q) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.germ_appLE ν U.1 U₂ hU₂le' w hwU₂ q
    exact isUnit_of_map_unit (ν.stalkMap w).hom _ (h1 ▸ hq)
  have hloc := U.2.isLocalization_basicOpen q
  set ρ := algebraMap Γ(B, U.1) Γ(B, B.basicOpen q) with hρ
  have hρg : ρ g ∈ nonZeroDivisors Γ(B, B.basicOpen q) :=
    IsLocalization.map_nonZeroDivisors_le (Submonoid.powers q) Γ(B, B.basicOpen q) ⟨g, hg, rfl⟩
  have hρq : IsUnit (ρ q) := IsLocalization.Away.algebraMap_isUnit q
  have hik' : ρ i * ρ k = ρ g * ρ q := by rw [← map_mul, ← map_mul, hik]
  have hprod : ρ i * ρ k ∈ nonZeroDivisors Γ(B, B.basicOpen q) :=
    hik' ▸ mul_mem_nonZeroDivisors.2 ⟨hρg, hρq.mem_nonZeroDivisors⟩
  have hρi := (mul_mem_nonZeroDivisors.1 hprod).1
  have hρk := (mul_mem_nonZeroDivisors.1 hprod).2
  have e1 := (K.comap b).map_ideal_basicOpen U q
  rw [hKU, Ideal.map_span, Set.image_singleton] at e1
  have e2 := (I.comap b).map_ideal_basicOpen U q
  refine ⟨B.affineBasicOpen q, ρ i, ρ g, hqy, hρg, e1.symm, hρi, ?_⟩
  rw [← e2]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun i' hi' => ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hi))
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (hle' (Ideal.mul_mem_mul hi' hk))
  have hs' : ρ s * ρ g = ρ i' * ρ k := by rw [← map_mul, ← map_mul, hs]
  have h0 : (ρ i' * ρ q - ρ s * ρ i) * ρ k = 0 := by
    linear_combination (-(ρ q)) * hs' + (-(ρ s)) * hik'
  have h3 : ρ i' * ρ q = ρ s * ρ i := sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.1 hρk _ h0)
  show ρ i' ∈ Ideal.span {ρ i}
  rw [← Ideal.mul_unit_mem_iff_mem _ hρq, h3]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isEffectiveCartier_comap_comp {X W₁ W₂ : Scheme.{u}} {π₁ : W₁ ⟶ X} {π₂ : W₂ ⟶ W₁} {I : X.IdealSheafData}
    {J : W₁.IdealSheafData} (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₁ I) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (π₂ ≫ π₁)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap π₁) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h₁
  have hJ2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap π₂) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h₂
  obtain ⟨B₂, b₂, ν₂, hb₂, hνb, -, hN, U₂, -, hiso, hpre⟩ := h₂
  subst hνb
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense (ν₂ ≫ b₂) hL (fun t => (hN t).1) ?_
  have hD : Dense (((ν₂ ⁻¹ᵁ U₂ : W₂.Opens) : Set W₂) ∩ ((J.comap (ν₂ ≫ b₂)).support : Set W₂)ᶜ) :=
    hpre.inter_of_isOpen_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hJ2) (ν₂ ⁻¹ᵁ U₂).2
  refine hD.mono ?_
  rintro t ⟨ht1, ht2⟩
  have hiso' : IsIso (b₂ ∣_ J.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b₂ J hb₂
  have ht2' : ν₂ t ∈ b₂ ⁻¹ᵁ J.support.compl := by
    rw [Scheme.IdealSheafData.support_comap] at ht2
    exact ht2
  have i1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict ν₂ U₂ t ht1
  have i2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict b₂ J.support.compl (ν₂ t) ht2'
  intro a c hac
  simp only [Scheme.Hom.stalkMap_comp] at hac
  exact i2 (i1 hac)

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.finite_eventually_of_pullback_pow_mul (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.PullbackEventuallyPowMul.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.MapToBlowupFiniteEventually.{u} := by
  intro X W₁ W₂ π₁ π₂ I J hS
  have hS' := hS
  obtain ⟨hNo, hRed, hPr, hI, -, hnorm, hsupp, h₁, h₂⟩ := hS
  have hIW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (π₂ ≫ π₁)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isEffectiveCartier_comap_comp h₁ h₂
  have hJW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap π₂) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h₂
  obtain ⟨d₀, hd⟩ := hK X W₁ π₁ I J hI hnorm hsupp h₁
  obtain ⟨d₁, hd₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.effectiveCartier_eventually_of_pullback_pow_mul hK X W₁ W₂ π₁ π₂ I J hS'
  refine ⟨d₀ + d₁ + 1, fun d hdd B b ν hb hνb => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hKd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap π₁ = (I.comap π₁) ^ (e + 1) * J := hd _ (by omega)
  have hKd' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e).comap π₁ = (I.comap π₁) ^ e * J := hd _ (by omega)
  have hKW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap (ν ≫ b)) := by
    rw [hνb]; exact hd₁ _ (by omega)
  have hle : I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1) := by
    show I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e ≤ ((I.comap π₁) ^ (e + 1) * J).map π₁
    rw [Scheme.IdealSheafData.le_map_iff_comap_le, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, hKd', ← mul_assoc,
      ← pow_succ']
  have heq : (I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e).comap (ν ≫ b) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap (ν ≫ b) := by
    rw [hνb, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)),
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, hKd', hKd, ← mul_assoc, ← pow_succ']
  obtain ⟨B₁, b₁, ν₁, hb₁, hν₁, hfin₁, -, -⟩ := h₁
  obtain ⟨B₂, b₂, ν₂, hb₂, hν₂, hfin₂, -, -⟩ := h₂
  have : IsLocallyNoetherian W₁ := LocallyOfFiniteType.isLocallyNoetherian π₁
  have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  have : IsProper b₂ := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb₂
  have : IsProper π₂ := hν₂ ▸ (inferInstance : IsProper (ν₂ ≫ b₂))
  have : IsProper (ν ≫ b) := hνb ▸ (inferInstance : IsProper (π₂ ≫ π₁))
  have : IsProper ν := IsProper.of_comp ν b
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite]
  refine ⟨inferInstance, ?_⟩
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  refine eq_top_iff.2 fun w _ => ?_
  rw [Scheme.Hom.mem_quasiFiniteLocus]
  obtain ⟨V, a, g, hyV, hg, hKV, ha, hIV⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.exists_affine_principal_generators b ν I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e) hb.1 hKW hle heq w
  have hECV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (V.1.ι ≫ b)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isEffectiveCartier_comap_affineOpen _ V a ha hIV
  obtain ⟨β, hβ⟩ : ∃ β : V.1.toScheme ⟶ B₁, β ≫ b₁ = V.1.ι ≫ b :=
    ⟨_, _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.lift_comp hb₁ _ hECV⟩
  have hw : w ∈ ν ⁻¹ᵁ V.1 := hyV
  have hν' : (ν ∣_ V.1) ≫ V.1.ι = (ν ⁻¹ᵁ V.1).ι ≫ ν := morphismRestrict_ι ν V.1
  have hIO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap ((ν ⁻¹ᵁ V.1).ι ≫ π₂ ≫ π₁)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hIW _
  have hcomm : ((ν ⁻¹ᵁ V.1).ι ≫ π₂) ≫ ν₁ = (ν ∣_ V.1) ≫ β := by
    refine _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.hom_ext hb₁ hIO ?_ ?_
    · simp only [Category.assoc, hν₁]
    · simp only [Category.assoc, hβ]
      rw [reassoc_of% hν', hνb]
  have : IsFinite ν₁ := hfin₁
  have : IsFinite ν₂ := hfin₂
  obtain ⟨θ, hθfst, hθsnd⟩ : ∃ θ : (ν ⁻¹ᵁ V.1).toScheme ⟶ pullback ν₁ β,
      θ ≫ pullback.fst ν₁ β = (ν ⁻¹ᵁ V.1).ι ≫ π₂ ∧ θ ≫ pullback.snd ν₁ β = ν ∣_ V.1 :=
    ⟨pullback.lift _ _ hcomm, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have : QuasiCompact (θ ≫ pullback.snd ν₁ β) := by rw [hθsnd]; infer_instance
  have : QuasiCompact θ := QuasiCompact.of_comp θ (pullback.snd ν₁ β)
  obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hpU₁, -⟩ := W₁.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pullback.fst ν₁ β (θ.imageι (θ.toImage ⟨w, hw⟩)))) isOpen_univ
  obtain ⟨_, ⟨UP, hUP, rfl⟩, hpUP, -⟩ := (pullback ν₁ β).isBasis_affineOpens.exists_subset_of_mem_open
    (show θ.imageι (θ.toImage ⟨w, hw⟩) ∈ pullback.fst ν₁ β ⁻¹ᵁ U₁ from hpU₁)
    (pullback.fst ν₁ β ⁻¹ᵁ U₁).2
  let Us : θ.image.affineOpens := ⟨θ.imageι ⁻¹ᵁ UP, hUP.preimage θ.imageι⟩
  have hpUs : θ.toImage ⟨w, hw⟩ ∈ Us.1 := hpUP
  have hUc : Us.1 ≤ (θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ⁻¹ᵁ V.1 := fun z _ => by simp
  have hc : (θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b = (θ.imageι ≫ pullback.fst ν₁ β) ≫ π₁ := by
    simp only [Category.assoc, ← hβ, ← hν₁]
    rw [pullback.condition_assoc]
  set gS := ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι).appLE V.1 Us.1 hUc).hom g with hgS_def
  set aS := ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι).appLE V.1 Us.1 hUc).hom a with haS_def
  have hKS : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b)).ideal Us =
      Ideal.span {gS} := by
    rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ V Us hUc, hKV,
      Ideal.map_span, Set.image_singleton]
  have hIS : (I.comap ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b)).ideal Us = Ideal.span {aS} := by
    rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ V Us hUc, hIV,
      Ideal.map_span, Set.image_singleton]
  have hrel : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b) =
      (I.comap ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b)) ^ (e + 1) *
        J.comap (θ.imageι ≫ pullback.fst ν₁ β) := by
    rw [hc, Scheme.IdealSheafData.comap_comp _ (θ.imageι ≫ pullback.fst ν₁ β) π₁, hKd,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp]
  have hrelU : Ideal.span {gS} = Ideal.span {aS} ^ (e + 1) *
      (J.comap (θ.imageι ≫ pullback.fst ν₁ β)).ideal Us := by
    rw [← hKS, ← hIS, hrel, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow, Pi.mul_apply,
      Pi.pow_apply]
  have hcomp : θ.toImage ≫ (θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b = (ν ⁻¹ᵁ V.1).ι ≫ ν ≫ b := by
    simp only [Category.assoc]
    rw [reassoc_of% θ.toImage_imageι, reassoc_of% hθsnd, reassoc_of% hν']
  have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap
      (θ.toImage ≫ (θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b)) := by
    rw [hcomp, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hKW _
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.section_mem_nonZeroDivisors hEC (θ.toImage ⁻¹ᵁ Us.1) ((θ.toImage.app Us.1).hom gS) (fun W hW => by
    rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ Us W hW, hKS,
      Ideal.map_span, Set.image_singleton]
    rfl)
  have hgS : gS ∈ nonZeroDivisors Γ(θ.image, Us.1) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply θ.toImage_app_injective ⟨UP, hUP⟩
    rw [map_zero]
    exact mem_nonZeroDivisors_iff_right.1 hs _ (by rw [← map_mul, hx, map_zero])
  obtain ⟨j₀, hj₀, hJU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.principal_of_span_eq_pow_mul gS aS _ (e + 1) hrelU hgS
  have hECJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap (Us.1.ι ≫ θ.imageι ≫ pullback.fst ν₁ β)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isEffectiveCartier_comap_affineOpen _ Us j₀ hj₀ hJU
  obtain ⟨γ, hγ⟩ : ∃ γ : Us.1.toScheme ⟶ B₂, γ ≫ b₂ = Us.1.ι ≫ θ.imageι ≫ pullback.fst ν₁ β :=
    ⟨_, _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.lift_comp hb₂ _ hECJ⟩
  have hτ : (θ.toImage ∣_ Us.1) ≫ Us.1.ι = (θ.toImage ⁻¹ᵁ Us.1).ι ≫ θ.toImage := morphismRestrict_ι _ _
  have hJ2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap ((θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ⁻¹ᵁ V.1).ι ≫ π₂)) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion
      (_root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hJW _) _
  have hτγ : (θ.toImage ∣_ Us.1) ≫ γ = (θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ⁻¹ᵁ V.1).ι ≫ ν₂ := by
    refine _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.hom_ext hb₂ hJ2 ?_ ?_
    · simp only [Category.assoc, hγ]
      rw [reassoc_of% hτ, reassoc_of% θ.toImage_imageι, hθfst]
    · simp only [Category.assoc, hν₂]
  have : LocallyQuasiFinite ((θ.toImage ∣_ Us.1) ≫ γ) := by rw [hτγ]; infer_instance
  have : LocallyQuasiFinite (θ.toImage ∣_ Us.1) := LocallyQuasiFinite.of_comp _ γ
  have heq2 : (θ.toImage ∣_ Us.1) ≫ Us.1.ι ≫ θ.imageι ≫ pullback.snd ν₁ β =
      (θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ∣_ V.1) := by
    rw [reassoc_of% hτ, reassoc_of% θ.toImage_imageι, hθsnd]
  have : LocallyQuasiFinite ((θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ∣_ V.1)) := heq2 ▸ inferInstance
  have h1 := ((θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ∣_ V.1)).quasiFiniteAt ⟨⟨w, hw⟩, hpUs⟩
  have h1' := (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion (f := (θ.toImage ⁻¹ᵁ Us.1).ι)
    (g := ν ∣_ V.1) (x := ⟨⟨w, hw⟩, hpUs⟩)).1 h1
  have h2 : ((ν ∣_ V.1) ≫ V.1.ι).QuasiFiniteAt ⟨w, hw⟩ :=
    (Scheme.Hom.quasiFiniteAt_comp_iff (f := ν ∣_ V.1) (g := V.1.ι) (x := ⟨w, hw⟩)).2 h1'
  rw [hν'] at h2
  exact (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion (f := (ν ⁻¹ᵁ V.1).ι) (g := ν)
    (x := ⟨w, hw⟩)).1 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.EventualFiniteness
