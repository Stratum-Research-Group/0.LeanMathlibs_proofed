import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.StrictTransform
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Together.Embedded.ELeaves
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.BlowupClosedSubscheme
import Together.Embedded.PLeaves.FirstBlowup
import Together.Embedded.Principalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.BlowupMulCartier

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization

theorem liftM_span_factor_eq_top {A : Type*} [CommRing A] {I J : Ideal A} {f : A}
    (hf : f ∈ nonZeroDivisors A) (h : I * J = Ideal.span {f}) :
    Ideal.span {r : A | ∃ a ∈ I, ∃ b ∈ J, a * b = f * r} = ⊤ := by
  set T := Ideal.span {r : A | ∃ a ∈ I, ∃ b ∈ J, a * b = f * r}
  have key : ∀ x ∈ I * J, ∃ r ∈ T, x = f * r := by
    intro x hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · have hab : a * b ∈ Ideal.span {f} := h ▸ Ideal.mul_mem_mul ha hb
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hab
      exact ⟨r, Ideal.subset_span ⟨a, ha, b, hb, by rw [← hr, mul_comm]⟩, by rw [← hr, mul_comm]⟩
    · obtain ⟨r, hr, rfl⟩ := hx
      obtain ⟨s, hs, rfl⟩ := hy
      exact ⟨r + s, T.add_mem hr hs, by ring⟩
  obtain ⟨r, hr, hfr⟩ := key f (h ▸ Ideal.mem_span_singleton_self f)
  have h1 : r = 1 := by
    have : (r - 1) * f = 0 := by linear_combination -hfr
    exact sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp this)
  exact (Ideal.eq_top_iff_one T).mpr (h1 ▸ hr)

theorem liftM_mul_eq_of_factor {A : Type*} [CommRing A] {I J : Ideal A} {f : A}
    (hf : f ∈ nonZeroDivisors A) (h : I * J = Ideal.span {f}) {a b r : A} (hab : a * b = f * r)
    (hb : b ∈ J) {i : A} (hi : i ∈ I) : ∃ c, i * r = a * c := by
  have hib : i * b ∈ Ideal.span {f} := h ▸ Ideal.mul_mem_mul hi hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hib
  refine ⟨c, ?_⟩
  have : (i * r - a * c) * f = 0 := by linear_combination (-i) * hab + (-a) * hc
  exact sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp this)

theorem liftM_exists_mem_basicOpen {Y : Scheme.{u}} (U : Y.affineOpens) {x : Y} (hx : x ∈ U.1)
    (S : Set Γ(Y, U.1)) (hS : Ideal.span S = ⊤) : ∃ r ∈ S, x ∈ Y.basicOpen r := by
  by_contra hcon
  push Not at hcon
  have hle : Ideal.span S ≤
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk x)).comap (Y.presheaf.germ U.1 x hx).hom := by
    rw [Ideal.span_le]
    intro r hr
    have := hcon r hr
    rw [Y.mem_basicOpen r x hx] at this
    exact (IsLocalRing.mem_maximalIdeal _).mpr this
  rw [hS] at hle
  have h1 := hle (Submodule.mem_top (x := (1 : Γ(Y, U.1))))
  rw [Ideal.mem_comap, map_one] at h1
  exact (IsLocalRing.mem_maximalIdeal _).mp h1 isUnit_one

theorem liftM_isEffectiveCartier_left {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : IsEffectiveCartier (A * B)) : IsEffectiveCartier A := by
  intro x
  obtain ⟨U, f, hxU, hf, hU⟩ := h x
  have hU' : A.ideal U * B.ideal U = Ideal.span {f} := hU
  obtain ⟨r, ⟨a, ha, b, hb, hab⟩, hxr⟩ :=
    liftM_exists_mem_basicOpen U hxU _ (liftM_span_factor_eq_top hf hU')
  let ρ := Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op
  have hunit : IsUnit (ρ.hom r) := RingedSpace.isUnit_res_basicOpen Y.toLocallyRingedSpace.toRingedSpace r
  let _ : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen r) := ρ.hom.toAlgebra
  have : IsLocalization.Away r Γ(Y, Y.basicOpen r) :=
    U.2.isLocalization_of_eq_basicOpen r (homOfLE (Y.basicOpen_le r)) rfl
  have hfρ : ρ.hom f ∈ nonZeroDivisors Γ(Y, Y.basicOpen r) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) Γ(Y, Y.basicOpen r) hf
  refine ⟨Y.affineBasicOpen r, ρ.hom a, hxr, ?_, ?_⟩
  · have hprod : ρ.hom a * ρ.hom b ∈ nonZeroDivisors Γ(Y, Y.basicOpen r) := by
      rw [← map_mul, hab, map_mul]
      exact mul_mem_nonZeroDivisors.mpr ⟨hfρ, hunit.mem_nonZeroDivisors⟩
    exact (mul_mem_nonZeroDivisors.mp hprod).1
  · have hmap : Ideal.map ρ.hom (A.ideal U) = Ideal.span {ρ.hom a} := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro i hi
        obtain ⟨c, hc⟩ := liftM_mul_eq_of_factor hf hU' hab hb hi
        rw [Ideal.mem_comap, Ideal.mem_span_singleton']
        refine ⟨ρ.hom c * ↑hunit.unit⁻¹, ?_⟩
        have e : ρ.hom i * ρ.hom r = ρ.hom a * ρ.hom c := by rw [← map_mul, hc, map_mul]
        calc ρ.hom c * ↑hunit.unit⁻¹ * ρ.hom a = (ρ.hom a * ρ.hom c) * ↑hunit.unit⁻¹ := by ring
          _ = (ρ.hom i * ρ.hom r) * ↑hunit.unit⁻¹ := by rw [e]
          _ = ρ.hom i := by
            rw [mul_assoc]
            have : ρ.hom r * ↑hunit.unit⁻¹ = 1 := hunit.mul_val_inv
            rw [this, mul_one]
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_map_of_mem _ ha
    exact (A.map_ideal_basicOpen U r).symm.trans hmap

theorem liftM_isEffectiveCartier_right {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : IsEffectiveCartier (A * B)) : IsEffectiveCartier B :=
  liftM_isEffectiveCartier_left (by rwa [mul_comm] at h)

theorem liftM_not_subset_support {S : Scheme.{u}} [NoetherianSpace S] {D : S.IdealSheafData}
    (hD : IsEffectiveCartier D) {T : Set S} (hT : T ∈ irreducibleComponents S) :
    ¬ T ⊆ (D.support : Set S) := by
  intro hsub
  obtain ⟨o, ho, hne, hoT⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent T hT
  have hint : o ⊆ interior (D.support : Set S) := interior_maximal (hoT.trans hsub) ho
  rw [interior_support_eq_empty_of_isEffectiveCartier' hD] at hint
  exact hne.ne_empty (Set.subset_empty_iff.mp hint)

theorem liftM_preimage_closure_inter_subset {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) {O : Set B} (hO : IsOpen O)
    (hopen : ∀ N : Set A, IsOpen N → N ⊆ f ⁻¹' O → IsOpen (f '' N)) (S : Set B) :
    f ⁻¹' closure S ∩ f ⁻¹' O ⊆ closure (f ⁻¹' S) := by
  intro w ⟨hw, hwO⟩
  rw [mem_closure_iff]
  intro N hN hwN
  have hN' : IsOpen (N ∩ f ⁻¹' O) := hN.inter (hO.preimage hf)
  have himg := hopen _ hN' Set.inter_subset_right
  obtain ⟨s, ⟨w', ⟨hw'N, -⟩, rfl⟩, hs⟩ :=
    (mem_closure_iff.mp hw) _ himg ⟨w, ⟨hwN, hwO⟩, rfl⟩
  exact ⟨w', hw'N, hs⟩

theorem liftM_isOpen_image_of_isIso_restrict {A B : Scheme.{u}} (f : A ⟶ B) (U : B.Opens)
    (hU : IsIso (f ∣_ U)) (N : Set A) (hN : IsOpen N) (hNU : N ⊆ f.base ⁻¹' (U : Set B)) :
    IsOpen (f.base '' N) := by
  set N₁ : Set (f ⁻¹ᵁ U) := (f ⁻¹ᵁ U).ι.base ⁻¹' N
  have hN₁ : IsOpen N₁ := hN.preimage (f ⁻¹ᵁ U).ι.base.hom.continuous
  have himg : f.base '' N = U.ι.base '' ((f ∣_ U).base '' N₁) := by
    rw [Set.image_image]
    ext y
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hnU : n ∈ f ⁻¹ᵁ U := hNU hn
      refine ⟨⟨n, hnU⟩, ?_, ?_⟩
      · show (f ⁻¹ᵁ U).ι.base ⟨n, hnU⟩ ∈ N
        simpa using hn
      · exact morphismRestrict_base_coe f U ⟨n, hnU⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨(f ⁻¹ᵁ U).ι.base m, hm, ?_⟩
      exact (morphismRestrict_base_coe f U m).symm
  rw [himg]
  exact U.ι.isOpenEmbedding.isOpenMap _ ((f ∣_ U).isOpenEmbedding.isOpenMap _ hN₁)

theorem liftM_support_strictTransform {X' X : Scheme.{u}} [NoetherianSpace X'] (f : X' ⟶ X)
    (Zc J : X.IdealSheafData) :
    ((Desingularization.Blowup.strictTransform f Zc J).support : Set X') =
      closure (f.base ⁻¹' (J.support : Set X) \ f.base ⁻¹' (Zc.support : Set X)) := by
  rw [Desingularization.Blowup.strictTransform_eq_ker, Scheme.Hom.support_ker]
  congr 1
  rw [Desingularization.Blowup.strictTransformImmersion_eq, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, Scheme.Opens.range_ι, Desingularization.Blowup.strictTransformOpens_eq]
  ext x
  have hsupp : ∀ y : X', y ∈ ((Zc.comap f).support : Set X') ↔ f.base y ∈ (Zc.support : Set X) := by
    intro y; rw [Scheme.IdealSheafData.support_comap]; rfl
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : (J.comap f).subschemeι.base z ∈ ((J.comap f).support : Set X') := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.support_comap] at h1
    refine ⟨h1, ?_⟩
    have h2 : (J.comap f).subschemeι.base z ∉ ((Zc.comap f).support : Set X') := hz
    rwa [hsupp] at h2
  · rintro ⟨h1, h2⟩
    have h1' : x ∈ ((J.comap f).support : Set X') := by
      rw [Scheme.IdealSheafData.support_comap]; exact h1
    rw [← Scheme.IdealSheafData.range_subschemeι] at h1'
    obtain ⟨z, rfl⟩ := h1'
    refine ⟨z, ?_, rfl⟩
    show (J.comap f).subschemeι.base z ∉ ((Zc.comap f).support : Set X')
    rwa [hsupp]

theorem liftM_isNoetherian_of_isBlowup (hP : BlowupProperTheorem.{u}) {Y W : Scheme.{u}} [IsNoetherian Y]
    {π : W ⟶ Y} {J : Y.IdealSheafData} (h : IsBlowup π J) : IsNoetherian W := by
  have := hP Y W π J h
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

theorem liftM_closure_twice {M M₁ M₂ : Type*} [TopologicalSpace M] [TopologicalSpace M₁]
    [TopologicalSpace M₂] {f₁ : M₁ → M} {f₂ : M₂ → M₁} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {X Z A₁ : Set M} {A₂ : Set M₁} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hA₁Z : A₁ ⊆ Z)
    (hA₂Z : A₂ ⊆ f₁ ⁻¹' Z) (hX : X ⊆ closure (X \ Z))
    (h₁ : ∀ N : Set M₁, IsOpen N → N ⊆ f₁ ⁻¹' A₁ᶜ → IsOpen (f₁ '' N))
    (h₂ : ∀ N : Set M₂, IsOpen N → N ⊆ f₂ ⁻¹' A₂ᶜ → IsOpen (f₂ '' N)) :
    closure (f₂ ⁻¹' closure (f₁ ⁻¹' X \ f₁ ⁻¹' A₁) \ f₂ ⁻¹' A₂) = closure ((f₁ ∘ f₂) ⁻¹' (X \ Z)) := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    have step1 : f₁ ⁻¹' X \ f₁ ⁻¹' A₁ ⊆ closure (f₁ ⁻¹' (X \ Z)) := by
      intro y ⟨hyX, hyA⟩
      exact liftM_preimage_closure_inter_subset hf₁ hA₁.isOpen_compl h₁ (X \ Z) ⟨hX hyX, hyA⟩
    have step1' : closure (f₁ ⁻¹' X \ f₁ ⁻¹' A₁) ⊆ closure (f₁ ⁻¹' (X \ Z)) :=
      closure_minimal step1 isClosed_closure
    intro w ⟨hw, hwA⟩
    have := liftM_preimage_closure_inter_subset hf₂ hA₂.isOpen_compl h₂ (f₁ ⁻¹' (X \ Z))
      ⟨step1' hw, hwA⟩
    simpa [Set.preimage_comp] using this
  · apply closure_mono
    intro w hw
    obtain ⟨hwX, hwZ⟩ := hw
    refine ⟨subset_closure ⟨hwX, fun h => hwZ (hA₁Z h)⟩, fun h => hwZ (hA₂Z h)⟩

theorem liftToMExists_of (hST : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    LiftToMExists.{u} := by
  intro _hS hE _hCh hP M E X Z hset Φ _hΦX hΦZ Θ X₁ Y ρ₁ J₁ ρ₂ hXS
  obtain ⟨-, hΘZ, hρ₁, hρ₂, hJ₁, -⟩ := hXS
  obtain ⟨⟨hMN, -, -⟩, -, -, -, hXcl, -⟩ := hset
  have : IsNoetherian M := hMN
  set ι := reducedSubschemeι X with hι
  set IZ := Scheme.IdealSheafData.vanishingIdeal Z with hIZ
  set a₁ : M.IdealSheafData := Φ * Θ * IZ with ha₁
  have hIZs : (IZ.support : Set M) = Z := Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have ha₁Z : (a₁.support : Set M) ⊆ Z := by
    intro x hx
    rw [ha₁, Scheme.IdealSheafData.support_mul, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with (h | h) | h
    · exact hΦZ h
    · exact hΘZ h
    · rwa [hIZs] at h
  obtain ⟨M₁, p₁, hp₁⟩ := hE M a₁
  have : IsNoetherian M₁ := liftM_isNoetherian_of_isBlowup hP hp₁
  have hrange : Set.range ι.base = (X : Set M) := by
    have := Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal X)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
    exact this
  have hcomp₁ : ∀ T ∈ irreducibleComponents (reducedSubscheme X),
      ¬ (ι.base '' T) ⊆ (a₁.support : Set M) := by
    intro T hT hsub
    obtain ⟨o, ho, ⟨t, ht⟩, hoT⟩ :=
      NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent T hT
    obtain ⟨W, hW, hWo⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.mp ho
    have htX : ι.base t ∈ closure ((X : Set M) \ Z) := hXcl (hrange ▸ ⟨t, rfl⟩)
    have htW : ι.base t ∈ W := by rw [← hWo] at ht; exact ht
    obtain ⟨x, hxW, hxX, hxZ⟩ := mem_closure_iff.mp htX W hW htW
    obtain ⟨s, rfl⟩ : x ∈ Set.range ι.base := hrange ▸ hxX
    have hso : s ∈ o := by rw [← hWo]; exact hxW
    exact hxZ (ha₁Z (hsub ⟨s, hoT hso, rfl⟩))
  obtain ⟨ψ₁, hψ₁c, hψ₁⟩ := hST M M₁ (reducedSubscheme X) ι p₁ a₁ hp₁ hcomp₁
  have ha₁ι : a₁.comap ι = Φ.comap ι * Θ.comap ι * IZ.comap ι := by
    rw [ha₁, Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_mul]
  rw [ha₁ι] at hψ₁
  obtain ⟨e₁, he₁⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso hρ₁ hψ₁

  set i₁ := (Desingularization.Blowup.strictTransform p₁ a₁ (Scheme.Hom.ker ι)).subschemeι with hi₁
  have hL : IsEffectiveCartier (IZ.comap p₁) := by
    have h := hp₁.1
    rw [ha₁, Scheme.IdealSheafData.comap_mul] at h
    exact liftM_isEffectiveCartier_right h
  have hLX : IsEffectiveCartier (IZ.comap (ψ₁ ≫ ι)) := by
    have h : IsEffectiveCartier ((Φ.comap ι * Θ.comap ι * IZ.comap ι).comap ψ₁) := hψ₁.1
    rw [Scheme.IdealSheafData.comap_mul, ← Scheme.IdealSheafData.comap_comp] at h
    exact liftM_isEffectiveCartier_right h
  set K₁ := J₁.comap e₁.inv with hK₁def
  have hK₁ : ∀ y ∈ (K₁.support : Set _), (ψ₁ ≫ ι).base y ∈ (Z : Set M) := by
    intro y hy
    rw [hK₁def, Scheme.IdealSheafData.support_comap] at hy
    have h1 := hJ₁ hy
    have e : e₁.inv ≫ ρ₁ ≫ ι = ψ₁ ≫ ι := by rw [← he₁]; simp
    have h2 : (e₁.inv ≫ ρ₁ ≫ ι).base y ∈ (Z : Set M) := h1
    rwa [e] at h2
  set a₂' := Desingularization.Blowup.schemeImageIdeal i₁ K₁ with ha₂'
  set a₂ := IZ.comap p₁ * a₂' with ha₂
  have ha₂Z : (a₂.support : Set M₁) ⊆ p₁.base ⁻¹' (Z : Set M) := by
    intro y hy
    rw [ha₂, Scheme.IdealSheafData.support_mul] at hy
    rcases hy with h | h
    · rw [Scheme.IdealSheafData.support_comap] at h
      show p₁.base y ∈ (Z : Set M)
      rw [← hIZs]; exact h
    · have hcl : IsClosed (p₁.base ⁻¹' (Z : Set M)) := Z.2.preimage p₁.base.hom.continuous
      have hsub : Set.range (K₁.subschemeι ≫ i₁).base ⊆ p₁.base ⁻¹' (Z : Set M) := by
        rintro _ ⟨z, rfl⟩
        have hz : K₁.subschemeι.base z ∈ (K₁.support : Set _) := by
          rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
        have h3 := hK₁ _ hz
        have e : K₁.subschemeι ≫ i₁ ≫ p₁ = K₁.subschemeι ≫ ψ₁ ≫ ι := by rw [hψ₁c]
        have h4 : (K₁.subschemeι ≫ ψ₁ ≫ ι).base z ∈ (Z : Set M) := h3
        rw [← e] at h4
        exact h4
      have hk : (a₂'.support : Set M₁) = closure (Set.range (K₁.subschemeι ≫ i₁).base) := by
        rw [ha₂', Desingularization.Blowup.schemeImageIdeal_eq_ker, Scheme.Hom.support_ker]
      rw [hk] at h
      exact closure_minimal hsub hcl h
  obtain ⟨M₂, p₂, hp₂⟩ := hE M₁ a₂
  have : IsNoetherian M₂ := liftM_isNoetherian_of_isBlowup hP hp₂
  have ha₂i : a₂.comap i₁ = IZ.comap (ψ₁ ≫ ι) * K₁ := by
    rw [ha₂, Scheme.IdealSheafData.comap_mul, ha₂', Desingularization.Blowup.comap_schemeImageIdeal,
      ← Scheme.IdealSheafData.comap_comp, ← hψ₁c]
  have hcomp₂ : ∀ T ∈ irreducibleComponents (Desingularization.Blowup.strictTransform p₁ a₁
      (Scheme.Hom.ker ι)).subscheme, ¬ (i₁.base '' T) ⊆ (a₂.support : Set M₁) := by
    intro T hT hsub
    apply liftM_not_subset_support hLX hT
    intro y hy
    have h1 : i₁.base y ∈ (a₂.support : Set M₁) := hsub ⟨y, hy, rfl⟩
    have h2 : y ∈ ((a₂.comap i₁).support : Set _) := by
      rw [Scheme.IdealSheafData.support_comap]; exact h1
    rw [ha₂i, Scheme.IdealSheafData.support_mul] at h2
    rcases h2 with h | h
    · exact h
    · rw [Scheme.IdealSheafData.support_comap]
      show (ψ₁ ≫ ι).base y ∈ (IZ.support : Set M)
      rw [hIZs]; exact hK₁ y h
  obtain ⟨ψ₂, hψ₂c, hψ₂⟩ := hST M₁ M₂ _ i₁ p₂ a₂ hp₂ hcomp₂
  rw [ha₂i] at hψ₂
  have : IsLocallyNoetherian (Desingularization.Blowup.strictTransform p₁ a₁ (Scheme.Hom.ker ι)).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian i₁
  have hψ₂K : Desingularization.Blowup.IsBlowupAlongIdealSheaf ψ₂ K₁ :=
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isBlowup_of_isBlowup_mul_cartier
      _ _ ψ₂ (IZ.comap (ψ₁ ≫ ι)) K₁ hLX hψ₂
  have hρ₂' : Desingularization.Blowup.IsBlowupAlongIdealSheaf (ρ₂ ≫ e₁.hom) K₁ :=
    Desingularization.Blowup.IsBlowupAlongIdealSheaf.comp_iso_hom hρ₂ e₁
  obtain ⟨e₂, he₂⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso hρ₂' hψ₂K

  set i₂ := (Desingularization.Blowup.strictTransform p₂ a₂ (Scheme.Hom.ker i₁)).subschemeι with hi₂
  have hiso₁ : IsIso (p₁ ∣_ a₁.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter M M₁ p₁ a₁ hp₁
  have hiso₂ : IsIso (p₂ ∣_ a₂.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter M₁ M₂ p₂ a₂ hp₂
  refine ⟨M₁, M₂, a₁, p₁, a₂, p₂, e₂.hom ≫ i₂, ⟨hp₁, hp₂, inferInstance, inferInstance, ?_, ?_, inferInstance,
    ?_, ?_⟩, ha₁Z, ha₂Z⟩
  · rw [morphismRestrict_comp]
    have h1 : IsIso (p₁ ∣_ complOpens Z) :=
      principalization_isIso_restrict_of_le p₁ (U := a₁.support.compl)
        (show complOpens Z ≤ a₁.support.compl from fun x hx hxa => hx (ha₁Z hxa)) hiso₁
    have h2 : IsIso (p₂ ∣_ (p₁ ⁻¹ᵁ complOpens Z)) :=
      principalization_isIso_restrict_of_le p₂ (U := a₂.support.compl)
        (show p₁ ⁻¹ᵁ complOpens Z ≤ a₂.support.compl from fun y hy hya => hy (ha₂Z hya)) hiso₂
    exact IsIso.comp_isIso' h2 h1
  · have h : IsEffectiveCartier (a₂.comap p₂) := hp₂.1
    rw [ha₂, Scheme.IdealSheafData.comap_mul] at h
    rw [Scheme.IdealSheafData.comap_comp]
    exact liftM_isEffectiveCartier_left h
  · calc (e₂.hom ≫ i₂) ≫ p₂ ≫ p₁ = e₂.hom ≫ (i₂ ≫ p₂) ≫ p₁ := by simp only [Category.assoc]
      _ = e₂.hom ≫ (ψ₂ ≫ i₁) ≫ p₁ := by rw [hψ₂c]
      _ = (e₂.hom ≫ ψ₂) ≫ (i₁ ≫ p₁) := by simp only [Category.assoc]
      _ = (ρ₂ ≫ e₁.hom) ≫ (ψ₁ ≫ ι) := by rw [he₂, hψ₁c]
      _ = ρ₂ ≫ (e₁.hom ≫ ψ₁) ≫ ι := by simp only [Category.assoc]
      _ = (ρ₂ ≫ ρ₁) ≫ reducedSubschemeι X := by rw [he₁, Category.assoc]
  · have hr : Set.range (e₂.hom ≫ i₂).base = Set.range i₂.base := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp]
      exact (e₂.hom.surjective).range_comp _
    rw [hr, hi₂, Scheme.IdealSheafData.range_subschemeι, liftM_support_strictTransform,
      Scheme.IdealSheafData.ker_subschemeι,
      liftM_support_strictTransform, hι, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    show _ = closure ((p₂ ≫ p₁).base ⁻¹' ((X : Set M) \ (Z : Set M)))
    rw [Scheme.Hom.comp_base, TopCat.coe_comp]
    exact liftM_closure_twice p₁.base.hom.continuous p₂.base.hom.continuous a₁.support.2 a₂.support.2
      ha₁Z ha₂Z hXcl
      (fun N hN hNU => liftM_isOpen_image_of_isIso_restrict p₁ a₁.support.compl hiso₁ N hN hNU)
      (fun N hN hNU => liftM_isOpen_image_of_isIso_restrict p₂ a₂.support.compl hiso₂ N hN hNU)

theorem liftToMExists : LiftToMExists.{u} :=
  liftToMExists_of Desingularization.LogResolution.CharZeroEmbeddedResolution.strictTransformIsBlowupOfClosedSubscheme

end Together.Embedded
