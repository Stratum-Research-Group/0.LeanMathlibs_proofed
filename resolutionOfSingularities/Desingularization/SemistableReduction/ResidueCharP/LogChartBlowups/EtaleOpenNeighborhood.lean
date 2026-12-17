import Desingularization.SemistableReduction.ResidueCharP.LogChartBlowups.StandardModelLocalization
open AlgebraicGeometry CategoryTheory Opposite
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.StalkSubalgebra
open Desingularization.SemistableReduction.LevelIdeals.StandardModelAway

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {Ks : Type u} [Field Ks] [Algebra k Ks]
  {W : Scheme.{u}} [IsIntegral W] (M : ValuedFunctionFieldModel W vk Ks)

private theorem genericPoint_mem_of_mem {U : W.Opens} {x : W} (hx : x ∈ U) : genericPoint W ∈ U :=
  ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

private noncomputable def sectionsFunctionFieldMap (U : W.Opens) (hη : genericPoint W ∈ U) : Γ(W, U) →+* Ks :=
  M.φ.comp (W.presheaf.germ U (genericPoint W) hη).hom

private theorem sectionsMap_injective (U : W.Opens) (hη : genericPoint W ∈ U) : Function.Injective (sectionsFunctionFieldMap M U hη) :=
  M.bij.1.comp (germ_injective_of_isIntegral W _ hη)

private theorem sectionsMap_restrict {U V : W.Opens} (h : V ≤ U) (hη : genericPoint W ∈ V) (a : Γ(W, U)) :
    sectionsFunctionFieldMap M V hη ((W.presheaf.map (homOfLE h).op).hom a) = sectionsFunctionFieldMap M U (h hη) a := by
  simp only [sectionsFunctionFieldMap, RingHom.comp_apply]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

private noncomputable def stalkFunctionFieldMap (x : W) : W.presheaf.stalk x →+* Ks := M.φ.comp (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom

private theorem stalkMap_germ_eq_sectionsMap (x : W) (U : W.Opens) (hx : x ∈ U) (a : Γ(W, U)) :
    stalkFunctionFieldMap M x ((W.presheaf.germ U x hx).hom a) = sectionsFunctionFieldMap M U (genericPoint_mem_of_mem hx) a := by
  simp only [stalkFunctionFieldMap, sectionsFunctionFieldMap, RingHom.comp_apply]
  rw [Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField, ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]

private theorem mem_stalkSubalgebra_iff {x : W} {y : Ks} : y ∈ M.stalkSubalgebra x ↔ ∃ z, stalkFunctionFieldMap M x z = y := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨z, rfl⟩ := hy; exact ⟨z, rfl⟩
    | algebraMap c => exact M.kin x c
    | add a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z + w, map_add _ _ _⟩
    | mul a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z * w, map_mul _ _ _⟩
  · rintro ⟨z, rfl⟩; exact Algebra.subset_adjoin ⟨z, rfl⟩

private theorem sectionsMap_mem_stalkSubalgebra {U : W.Opens} {x : W} (hx : x ∈ U) (a : Γ(W, U)) : sectionsFunctionFieldMap M U (genericPoint_mem_of_mem hx) a ∈ M.stalkSubalgebra x :=
  (mem_stalkSubalgebra_iff M).2 ⟨_, stalkMap_germ_eq_sectionsMap M x U hx a⟩

private theorem exists_mul_eq_of_mem_stalkSubalgebra {U : W.Opens} (hU : IsAffineOpen U) {x : W} (hx : x ∈ U) {r : Ks} (hr : r ∈ M.stalkSubalgebra x) :
    ∃ a b : Γ(W, U), IsUnit ((W.presheaf.germ U x hx).hom b) ∧ r * sectionsFunctionFieldMap M U (genericPoint_mem_of_mem hx) b = sectionsFunctionFieldMap M U (genericPoint_mem_of_mem hx) a := by
  obtain ⟨z, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hr
  have hL := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, b⟩, e⟩ := hL.toIsLocalizationMap.surj z
  have hb := hL.toIsLocalizationMap.map_units b
  have e' : z * (W.presheaf.germ U x hx).hom b = (W.presheaf.germ U x hx).hom a := e
  refine ⟨a, b, hb, ?_⟩
  rw [← stalkMap_germ_eq_sectionsMap M x U hx, ← stalkMap_germ_eq_sectionsMap M x U hx, ← map_mul, e']

private theorem inv_mem_stalkSubalgebra_of_isUnit_germ {U : W.Opens} {x : W} (hx : x ∈ U) {b : Γ(W, U)}
    (hb : IsUnit ((W.presheaf.germ U x hx).hom b)) : (sectionsFunctionFieldMap M U (genericPoint_mem_of_mem hx) b)⁻¹ ∈ M.stalkSubalgebra x := by
  obtain ⟨z, hz⟩ := hb.exists_right_inv
  refine (mem_stalkSubalgebra_iff M).2 ⟨z, ?_⟩
  have := congrArg (stalkFunctionFieldMap M x) hz
  rw [map_mul, map_one, stalkMap_germ_eq_sectionsMap] at this
  exact (inv_eq_of_mul_eq_one_right this).symm

private theorem sectionsMap_ne_zero_of_isUnit_germ {U : W.Opens} {x : W} (hx : x ∈ U) {b : Γ(W, U)}
    (hb : IsUnit ((W.presheaf.germ U x hx).hom b)) : sectionsFunctionFieldMap M U (genericPoint_mem_of_mem hx) b ≠ 0 := by
  intro h0
  have : b = 0 := sectionsMap_injective M U _ (h0.trans (map_zero _).symm)
  rw [this, map_zero] at hb
  exact not_isUnit_zero hb

private theorem isUnit_germ_of_inv_mem_stalkSubalgebra {U : W.Opens} (hU : IsAffineOpen U) {x : W} (hx : x ∈ U) {b : Γ(W, U)}
    (hb0 : sectionsFunctionFieldMap M U (genericPoint_mem_of_mem hx) b ≠ 0) (hb : (sectionsFunctionFieldMap M U (genericPoint_mem_of_mem hx) b)⁻¹ ∈ M.stalkSubalgebra x) :
    IsUnit ((W.presheaf.germ U x hx).hom b) := by
  obtain ⟨a, c, hc, e⟩ := exists_mul_eq_of_mem_stalkSubalgebra M hU hx hb
  have hca : c = a * b := sectionsMap_injective M U (genericPoint_mem_of_mem hx) (by
    rw [map_mul, ← e, mul_comm, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul])
  rw [hca, map_mul] at hc
  exact isUnit_of_mul_isUnit_right hc

private theorem exists_mul_eq_of_mem_localizationAt {A : Subalgebra vk.integer Ks} {p : Ideal A} (hp : p.IsPrime) {x : Ks}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : ∃ a b : A, b ∉ p ∧ x * b = a := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · have hb0 : (b : Ks) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
      exact ⟨1, b, hb, by rw [inv_mul_cancel₀ hb0]; rfl⟩
  | algebraMap c => exact ⟨algebraMap vk.integer A c, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, e⟩ := hx
    obtain ⟨a', b', hb', e'⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast; rw [← e, ← e']; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, e⟩ := hx
    obtain ⟨a', b', hb', e'⟩ := hy
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast; rw [← e, ← e']; ring

end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] (κ : O' ≃+* vk.integer)
  {W : Scheme.{u}} [IsIntegral W] (pW : W ⟶ Spec (CommRingCat.of O')) [LocallyOfFiniteType pW]
  {Ks : Type u} [Field Ks] [Algebra k Ks] (MW : ValuedFunctionFieldModel W vk Ks)

private theorem sectionsMap_appLE_eq_algebraMap (hfn : ∀ y : O', MW.baseFunction pW y = algebraMap k Ks (κ y : k)) {U : W.Opens} (hη : genericPoint W ∈ U)
    (y : O') : sectionsFunctionFieldMap MW U hη ((pW.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y)) =
      algebraMap vk.integer Ks (κ y) := by
  refine Eq.trans ?_ (hfn y)
  simp only [sectionsFunctionFieldMap, RingHom.comp_apply, Scheme.Hom.appLE, ValuedFunctionFieldModel.baseFunction]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

private theorem exists_invMem_subalgebra_le_away_sections (hfn : ∀ y : O', MW.baseFunction pW y = algebraMap k Ks (κ y : k)) {U : W.Opens} (hU : IsAffineOpen U) {w : W}
    (hwU : w ∈ U) (A' : Subalgebra vk.integer Ks) (hA'fg : A'.FG) (hA'T : A' ≤ MW.stalkSubalgebra w) :
    ∃ t ∈ invMemSubmonoid (MW.stalkSubalgebra w).toSubring (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).range, A'.toSubring ≤ away (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).range t := by
  classical
  have hconst : ∀ c : vk.integer, algebraMap vk.integer Ks c ∈ (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).range := fun c =>
    ⟨_, sectionsMap_appLE_eq_algebraMap κ pW MW hfn (genericPoint_mem_of_mem hwU) (κ.symm c) |>.trans (by rw [κ.apply_symm_apply])⟩
  obtain ⟨G, hG⟩ := hA'fg
  have hGT : ∀ x ∈ G, x ∈ MW.stalkSubalgebra w := fun x hx => hA'T (by rw [← hG]; exact Algebra.subset_adjoin hx)
  obtain ⟨t, ht, htG⟩ := exists_forall_mem_away_of_finset (R := (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).range) (invMemSubmonoid (MW.stalkSubalgebra w).toSubring _)
    (fun x hx => ⟨hx.1, hx.2.1⟩) G (fun x hx => by
      obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_stalkSubalgebra MW hU hwU (hGT x hx)
      exact ⟨_, ⟨a, rfl⟩, _, ⟨⟨b, rfl⟩, sectionsMap_ne_zero_of_isUnit_germ MW hwU hb, inv_mem_stalkSubalgebra_of_isUnit_germ MW hwU hb⟩, e⟩)
  refine ⟨t, ht, ?_⟩
  let Ct : Subalgebra vk.integer Ks :=
    { away (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).range t with algebraMap_mem' := fun c => le_away _ _ (hconst c) }
  have hle : Algebra.adjoin vk.integer (G : Set Ks) ≤ Ct := Algebra.adjoin_le (fun x hx => htG x hx)
  rw [hG] at hle
  exact fun x hx => hle hx

private theorem exists_invMem_sections_le_away_subalgebra (hfn : ∀ y : O', MW.baseFunction pW y = algebraMap k Ks (κ y : k)) {U : W.Opens} (hU : IsAffineOpen U) {w : W}
    (hwU : w ∈ U) (A' : Subalgebra vk.integer Ks) {𝔮 : Ideal A'} (h𝔮 : 𝔮.IsPrime) (hT : MW.stalkSubalgebra w = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' 𝔮) :
    ∃ σ ∈ invMemSubmonoid (MW.stalkSubalgebra w).toSubring A'.toSubring, (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).range ≤ away A'.toSubring σ := by
  classical
  have hft := pW.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of O'))) hU (show U ≤ pW ⁻¹ᵁ ⊤ from le_top)
  let β : O' →+* Γ(W, U) := (pW.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom
  have hβft : β.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of O')).hom.hom y, by simp⟩)
  letI : Algebra O' Γ(W, U) := β.toAlgebra
  obtain ⟨t₁, ht₁⟩ := (show Algebra.FiniteType O' Γ(W, U) from hβft).out
  obtain ⟨σ, hσ, hσG⟩ := exists_forall_mem_away_of_finset (R := A'.toSubring) (invMemSubmonoid (MW.stalkSubalgebra w).toSubring A'.toSubring)
    (fun x hx => ⟨hx.1, hx.2.1⟩) (t₁.image (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU))) (fun x hx => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      have hmem : sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' 𝔮 := by rw [← hT]; exact sectionsMap_mem_stalkSubalgebra MW hwU a
      obtain ⟨c, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt h𝔮 hmem
      have hb0 : (b : Ks) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact 𝔮.zero_mem)
      have hbT : (b : Ks)⁻¹ ∈ (MW.stalkSubalgebra w).toSubring := by
        rw [Subalgebra.mem_toSubring, hT]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      exact ⟨c, c.2, b, ⟨b.2, hb0, hbT⟩, e⟩)
  refine ⟨σ, hσ, ?_⟩
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ Algebra.adjoin O' (t₁ : Set Γ(W, U)) := by rw [ht₁]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hσG _ (Finset.mem_image_of_mem _ hx)
  | algebraMap y =>
    have e : sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) (algebraMap O' Γ(W, U) y) = algebraMap vk.integer Ks (κ y) :=
      sectionsMap_appLE_eq_algebraMap κ pW MW hfn (genericPoint_mem_of_mem hwU) y
    rw [e]; exact le_away _ _ (Subalgebra.algebraMap_mem A' (κ y))
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private theorem exists_affine_away_sections_eq_away_subalgebra (hfn : ∀ y : O', MW.baseFunction pW y = algebraMap k Ks (κ y : k)) (w : W) (A' : Subalgebra vk.integer Ks)
    (hA'fg : A'.FG) (hw : MW.stalkSubalgebra w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') :
    ∃ (U : W.Opens) (_ : IsAffineOpen U) (hwU : w ∈ U) (f₀ : Γ(W, U)) (u : A'),
      IsUnit ((W.presheaf.germ U w hwU).hom f₀) ∧ (u : Ks) ≠ 0 ∧ sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) f₀ ≠ 0 ∧
      away (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).range (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) f₀) = away A'.toSubring u := by
  obtain ⟨𝔮, h𝔮, hT⟩ := hw
  obtain ⟨U, hU, hwU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)
    (show w ∈ (⊤ : W.Opens) from trivial)
  have hU : IsAffineOpen U := hU
  have hA'T : A' ≤ MW.stalkSubalgebra w := by rw [hT]; intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨t, ht, h₂⟩ := exists_invMem_subalgebra_le_away_sections κ pW MW hfn hU hwU A' hA'fg hA'T
  obtain ⟨σ, hσ, h₁⟩ := exists_invMem_sections_le_away_subalgebra κ pW MW hfn hU hwU A' h𝔮 hT
  obtain ⟨d, hdB, a, ha, m, n, hd, hta, hC⟩ := exists_away_mul_eq_away_mul ht.1 hσ.1 ht.2.1 hσ.2.1 h₂ h₁
  obtain ⟨t₀, rfl⟩ := RingHom.mem_range.1 ht.1
  obtain ⟨d₀, rfl⟩ := RingHom.mem_range.1 hdB
  have hf₀ψ : sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) (t₀ * d₀) = sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) t₀ * sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) d₀ := map_mul _ _ _
  have hf₀0 : sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) (t₀ * d₀) ≠ 0 := by
    rw [hf₀ψ, ← hd]; exact mul_ne_zero ht.2.1 (mul_ne_zero hσ.2.1 (pow_ne_zero _ ht.2.1))
  have hσa0 : σ * a ≠ 0 := by rw [← hta]; exact mul_ne_zero hσ.2.1 (mul_ne_zero ht.2.1 (pow_ne_zero _ hσ.2.1))
  refine ⟨U, hU, hwU, t₀ * d₀, ⟨σ * a, mul_mem hσ.1 ha⟩, ?_, hσa0, hf₀0, by rw [hf₀ψ]; exact hC⟩
  refine isUnit_germ_of_inv_mem_stalkSubalgebra MW hU hwU hf₀0 ?_
  have e : (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) (t₀ * d₀))⁻¹ = (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) t₀)⁻¹ ^ (m + 1) * σ⁻¹ := by
    rw [hf₀ψ, ← hd, mul_inv, mul_inv, inv_pow]; ring
  rw [e]
  exact mul_mem (pow_mem ht.2.2 _) hσ.2.2

end

theorem existsEtaleOpenOfEtaleOverStandardModel : ExistsEtaleOpenOfEtaleOverStandardModel.{u} := by
  intro k _ vk O' _ _ _ κ W _ pW _ Ks _ _ MW ϖ' hfn w A' hA'fg hEt hw
  obtain ⟨r, s, φ, hφ⟩ := hEt
  obtain ⟨U, hU, hwU, f₀, u, hunit, hu0, hf₀0, hC⟩ := exists_affine_away_sections_eq_away_subalgebra κ pW MW hfn w A' hA'fg hw
  have hwV : w ∈ W.basicOpen f₀ := (W.mem_basicOpen f₀ w hwU).2 hunit
  have hV : IsAffineOpen (W.basicOpen f₀) := hU.basicOpen f₀
  have hηV : genericPoint W ∈ W.basicOpen f₀ := genericPoint_mem_of_mem hwV
  let C : Subring Ks := away (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).range (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU) f₀)
  letI iU : Algebra Γ(W, U) C :=
    ((sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)).codRestrict C (fun x => le_away _ _ ⟨x, rfl⟩)).toAlgebra
  have hlocU : IsLocalization.Away f₀ C :=
    isLocalization_away_of_injective (sectionsFunctionFieldMap MW U (genericPoint_mem_of_mem hwU)) (sectionsMap_injective MW U _) _ (fun x => RingHom.mem_range) f₀ hf₀0 C rfl
      (fun _ => rfl)
  have : IsLocalization.Away f₀ Γ(W, W.basicOpen f₀) := hU.isLocalization_basicOpen f₀
  let eA : Γ(W, W.basicOpen f₀) ≃ₐ[Γ(W, U)] C := IsLocalization.algEquiv (Submonoid.powers f₀) Γ(W, W.basicOpen f₀) C
  have hψe : ∀ x : Γ(W, W.basicOpen f₀), sectionsFunctionFieldMap MW _ hηV x = ((eA x : C) : Ks) := by
    have hext := IsLocalization.ringHom_ext (Submonoid.powers f₀) (S := Γ(W, W.basicOpen f₀)) (j := sectionsFunctionFieldMap MW _ hηV)
      (k := C.subtype.comp eA.toRingEquiv.toRingHom) (RingHom.ext fun b => by
        simp only [RingHom.comp_apply]
        rw [show algebraMap Γ(W, U) Γ(W, W.basicOpen f₀) b = (W.presheaf.map (homOfLE (W.basicOpen_le f₀)).op).hom b
          from rfl, sectionsMap_restrict]
        show _ = ((eA (algebraMap Γ(W, U) Γ(W, W.basicOpen f₀) b) : C) : Ks)
        rw [AlgEquiv.commutes]; rfl)
    exact fun x => RingHom.congr_fun hext x
  letI iA : Algebra A' C := ((A'.val : A' →+* Ks).codRestrict C (fun x => by
    rw [show C = away A'.toSubring u from hC]; exact le_away _ _ x.2)).toAlgebra
  have hlocA : IsLocalization.Away u C :=
    isLocalization_away_of_injective (A'.val : A' →+* Ks) Subtype.val_injective A'.toSubring
      (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩) u hu0 C hC (fun _ => rfl)
  have hEtA : (algebraMap A' C).Etale := RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway u)
  let θ : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ' →+* Γ(W, W.basicOpen f₀) :=
    eA.toRingEquiv.symm.toRingHom.comp ((algebraMap A' C).comp (φ.toRingHom.comp (standardModelEquiv κ r s ϖ').toRingHom))
  have hθ : θ.Etale :=
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.stableUnderComposition _ _
        (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective (standardModelEquiv κ r s ϖ').bijective) hφ) hEtA)
      (RingHom.Etale.of_bijective eA.toRingEquiv.symm.bijective)
  have hSθ : Etale (Spec.map (CommRingCat.ofHom θ)) := HasRingHomProperty.Spec_iff.2 hθ
  refine ⟨W.basicOpen f₀, r, s, hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom θ), hwV, inferInstance, ?_⟩
  have hring : CommRingCat.ofHom (algebraMap O' (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ')) ≫ CommRingCat.ofHom θ =
      (Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ pW.appLE ⊤ (W.basicOpen f₀) le_top := by
    refine CommRingCat.hom_ext (RingHom.ext fun y => sectionsMap_injective MW _ hηV ?_)
    have hl : sectionsFunctionFieldMap MW _ hηV (θ (algebraMap O' _ y)) = algebraMap vk.integer Ks (κ y) := by
      rw [hψe]
      show ((eA (eA.toRingEquiv.symm (algebraMap A' C (φ (standardModelEquiv κ r s ϖ' (algebraMap O' _ y))))) : C) : Ks) = _
      erw [RingEquiv.apply_symm_apply]
      rw [standardModelEquiv_algebraMap, AlgHom.commutes]
      rfl
    exact hl.trans (sectionsMap_appLE_eq_algebraMap κ pW MW hfn hηV y).symm
  have hι : (W.basicOpen f₀).ι = hV.isoSpec.hom ≫ hV.fromSpec := by rw [← hV.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [hι, Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec pW (isAffineOpen_top _) hV le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp, hring]

end Desingularization.SemistableReduction.LevelIdeals.StalkSubalgebra
