import Desingularization.SemistableReduction.GoodModels.KummerBaseChange
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.StalkSubalgebra

open AlgebraicGeometry CategoryTheory Opposite
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.SectionsAndPoints

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem genericPoint_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

end

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
  (M : ValuedFunctionFieldModel S vk K)

noncomputable def ψ (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) hη).hom

theorem stalkToField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    Desingularization.SemistableReduction.NormalizedBlowups.StalkSubalgebra.stalkToField M x ((S.presheaf.germ U x hx).hom a) = ψ M U (genericPoint_mem hx) a := by
  simp only [Desingularization.SemistableReduction.NormalizedBlowups.StalkSubalgebra.stalkToField, ψ, RingHom.comp_apply]
  rw [Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ]

theorem sectionMap_injective (U : S.Opens) (hη : genericPoint S ∈ U) : Function.Injective (ψ M U hη) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hη)

theorem sectionMap_ne_zero {U : S.Opens} (hη : genericPoint S ∈ U) {b : Γ(S, U)} (hb : b ≠ 0) : ψ M U hη b ≠ 0 :=
  fun h => hb (sectionMap_injective M U hη (h.trans (map_zero _).symm))

theorem sectionMap_restrict {U V : S.Opens} (h : V ≤ U) (hη : genericPoint S ∈ V) (a : Γ(S, U)) :
    ψ M V hη ((S.presheaf.map (homOfLE h).op).hom a) = ψ M U (h hη) a := by
  simp only [ψ, RingHom.comp_apply]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

theorem mem_point {x : S} {y : K} : y ∈ M.stalkSubalgebra x ↔ ∃ z, Desingularization.SemistableReduction.NormalizedBlowups.StalkSubalgebra.stalkToField M x z = y := by
  rw [Desingularization.SemistableReduction.NormalizedBlowups.StalkSubalgebra.stalkSubalgebra_eq_stalkImage]
  rfl

theorem sectionMap_mem_point {U : S.Opens} {x : S} (hx : x ∈ U) (a : Γ(S, U)) : ψ M U (genericPoint_mem hx) a ∈ M.stalkSubalgebra x :=
  (mem_point M).2 ⟨_, stalkToField_germ M x U hx a⟩

variable (hkG : ∀ c : vk.integer, ∃ a : Γ(S, ⊤),
  M.φ ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom a) = algebraMap k K (c : k))
include hkG

theorem algebraMap_mem_range_sectionMap (U : S.Opens) (hη : genericPoint S ∈ U) (c : vk.integer) :
    algebraMap k K c ∈ (ψ M U hη).range := by
  obtain ⟨a, ha⟩ := hkG c
  rw [← ha]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom a, ?_⟩
  rw [sectionMap_restrict M le_top hη]
  rfl

noncomputable def A (U : S.Opens) (hη : genericPoint S ∈ U) : Subalgebra vk.integer K :=
  { (ψ M U hη).range with algebraMap_mem' := algebraMap_mem_range_sectionMap M hkG U hη }

theorem mem_sectionSubalgebra {U : S.Opens} {hη : genericPoint S ∈ U} {y : K} : y ∈ A M hkG U hη ↔ ∃ a, ψ M U hη a = y :=
  Iff.rfl

theorem sectionSubalgebra_le_point {U : S.Opens} {x : S} (hx : x ∈ U) : A M hkG U (genericPoint_mem hx) ≤ M.stalkSubalgebra x := by
  rintro y ⟨a, rfl⟩
  exact sectionMap_mem_point M hx a

noncomputable def eU (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) ≃+* A M hkG U hη :=
  RingEquiv.ofBijective ((ψ M U hη).codRestrict (A M hkG U hη) (fun a => ⟨a, rfl⟩))
    ⟨fun _ _ h => sectionMap_injective M U hη (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

theorem coe_sectionEquiv_apply (U : S.Opens) (hη : genericPoint S ∈ U) (a : Γ(S, U)) :
    ((eU M hkG U hη a : A M hkG U hη) : K) = ψ M U hη a := rfl

end

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]

theorem le_localizationAt (B : Subalgebra vk.integer K) (p : Ideal B) : B ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B p :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_notMem {B : Subalgebra vk.integer K} {p : Ideal B} {b : B} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt {B : Subalgebra vk.integer K} {p : Ideal B} (hp : p.IsPrime) {x : K} :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B p ↔ ∃ a b : B, b ∉ p ∧ x = a / b := by
  have h1 : (1 : B) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap vk.integer B r, 1, h1, by simp⟩
    | add x y _ _ ha hb =>
      obtain ⟨a, s, hs, rfl⟩ := ha
      obtain ⟨b, t, ht, rfl⟩ := hb
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_notMem hs) (coe_ne_zero_of_notMem ht)]⟩
    | mul x y _ _ ha hb =>
      obtain ⟨a, s, hs, rfl⟩ := ha
      obtain ⟨b, t, ht, rfl⟩ := hb
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt B p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

end

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
  (M : ValuedFunctionFieldModel S vk K)
  (hkG : ∀ c : vk.integer, ∃ a : Γ(S, ⊤),
    M.φ ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom a) = algebraMap k K (c : k))
  {U : S.Opens} (hU : IsAffineOpen U)

omit [IsIntegral S] in
include hU in
theorem fromSpec_mem (y : PrimeSpectrum Γ(S, U)) : hU.fromSpec y ∈ U :=
  hU.range_fromSpec.subset ⟨y, rfl⟩

include hU in
theorem exists_mul_sectionMap_eq_of_mem_point (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {r : K}
    (hr : r ∈ M.stalkSubalgebra (hU.fromSpec y)) :
    ∃ a b, b ∉ y.asIdeal ∧ r * ψ M U (genericPoint_mem hy) b = ψ M U (genericPoint_mem hy) a := by
  obtain ⟨z, rfl⟩ := (mem_point M).1 hr
  have hL := hU.isLocalization_stalk' y hy
  obtain ⟨⟨a, b⟩, e⟩ := hL.toIsLocalizationMap.surj z
  have e' : z * (S.presheaf.germ U _ hy).hom b = (S.presheaf.germ U _ hy).hom a := e
  refine ⟨a, b, b.2, ?_⟩
  rw [← stalkToField_germ M _ U hy, ← stalkToField_germ M _ U hy, ← map_mul, e']

include hU in
theorem inv_sectionMap_mem_point (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {b : Γ(S, U)} (hb : b ∉ y.asIdeal) :
    (ψ M U (genericPoint_mem hy) b)⁻¹ ∈ M.stalkSubalgebra (hU.fromSpec y) := by
  have hL := hU.isLocalization_stalk' y hy
  have hu : IsUnit ((S.presheaf.germ U _ hy).hom b) := hL.toIsLocalizationMap.map_units ⟨b, hb⟩
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine (mem_point M).2 ⟨w, ?_⟩
  have := congrArg (Desingularization.SemistableReduction.NormalizedBlowups.StalkSubalgebra.stalkToField M _) hw
  rw [map_mul, map_one, stalkToField_germ] at this
  exact (inv_eq_of_mul_eq_one_right this).symm

theorem point_eq_localizationAt (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) :
    M.stalkSubalgebra (hU.fromSpec y) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (A M hkG U (genericPoint_mem hy))
      (y.asIdeal.comap (eU M hkG U (genericPoint_mem hy)).symm) := by
  ext r
  rw [mem_localizationAt (Ideal.comap_isPrime _ _)]
  constructor
  · intro hr
    obtain ⟨a, b, hb, e⟩ := exists_mul_sectionMap_eq_of_mem_point M hU y hy hr
    refine ⟨eU M hkG U _ a, eU M hkG U _ b, by simpa [Ideal.mem_comap] using hb, ?_⟩
    have hb0 : b ≠ 0 := fun h => hb (h ▸ y.asIdeal.zero_mem)
    rw [coe_sectionEquiv_apply, coe_sectionEquiv_apply, ← e, mul_div_cancel_right₀ _ (sectionMap_ne_zero M _ hb0)]
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : (eU M hkG U (genericPoint_mem hy)).symm b ∉ y.asIdeal := hb
    have h1 : ((b : A M hkG U (genericPoint_mem hy)) : K) = ψ M U (genericPoint_mem hy) ((eU M hkG U (genericPoint_mem hy)).symm b) := by
      rw [← coe_sectionEquiv_apply M hkG, RingEquiv.apply_symm_apply]
    rw [div_eq_mul_inv, h1]
    exact mul_mem (sectionSubalgebra_le_point M hkG (fromSpec_mem hU y) a.2) (inv_sectionMap_mem_point M hU y hy hb')

include hU in
theorem point_mem_spec {x : S} (hx : x ∈ U) : M.stalkSubalgebra x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (A M hkG U (genericPoint_mem hx)) := by
  have key : ∀ z (hz : z ∈ U), z = x → M.stalkSubalgebra z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (A M hkG U (genericPoint_mem hz)) →
      M.stalkSubalgebra x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (A M hkG U (genericPoint_mem hx)) := by
    rintro z hz rfl h
    exact h
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  exact key _ hy (hU.fromSpec_primeIdealOf ⟨x, hx⟩) ⟨_, Ideal.comap_isPrime _ _, point_eq_localizationAt M hkG hU _ hy⟩

include hU in
theorem exists_point_eq_of_mem_spec (hη : genericPoint S ∈ U) {R : Subalgebra vk.integer K}
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (A M hkG U hη)) : ∃ x ∈ U, M.stalkSubalgebra x = R := by
  obtain ⟨P, hP, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨P.comap (eU M hkG U hη), Ideal.comap_isPrime _ _⟩
  refine ⟨hU.fromSpec y, fromSpec_mem hU y, ?_⟩
  rw [point_eq_localizationAt M hkG hU y (fromSpec_mem hU y)]
  have : y.asIdeal.comap (eU M hkG U hη).symm = P := by
    ext b
    show (eU M hkG U hη).symm b ∈ P.comap (eU M hkG U hη) ↔ b ∈ P
    rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
  exact congrArg _ this

include hU in

theorem mem_span_of_local (hη : genericPoint S ∈ U) {T : Set K} {r : K}
    (h : ∀ x, x ∈ U → r ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (M.stalkSubalgebra x) T) : r ∈ Submodule.span (A M hkG U hη) T := by
  set N := Submodule.span (A M hkG U hη) T
  let c : Ideal Γ(S, U) :=
    { carrier := {b | ψ M U hη b * r ∈ N}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, add_mul] at *
        exact N.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_assoc] at *
        exact N.smul_mem (⟨ψ M U hη a, ⟨a, rfl⟩⟩ : A M hkG U hη) hb }
  by_contra hr
  have hc : c ≠ ⊤ := fun e => hr (by
    have h1 : (1 : Γ(S, U)) ∈ c := e ▸ Submodule.mem_top
    simpa [c] using h1)
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal c hc
  let y : PrimeSpectrum Γ(S, U) := ⟨m, hm.isPrime⟩
  have hy : hU.fromSpec y ∈ U := fromSpec_mem hU y
  have h1m : (1 : Γ(S, U)) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have key : ∀ w ∈ Submodule.span (M.stalkSubalgebra (hU.fromSpec y)) T, ∃ b ∉ m, ψ M U hη b * w ∈ N := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht => exact ⟨1, h1m, by simpa using Submodule.subset_span ht⟩
    | zero => exact ⟨1, h1m, by simp⟩
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁, e₁⟩ := ih₁
      obtain ⟨b₂, hb₂, e₂⟩ := ih₂
      refine ⟨b₁ * b₂, fun h => (hm.isPrime.mem_or_mem h).elim hb₁ hb₂, ?_⟩
      have : ψ M U hη (b₁ * b₂) * (w₁ + w₂) =
          ψ M U hη b₂ * (ψ M U hη b₁ * w₁) + ψ M U hη b₁ * (ψ M U hη b₂ * w₂) := by
        rw [map_mul]; ring
      rw [this]
      exact N.add_mem (N.smul_mem (⟨_, ⟨b₂, rfl⟩⟩ : A M hkG U hη) e₁)
        (N.smul_mem (⟨_, ⟨b₁, rfl⟩⟩ : A M hkG U hη) e₂)
    | smul s w _ ih =>
      obtain ⟨b, hb, e⟩ := ih
      obtain ⟨a', b', hb', e'⟩ := exists_mul_sectionMap_eq_of_mem_point M hU y hy s.2
      refine ⟨b' * b, fun h => (hm.isPrime.mem_or_mem h).elim hb' hb, ?_⟩
      have : ψ M U hη (b' * b) * (s • w) = ψ M U hη a' * (ψ M U hη b * w) := by
        rw [map_mul, ← e', Subalgebra.smul_def]
        ring
      rw [this]
      exact N.smul_mem (⟨_, ⟨a', rfl⟩⟩ : A M hkG U hη) e
  obtain ⟨b, hb, hbr⟩ := key r (h _ hy)
  exact hb (hcm hbr)

include hU in

theorem isAffineChart_sectionSubalgebra (hη : genericPoint S ∈ U) {O' : Type u} [CommRing O'] (κ' : O' ≃+* vk.integer)
    (σ : O' →+* Γ(S, U)) (hσ : ∀ y, ψ M U hη (σ y) = algebraMap k K (κ' y : k)) (hft : σ.FiniteType)
    (hnor : ∀ x ∈ U, IsIntegrallyClosed (S.presheaf.stalk x)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (A M hkG U hη) := by
  have : Nonempty U := ⟨⟨genericPoint S, hη⟩⟩
  have hfr := functionField_isFractionRing_of_isAffineOpen S U hU
  refine ⟨?_, ?_, ?_⟩
  · algebraize [σ]
    obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra O' Γ(S, U)).FG)
    classical
    refine ⟨s.image (ψ M U hη), le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨b, -, rfl⟩ := hx
      exact ⟨b, rfl⟩
    · rintro _ ⟨b, rfl⟩
      have hb : b ∈ Algebra.adjoin O' (s : Set Γ(S, U)) := by rw [hs]; trivial
      induction hb using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (by simp; exact ⟨x, hx, rfl⟩)
      | algebraMap y =>
        have : ψ M U hη (algebraMap O' Γ(S, U) y) = algebraMap vk.integer K (κ' y) := hσ y
        rw [this]
        exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · intro x
    obtain ⟨f, rfl⟩ := M.bij.2 x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective Γ(S, U) f
    refine ⟨ψ M U hη a, ⟨a, rfl⟩, ψ M U hη b, ⟨b, rfl⟩, sectionMap_ne_zero M hη (nonZeroDivisors.ne_zero hb), ?_⟩
    rw [map_div₀]
    rfl
  · have hΓ : IsIntegrallyClosed Γ(S, U) := by
      refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
      let y : PrimeSpectrum Γ(S, U) := ⟨p, hp.isPrime⟩
      have hy := fromSpec_mem hU y
      have := hnor _ hy
      let _ := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hU.fromSpec y, hy⟩
      have hL : IsLocalization p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) := hU.isLocalization_stalk' y hy
      exact IsIntegrallyClosed.of_equiv
        (IsLocalization.algEquiv p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime p)).toRingEquiv
    intro x hx
    let e := eU M hkG U hη
    let φe := RingEquiv.ofBijective M.φ M.bij
    have hcomp : (algebraMap Γ(S, U) S.functionField).comp (e.symm : A M hkG U hη →+* Γ(S, U)) =
        (φe.symm : K →+* S.functionField).comp (algebraMap (A M hkG U hη) K) := by
      ext a
      apply φe.injective
      simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.apply_symm_apply]
      show ψ M U hη (e.symm a) = _
      rw [← coe_sectionEquiv_apply M hkG, RingEquiv.apply_symm_apply]
      rfl
    have hint := IsIntegral.map_of_comp_eq (e.symm : A M hkG U hη →+* Γ(S, U)) (φe.symm : K →+* S.functionField)
      hcomp hx
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨b, ?_⟩
    have := congrArg φe hb
    exact this.trans (φe.apply_symm_apply x)

end

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
  (M : ValuedFunctionFieldModel S vk K) {O' : Type u} [CommRing O'] (pv : S ⟶ Spec (CommRingCat.of O')) (κ' : O' ≃+* vk.integer)
  (hfn : ∀ y : O', M.baseFunction pv y = algebraMap k K (κ' y : k))
include hfn

theorem exists_globalSection_map_eq_algebraMap : ∀ c : vk.integer, ∃ a : Γ(S, ⊤),
    M.φ ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom a) = algebraMap k K (c : k) := fun c =>
  ⟨pv.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom (κ'.symm c)), by
    have := hfn (κ'.symm c)
    rw [RingEquiv.apply_symm_apply] at this
    exact this⟩

theorem sectionMap_appLE (U : S.Opens) (hη : genericPoint S ∈ U) (y : O') :
    ψ M U hη (((Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ pv.appLE ⊤ U le_top).hom y) =
      algebraMap k K (κ' y : k) := by
  rw [← hfn y]
  simp only [ψ, ValuedFunctionFieldModel.baseFunction, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [TopCat.Presheaf.germ_res_apply]
  rfl

end

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
  (M : ValuedFunctionFieldModel S vk K)

theorem map_toFunctionField_germ (y : S) (V : S.Opens) (hy : y ∈ V) (a : Γ(S, V)) :
    M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField y).hom ((S.presheaf.germ V y hy).hom a)) = ψ M V (genericPoint_mem hy) a := by
  simp only [ψ, RingHom.comp_apply]
  rw [Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ]

theorem mem_span_ideal (I : S.IdealSheafData) (U V : S.affineOpens) (y : S) (hyU : y ∈ U.1) (hyV : y ∈ V.1)
    {a : Γ(S, V.1)} (ha : a ∈ I.ideal V) :
    ψ M V.1 (genericPoint_mem hyV) a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (M.stalkSubalgebra y) (ψ M U.1 (genericPoint_mem hyU) '' I.ideal U) := by
  obtain ⟨f, g, hfg, hyf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 y ⟨hyU, hyV⟩
  let W : S.affineOpens := S.affineBasicOpen f
  have hWU : W ≤ U := S.basicOpen_le f
  have hWV : W ≤ V := by
    show S.basicOpen f ≤ V.1
    rw [hfg]
    exact S.basicOpen_le g
  have hyW : y ∈ W.1 := hyf
  have h1 : (S.presheaf.map (homOfLE hWV).op).hom a ∈ I.ideal W := I.ideal_le_comap_ideal hWV ha
  rw [← I.map_ideal hWU] at h1
  have h2 : ψ M V.1 (genericPoint_mem hyV) a = ψ M W.1 (genericPoint_mem hyW) ((S.presheaf.map (homOfLE hWV).op).hom a) :=
    (sectionMap_restrict M hWV (genericPoint_mem hyW) a).symm
  rw [h2]
  have key : ∀ b ∈ Ideal.span ((S.presheaf.map (homOfLE hWU).op).hom '' (I.ideal U : Set Γ(S, U.1))),
      ψ M W.1 (genericPoint_mem hyW) b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (M.stalkSubalgebra y) (ψ M U.1 (genericPoint_mem hyU) '' I.ideal U) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      have e := sectionMap_restrict M (show S.basicOpen f ≤ U.1 from S.basicOpen_le f) (genericPoint_mem hyW) c
      erw [e]
      exact Submodule.subset_span ⟨c, hc, rfl⟩
    | zero => erw [map_zero]; exact zero_mem _
    | add x z _ _ hx hz => erw [map_add]; exact add_mem hx hz
    | smul c x _ hx =>
      erw [smul_eq_mul, map_mul]
      have hc : ψ M W.1 (genericPoint_mem hyW) c ∈ M.stalkSubalgebra y := sectionMap_mem_point M hyW c
      exact Submodule.smul_mem _ (⟨_, hc⟩ : M.stalkSubalgebra y) hx
  exact key _ h1

theorem idealOfIdealSheaf_point_eq_span (hinj : ∀ x y : S, M.stalkSubalgebra x = M.stalkSubalgebra y → x = y) (I : S.IdealSheafData) (U : S.affineOpens) (y : S)
    (hy : y ∈ U.1) :
    M.idealOfIdealSheaf I (M.stalkSubalgebra y) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (M.stalkSubalgebra y) (ψ M U.1 (genericPoint_mem hy) '' I.ideal U) := by
  ext f
  constructor
  · rintro ⟨x, hx, hf⟩
    obtain rfl := hinj x y hx
    refine (Submodule.span_le.mpr ?_) hf
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨V, hxV, a, ha, rfl⟩ := hz
    rw [map_toFunctionField_germ M x V.1 hxV a]
    exact mem_span_ideal M I U V x hy hxV ha
  · intro hf
    refine ⟨y, rfl, (Submodule.span_mono ?_) hf⟩
    rintro _ ⟨a, ha, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨U, hy, a, ha, map_toFunctionField_germ M y U.1 hy a⟩

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.SectionsAndPoints
