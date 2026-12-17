import Desingularization.SemistableReduction.GoodModels.GoodModelOfScheme
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.SmoothGenericFiberEtaleChart
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.SmoothGenericFiberDescent
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.PerfectFieldNormalization.SmoothDescent
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtPoint

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_coe_iff_isUnit (R : Subalgebra vk.integer K) (x : R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x : K) ↔ IsUnit x := by
  rw [Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨x.2, h.1, h.2⟩⟩

theorem dominates_trans {O R R₀ : Subalgebra vk.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R)
    (h' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R₀ :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem exists_valuationSubalgebra_dominates (S : Subalgebra vk.integer K)
    (hadd : ∀ x y, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    ∃ V : Subalgebra vk.integer K, (∀ x : K, x ∈ V ∨ x⁻¹ ∈ V) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates V S := by
  have hloc : IsLocalRing S.toSubring := by
    refine IsLocalRing.of_nonunits_add fun a b ha hb hu => ?_
    have ha' : (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := ⟨a.2, fun h => ha ((isUnitIn_coe_iff_isUnit S ⟨a, a.2⟩).mp h)⟩
    have hb' : (b : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := ⟨b.2, fun h => hb ((isUnitIn_coe_iff_isUnit S ⟨b, b.2⟩).mp h)⟩
    exact (hadd _ _ ha' hb').2 ((isUnitIn_coe_iff_isUnit S ⟨a + b, (a + b).2⟩).mpr hu)
  obtain ⟨B, hle, hlh⟩ := (LocalSubring.mk S.toSubring).exists_le_valuationSubring
  let V : Subalgebra vk.integer K :=
    { B.toSubring with
      algebraMap_mem' := fun c => hle (S.algebraMap_mem c) }
  refine ⟨V, fun x => B.mem_or_inv_mem x, fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
  have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) :=
    (isUnitIn_coe_iff_isUnit V ⟨x, hle hx.1⟩).mp hu
  have := (IsLocalHom.map_nonunit (f := Subring.inclusion hle) _ hu')
  exact (isUnitIn_coe_iff_isUnit S ⟨x, hx.1⟩).mpr this

theorem zero_mem_nonunits (S : Subalgebra vk.integer K) : (0 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S :=
  ⟨S.zero_mem, fun h => h.2.1 rfl⟩

theorem mul_mem_nonunits {S : Subalgebra vk.integer K} {c x : K} (hc : c ∈ S) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    c * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
  refine ⟨S.mul_mem hc hx.1, fun ⟨_, h0, hi⟩ => hx.2 ⟨hx.1, right_ne_zero_of_mul h0, ?_⟩⟩
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h0
  have : x⁻¹ = c * (c * x)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [this]; exact S.mul_mem hc hi

theorem isUnitIn_mul {S : Subalgebra vk.integer K} {x y : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x) (hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S y) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x * y) := by
  refine ⟨S.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]; exact S.mul_mem hx.2.2 hy.2.2

theorem isUnitIn_of_not_mem_nonunits {S : Subalgebra vk.integer K} {x : K} (hx : x ∈ S) (h : x ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x := by
  by_contra hu; exact h ⟨hx, hu⟩

theorem add_mem_nonunitsIn_of_mem_of_isVariety {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) {S : Subalgebra vk.integer K}
    (hS : S ∈ W) : ∀ x y, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
  obtain ⟨⟨sA, -, -, -, hWe⟩, -⟩ := hW
  rw [hWe] at hS
  obtain ⟨A, -, P, hP, rfl⟩ := Set.mem_iUnion₂.1 hS
  exact fun x y hx hy => RestrictedLocalization.add_mem_nonunitsIn_localizationAt hP hx hy

def nonunitsIdeal (S T : Subalgebra vk.integer K) (hTS : ∀ t ∈ T, t ∈ S)
    (hadd : ∀ x y, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : Ideal T where
  carrier := {t : T | (t : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S}
  add_mem' := fun ha hb => hadd _ _ ha hb
  zero_mem' := zero_mem_nonunits S
  smul_mem' := fun c _ hx => mul_mem_nonunits (hTS _ c.2) hx

theorem nonunitsIdeal_isPrime (S T : Subalgebra vk.integer K) (hTS : ∀ t ∈ T, t ∈ S)
    (hadd : ∀ x y, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    (nonunitsIdeal S T hTS hadd).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : T) ∈ nonunitsIdeal S T hTS hadd := by rw [h]; trivial
    exact h1.2 ⟨S.one_mem, one_ne_zero, by simp⟩
  · by_contra hn
    push Not at hn
    have ha := isUnitIn_of_not_mem_nonunits (hTS _ a.2) hn.1
    have hb := isUnitIn_of_not_mem_nonunits (hTS _ b.2) hn.2
    exact hab.2 (by simpa using isUnitIn_mul ha hb)

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def subfieldToSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField)
    (hE : ∀ e : L.E, algebraMap L.E L.FormField e ∈ S) : L.E →+* S :=
  (algebraMap L.E L.FormField).codRestrict S hE

theorem formallySmooth_subfieldToSubalgebra (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (hF : IsFunctionField g K)
    (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X)
    (hH : ∀ R ∈ X, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) (S : Subalgebra L.valuation.integer L.FormField) (hS : S ∈ s.𝒳)
    (hE : ∀ e : L.E, algebraMap L.E L.FormField e ∈ S) : (subfieldToSubalgebra L S hE).FormallySmooth := by
  obtain ⟨R, hRX, hSR⟩ := s.loc S hS
  obtain ⟨sc, -, hch, hXeq⟩ := s.cov
  have hRX' : R ∈ ⋃ A ∈ sc, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := hXeq ▸ hRX
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRX'
  have hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by
    rw [hXeq]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  obtain ⟨hAc, hAl⟩ := hch A hA
  have hsm := smoothGenericFiberDescendsToLevel_of_smoothDescends smooth_descends_along_fieldExtension kk g K L A hF hAc hAl
    (smoothGenericFiberOfGoodHorizontal kk g K A hF hAc (fun R' hR' hv => hH R' (hAX hR') hv))
  obtain ⟨hTc, hTX⟩ := s.chart A hAc hAX hAl
  obtain ⟨p, -, rfl⟩ := hRA
  have hTS : ∀ t ∈ L.restrictSubalgebra A, t ∈ S := by
    intro t ht; rw [hSR]; exact RestrictedLocalization.mem_localizationAt_of_mem p ht
  have hadd := add_mem_nonunitsIn_of_mem_of_isVariety s.var hS
  set q := nonunitsIdeal S (L.restrictSubalgebra A) hTS hadd
  have hq : q.IsPrime := nonunitsIdeal_isPrime S (L.restrictSubalgebra A) hTS hadd
  have hS₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) q ∈ s.𝒳 := hTX ⟨q, hq, rfl⟩
  have hunit : ∀ b : L.restrictSubalgebra A, b ∉ q → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (b : L.FormField) := fun b hb =>
    isUnitIn_of_not_mem_nonunits (hTS _ b.2) hb
  have hle : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) q ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hTS x hx
    · exact (hunit b hb).2.2
  have hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) q) := by
    refine ⟨hle, fun z hz => ⟨hle hz.1, fun hu => hz.2 ?_⟩⟩
    obtain ⟨a, b, hb, h⟩ := RestrictedLocalization.exists_mul_eq_of_mem_localizationAt hq hz.1
    have ha : a ∉ q := fun ha => ha.2 (by rw [← h]; exact isUnitIn_mul hu (hunit b hb))
    refine ⟨hz.1, hu.2.1, ?_⟩
    have hb0 : (b : L.FormField) ≠ 0 := (hunit b hb).2.1
    have : z⁻¹ = (b : L.FormField) * (a : L.FormField)⁻¹ := by rw [← h]; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ (RestrictedLocalization.mem_localizationAt_of_mem q b.2) (RestrictedLocalization.inv_mem_localizationAt ha)
  obtain ⟨V, hval, hVS⟩ := exists_valuationSubalgebra_dominates S hadd
  have heq : S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) q :=
    s.var.2 S hS _ hS₀ V hval hVS (dominates_trans hVS hdom)
  set B := Algebra.adjoin L.E (L.restrictSubalgebra A : Set L.FormField)
  have hBS : ∀ b ∈ B, b ∈ S := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact hTS x hx
    | algebraMap e => exact hE e
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | mul x y _ _ hx hy => exact S.mul_mem hx hy
  let φB : B →+* S := (B.val.toRingHom).codRestrict S fun b => hBS _ b.2
  letI : CommRing S := S.toCommRing
  letI : CommRing B := B.toCommRing
  letI aBS : Algebra B S := φB.toAlgebra
  letI aES : Algebra L.E S := (subfieldToSubalgebra L S hE).toAlgebra
  let aEB : Algebra L.E B := B.algebra
  letI : @IsScalarTower L.E B S aEB.toSMul aBS.toSMul aES.toSMul :=
    @IsScalarTower.of_algebraMap_eq L.E B S inferInstance B.toCommSemiring S.toSemiring
      aEB aBS aES (fun _ => Subtype.ext rfl)
  let M : Submonoid B := (IsUnit.submonoid S).comap φB
  have : IsLocalization M S :=
    { map_units := fun y => y.2
      surj := fun z => by
        have hz : (z : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) q := heq ▸ z.2
        obtain ⟨a, b, hb, h⟩ := RestrictedLocalization.exists_mul_eq_of_mem_localizationAt hq hz
        refine ⟨⟨⟨a, Algebra.subset_adjoin a.2⟩, ⟨⟨b, Algebra.subset_adjoin b.2⟩, ?_⟩⟩, Subtype.ext h⟩
        exact (isUnitIn_coe_iff_isUnit S ⟨b, hTS _ b.2⟩).mp (hunit b hb)
      exists_of_eq := fun {x y} h => ⟨1, by
        simp only [OneMemClass.coe_one, one_mul]; exact Subtype.ext (congrArg (fun z : S => (z : L.FormField)) h)⟩ }
  have : Algebra.FormallySmooth B S := Algebra.FormallySmooth.of_isLocalization M
  have : Algebra.FormallySmooth L.E B := by infer_instance
  exact Algebra.FormallySmooth.comp L.E B S

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
