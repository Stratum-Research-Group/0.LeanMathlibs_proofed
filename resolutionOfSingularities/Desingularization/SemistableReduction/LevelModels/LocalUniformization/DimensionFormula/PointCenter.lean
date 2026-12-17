import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition

universe rbu
private theorem Desingularization.SemistableReduction.toFun_algebraMap_le_one {k K : Type rbu} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (c : vk.integer) : w.v (algebraMap k K (c : k)) ≤ 1 := by
  rcases w.triv with h | h
  · rw [h]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
  · by_cases h0 : (c : k) = 0
    · rw [h0, map_zero]
      have h1 := w.mul 0 w.R.zero_mem 0 w.R.zero_mem
      rw [mul_zero] at h1
      nlinarith [w.nonneg 0]
    · exact (h _ h0).le

noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem isUnitIn_of_toFun_ne_zero {w : SeminormPoint vk K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hn; exact h ((w.supp x hx).2 hn)

theorem toFun_mul_toFun_inv {w : SeminormPoint vk K} {x : K} (hx : IsUnitIn w.R x) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul _ hx.1 _ hx.2.2, mul_inv_cancel₀ hx.2.1, w.one]

theorem isLocalSubalgebra_support (w : SeminormPoint vk K) : IsLocalSubalgebra w.R := by
  intro x hx
  by_contra h
  push Not at h
  have hx' : 1 - x ∈ w.R := sub_mem (one_mem _) hx
  have h1 := (w.supp x hx).2 h.1
  have h2 := (w.supp _ hx').2 h.2
  have := w.add x hx _ hx'
  rw [add_sub_cancel, w.one, h1, h2, max_self] at this
  linarith

theorem isLocalSubalgebra_of_hasCenter {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) : IsLocalSubalgebra R := by
  intro x hx
  by_contra h
  push Not at h
  have hx' : 1 - x ∈ R := sub_mem (one_mem _) hx
  have h1 := ((hc.2 x hx).2).2 h.1
  have h2 := ((hc.2 _ hx').2).2 h.2
  have := w.add x (hc.1 hx) _ (hc.1 hx')
  rw [add_sub_cancel, w.one] at this
  have := lt_of_le_of_lt this (max_lt h1 h2)
  linarith

def centerIdeal (w : SeminormPoint vk K) (A : Subalgebra vk.integer K) (hA : A ≤ w.R) (h1 : ∀ f ∈ A, w.v f ≤ 1) : Ideal A where
  carrier := {a | w.v (a : K) < 1}
  zero_mem' := by show w.v 0 < 1; rw [toFun_zero]; norm_num
  add_mem' := by
    intro a b ha hb
    show w.v ((a : K) + b) < 1
    exact lt_of_le_of_lt (w.add _ (hA a.2) _ (hA b.2)) (max_lt ha hb)
  smul_mem' := by
    intro c a ha
    show w.v ((c : K) * a) < 1
    rw [w.mul _ (hA c.2) _ (hA a.2)]
    have := h1 c c.2
    have ha' : w.v (a : K) < 1 := ha
    nlinarith [w.nonneg (c : K), w.nonneg (a : K)]

theorem centerIdeal_isPrime (w : SeminormPoint vk K) (A : Subalgebra vk.integer K) (hA : A ≤ w.R) (h1 : ∀ f ∈ A, w.v f ≤ 1) :
    (centerIdeal w A hA h1).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ w.v ((1 : A) : K) < 1
    simp [w.one]
  · intro a b hab
    have e : w.v ((a * b : A) : K) = w.v a * w.v b := w.mul _ (hA a.2) _ (hA b.2)
    have hab' : w.v ((a * b : A) : K) < 1 := hab
    by_contra hn
    push Not at hn
    have ha : ¬ w.v (a : K) < 1 := hn.1
    have hb : ¬ w.v (b : K) < 1 := hn.2
    push Not at ha hb
    rw [e] at hab'
    nlinarith

theorem exists_mem_spec_hasCenter {w : SeminormPoint vk K} {A : Subalgebra vk.integer K} (hA : A ≤ w.R) (h1 : ∀ f ∈ A, w.v f ≤ 1) :
    ∃ R ∈ spec A, w.HasCenter R := by
  set p := centerIdeal w A hA h1
  have hp : p.IsPrime := centerIdeal_isPrime w A hA h1
  have key : ∀ x ∈ localizationAt A p, x ∈ w.R ∧ ∃ a b : A, b ∉ p ∧ x = a / b ∧ w.v x = w.v a := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    have hb1 : w.v (b : K) = 1 := by
      have : ¬ w.v (b : K) < 1 := hb
      linarith [h1 b b.2]
    have hbu : IsUnitIn w.R (b : K) := isUnitIn_of_toFun_ne_zero (hA b.2) (by rw [hb1]; norm_num)
    have hinv := toFun_mul_toFun_inv hbu
    rw [hb1, one_mul] at hinv
    refine ⟨?_, a, b, hb, rfl, ?_⟩
    · rw [div_eq_mul_inv]; exact mul_mem (hA a.2) hbu.2.2
    · rw [div_eq_mul_inv, w.mul _ (hA a.2) _ hbu.2.2, hinv, mul_one]
  refine ⟨localizationAt A p, ⟨p, hp, rfl⟩, fun x hx => (key x hx).1, fun x hx => ?_⟩
  obtain ⟨hxw, a, b, hb, rfl, hv⟩ := key x hx
  have hle : w.v ((a : K) / b) ≤ 1 := hv ▸ h1 a a.2
  refine ⟨hle, ⟨fun hlt hu => ?_, fun hn => ?_⟩⟩
  · obtain ⟨hxw', c, d, hd, hcd, hv'⟩ := key _ hu.2.2
    have h2 : w.v ((a : K) / b)⁻¹ ≤ 1 := hv' ▸ h1 c c.2
    have := toFun_mul_toFun_inv (isUnitIn_of_toFun_ne_zero hxw (by
      intro h0; have := toFun_mul_toFun_inv (⟨hxw, hu.2.1, hxw'⟩ : IsUnitIn w.R _); rw [h0, zero_mul] at this; norm_num at this))
    nlinarith [w.nonneg ((a : K) / b), w.nonneg ((a : K) / b)⁻¹]
  · by_contra hlt
    have ha1 : w.v (a : K) = 1 := by rw [← hv]; linarith
    have ha : a ∉ p := by show ¬ w.v (a : K) < 1; rw [ha1]; norm_num
    refine hn ⟨hx, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
    rw [inv_div]
    exact (mem_localizationAt_iff hp).2 ⟨b, a, ha, rfl⟩

def integerRing (w : SeminormPoint vk K) : Subalgebra vk.integer K where
  carrier := {f | f ∈ w.R ∧ w.v f ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [w.mul _ ha _ hb]; nlinarith [w.nonneg a, w.nonneg b]
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, (w.add _ ha _ hb).trans (max_le ha' hb')⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, (Desingularization.SemistableReduction.toFun_algebraMap_le_one w c)⟩

theorem toFun_eq_one_of_isUnit {w : SeminormPoint vk K} {f : K} (hf : f ∈ integerRing w) (hu : IsUnit (⟨f, hf⟩ : (integerRing w).toSubring)) :
    w.v f = 1 := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 hu
  have e : f * (g : K) = 1 := congrArg Subtype.val hg
  have := w.mul _ hf.1 _ g.2.1
  rw [e, w.one] at this
  nlinarith [hf.2, g.2.2, w.nonneg f, w.nonneg (g : K)]

theorem isUnit_of_toFun_eq_one {w : SeminormPoint vk K} {f : K} (hf : f ∈ integerRing w) (h1 : w.v f = 1) :
    IsUnit (⟨f, hf⟩ : (integerRing w).toSubring) := by
  have hu : IsUnitIn w.R f := isUnitIn_of_toFun_ne_zero hf.1 (by rw [h1]; norm_num)
  have hi := toFun_mul_toFun_inv hu
  rw [h1, one_mul] at hi
  refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hu.2.2, hi.le⟩, Subtype.ext ?_⟩
  show f * f⁻¹ = 1
  exact mul_inv_cancel₀ hu.2.1

instance instIsLocalRingIntegerRing (w : SeminormPoint vk K) : IsLocalRing (integerRing w).toSubring := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨f, hf⟩ := a
  by_cases h : w.v f = 1
  · exact Or.inl (isUnit_of_toFun_eq_one hf h)
  · right
    have hf' : 1 - f ∈ integerRing w := sub_mem (one_mem _) hf
    have := w.add f hf.1 _ hf'.1
    rw [add_sub_cancel, w.one] at this
    have hlt : w.v f < 1 := lt_of_le_of_ne hf.2 h
    have h1 : w.v (1 - f) = 1 := by
      rcases le_max_iff.1 this with h' | h'
      · linarith
      · linarith [hf'.2]
    exact isUnit_of_toFun_eq_one hf' h1

theorem exists_isValuationSubalgebra_dominates (w : SeminormPoint vk K) : ∃ O, IsValuationSubalgebra O ∧ ∀ R, w.HasCenter R → Dominates O R := by
  obtain ⟨B, hB⟩ := (LocalSubring.mk (integerRing w).toSubring).exists_le_valuationSubring
  obtain ⟨h, hl⟩ := hB
  let O : Subalgebra vk.integer K :=
    { B.toSubring with algebraMap_mem' := fun c => h ((integerRing w).algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, fun R hc => ⟨fun x hx => h ⟨hc.1 hx, (hc.2 x hx).1⟩, ?_⟩⟩
  rintro f ⟨hfR, hn⟩
  have hlt := ((hc.2 f hfR).2).2 hn
  have hfo : f ∈ integerRing w := ⟨hc.1 hfR, (hc.2 f hfR).1⟩
  refine ⟨h hfo, fun hu => ?_⟩
  have hU : IsUnit (Subring.inclusion h ⟨f, hfo⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hu.2.2⟩, Subtype.ext ?_⟩
    show f * f⁻¹ = 1
    exact mul_inv_cancel₀ hu.2.1
  have := toFun_eq_one_of_isUnit hfo (hl.map_nonunit _ hU)
  linarith

theorem eq_of_hasCenter_of_hasCenter {W : ModelSpace vk K} {w : SeminormPoint vk K} {R R' : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hR : R ∈ W)
    (hR' : R' ∈ W) (c : w.HasCenter R) (c' : w.HasCenter R') : R = R' := by
  obtain ⟨O, hO, hd⟩ := exists_isValuationSubalgebra_dominates w
  exact hW.2 R hR R' hR' O hO (hd R c) (hd R' c')

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties
