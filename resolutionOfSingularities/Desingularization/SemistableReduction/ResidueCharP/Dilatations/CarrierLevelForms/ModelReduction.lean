import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceCutOut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TwistedGaussUnitBall
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelMonoidAlgebra
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality AddMonoidAlgebra

section
variable {k : Type*} [Field k] {r c d : ℕ}

theorem embedAlgHom_coeff_embedExponents (x : AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (p) :
    (embedAlgHom (k := k) (c := c) (d := d) ⊤ x).coeff (embedExponents ⊤ p) = x.coeff p := by
  change (mapDomain (embedExponents ⊤) x).coeff (embedExponents ⊤ p) = _
  rw [coeff_mapDomain, Finsupp.mapDomain_apply_of_injective (embedExponents_injective ⊤)]

theorem exists_embedExponents_eq_of_coeff_embedAlgHom_ne_zero (x : AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (a : CoordIndex r c d → ℤ)
    (h : (embedAlgHom (k := k) (c := c) (d := d) ⊤ x).coeff a ≠ 0) : ∃ p, embedExponents (c := c) (d := d) (⊤ : AddSubmonoid (Fin r → ℤ)) p = a := by
  classical
  have ha : a ∈ (mapDomain (embedExponents ⊤) x).coeff.support := Finsupp.mem_support_iff.2 h
  rw [coeff_mapDomain] at ha
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact ⟨p, rfl⟩

theorem embedAlgHom_single (p : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) (b : k) :
    embedAlgHom (k := k) (c := c) (d := d) ⊤ (single p b) = single (embedExponents ⊤ p) b := by
  simp [embedAlgHom, mapDomain_single]

theorem twistCharacter_div_mul (t τ : Fin r → kˣ) (a : Multiplicative (CoordIndex r c d → ℤ)) :
    twistCharacter c d (fun i => t i / τ i) a * twistCharacter c d τ a = twistCharacter c d t a := by
  change ((∏ i, (t i / τ i) ^ _ : kˣ) : k) * ((∏ i, τ i ^ _ : kˣ) : k) = ((∏ i, t i ^ _ : kˣ) : k)
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [div_zpow, div_mul_cancel]

theorem twistCharacter_ne_zero (τ : Fin r → kˣ) (a : Multiplicative (CoordIndex r c d → ℤ)) : twistCharacter c d τ a ≠ 0 := Units.ne_zero _
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {r c d m : ℕ}

def modelToLaurent (L : DiscreteSubfieldOver g B) (r c d : ℕ) :
    AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) →+* AddMonoidAlgebra g.Eb (CoordIndex r c d → ℤ) :=
  (baseChangeMap L (CoordIndex r c d → ℤ)).comp (embedAlgHom (k := L.E) (c := c) (d := d) ⊤).toRingHom

theorem modelToLaurent_coeff (L : DiscreteSubfieldOver g B) (x : AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (a : CoordIndex r c d → ℤ) :
    (modelToLaurent L r c d x).coeff a = (((embedAlgHom (k := L.E) (c := c) (d := d) ⊤ x).coeff a : L.E) : g.Eb) := by
  change (mapRingHom _ L.E.subtype (embedAlgHom (k := L.E) (c := c) (d := d) ⊤ x)).coeff a = _
  rw [coeff_mapRingHom]; rfl

variable (L : DiscreteSubfieldOver g B) (t : Fin m → Fin r → g.Ebˣ) (τ : Fin r → g.Ebˣ)

theorem valuation_coeff_embedAlgHom_mul_twistCharacter_le_one (h1 : ∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1)
    (x : AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (hx : x ∈ levelMonoidAlgebra L c d t) (a : CoordIndex r c d → ℤ) :
    g.vE ((((embedAlgHom (k := L.E) (c := c) (d := d) ⊤ x).coeff a : L.E) : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a)) ≤ 1 := by
  by_cases h0 : (embedAlgHom (k := L.E) (c := c) (d := d) ⊤ x).coeff a = 0
  · simp [h0]
  · obtain ⟨p, rfl⟩ := exists_embedExponents_eq_of_coeff_embedAlgHom_ne_zero x a h0
    rw [embedAlgHom_coeff_embedExponents]
    exact h1 _ (coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra L t x hx p)

theorem modelToLaurent_mem_twistedGaussUnitBall (h1 : ∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1)
    (x : AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (hx : x ∈ levelMonoidAlgebra L c d t) :
    modelToLaurent L r c d x ∈ twistedGaussUnitBall g (twistCharacter c d τ) := by
  rw [mem_twistedGaussUnitBall]; intro a
  rw [modelToLaurent_coeff]
  exact valuation_coeff_embedAlgHom_mul_twistCharacter_le_one L t τ h1 x hx a

def modelReduction (c d : ℕ) (h1 : ∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1) : levelMonoidAlgebra L c d t →+* AddMonoidAlgebra kk (CoordIndex r c d → ℤ) :=
  (unitBallReduction (twistCharacter c d τ)).comp
    (((modelToLaurent L r c d).comp (algebraMap (levelMonoidAlgebra L c d t) _)).codRestrict (twistedGaussUnitBall g (twistCharacter c d τ)) fun x => modelToLaurent_mem_twistedGaussUnitBall L t τ h1 x.1 x.2)

theorem modelReduction_coeff (h1 : ∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1) (x : levelMonoidAlgebra L c d t) (a : CoordIndex r c d → ℤ) :
    (modelReduction L t τ c d h1 x).coeff a =
      residueOrZero g ((((embedAlgHom (k := L.E) (c := c) (d := d) ⊤ (x : AddMonoidAlgebra L.E _)).coeff a : L.E) : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a)) := by
  change (unitBallReduction (twistCharacter c d τ) ⟨modelToLaurent L r c d x.1, modelToLaurent_mem_twistedGaussUnitBall L t τ h1 x.1 x.2⟩).coeff a = _
  rw [unitBallReduction_coeff, modelToLaurent_coeff]

theorem modelReduction_of_eq_single (h1 : ∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1) (x : levelMonoidAlgebra L c d t) (p) (b : L.E)
    (hx : (x : AddMonoidAlgebra L.E _) = single p b) :
    modelReduction L t τ c d h1 x = single (embedExponents ⊤ p) (residueOrZero g ((b : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd (embedExponents ⊤ p)))) := by
  classical
  refine coeff_injective (Finsupp.ext fun a => ?_)
  rw [modelReduction_coeff, hx, embedAlgHom_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp [residueOrZero_zero]

def residuePiece (c d : ℕ) (a : CoordIndex r c d → ℤ) : AddSubgroup kk where
  carrier := {l | ∃ b : L.E, g.vE ((b : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a)) ≤ 1 ∧
    l = residueOrZero g ((b : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a))}
  zero_mem' := ⟨0, by simp, by simp [residueOrZero_zero]⟩
  add_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
    have e : (((b + b' : L.E) : L.E) : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a) =
        (b : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a) + (b' : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a) := by
      push_cast; ring
    exact ⟨b + b', by rw [e]; exact g.vE.map_add_le hb hb', by rw [e, residueOrZero_add hb hb']⟩
  neg_mem' := by
    rintro _ ⟨b, hb, rfl⟩
    have e : (((-b : L.E) : L.E) : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a) = -((b : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a)) := by
      push_cast; ring
    exact ⟨-b, by rw [e, Valuation.map_neg]; exact hb, by rw [e, residueOrZero_neg hb]⟩

def cuttingCharacters (c d : ℕ) : (Fin m ⊕ (Fin c ⊕ Fin d)) → Multiplicative (CoordIndex r c d → ℤ) →* ℝ≥0
  | Sum.inl s => g.vE.toMonoidWithZeroHom.toMonoidHom.comp (twistCharacter c d (fun i => t s i / τ i))
  | Sum.inr i =>
    { toFun := fun a => (2⁻¹ : ℝ≥0) ^ (Multiplicative.toAdd a (Sum.inr i))
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add₀] }

theorem cuttingCharacters_inl (s : Fin m) (a : CoordIndex r c d → ℤ) (b : g.Eb) (hb : g.vE (b * twistCharacter c d τ (Multiplicative.ofAdd a)) = 1) :
    cuttingCharacters t τ c d (Sum.inl s) (Multiplicative.ofAdd a) = g.vE (b * twistCharacter c d (t s) (Multiplicative.ofAdd a)) := by
  change g.vE (twistCharacter c d (fun i => t s i / τ i) (Multiplicative.ofAdd a)) = _
  rw [← twistCharacter_div_mul (t s) τ, mul_left_comm, map_mul, hb, mul_one]

theorem cuttingCharacters_inr_le_one_iff (i : Fin c ⊕ Fin d) (a : CoordIndex r c d → ℤ) :
    cuttingCharacters t τ c d (Sum.inr i) (Multiplicative.ofAdd a) ≤ 1 ↔ 0 ≤ a (Sum.inr i) := by
  change (2⁻¹ : ℝ≥0) ^ (a (Sum.inr i)) ≤ 1 ↔ _
  exact zpow_le_one_iff_right_of_lt_one₀ (by norm_num) (by
    rw [inv_lt_one_iff₀]; right; norm_num)

def modelGradedData (c d : ℕ) : GradedSubring.GradedSubringData kk (CoordIndex r c d → ℤ) where
  H := residuePiece L τ c d
  one := ⟨1, by simp, by simp [residueOrZero_one]⟩
  mul := by
    rintro a a' _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
    have e : (((b * b' : L.E) : L.E) : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd (a + a')) =
        ((b : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a)) * ((b' : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a')) := by
      push_cast; rw [ofAdd_add, map_mul]; ring
    exact ⟨b * b', by rw [e, map_mul]; exact mul_le_one' hb hb', by rw [e, residueOrZero_mul hb hb']⟩
  div := by
    rintro a a' _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩ hne
    have h1 : g.vE ((b' : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a')) = 1 :=
      le_antisymm hb' (not_lt.1 fun h => hne ((residueOrZero_eq_zero_iff hb').2 h))
    have hb0 : (b' : g.Eb) ≠ 0 := by
      intro h0; rw [h0, zero_mul, map_zero] at h1; exact zero_ne_one h1
    have ht0 := twistCharacter_ne_zero (c := c) (d := d) τ (Multiplicative.ofAdd a')
    have e : (b : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a) =
        ((((b / b' : L.E) : L.E) : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd (a - a'))) * ((b' : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd a')) := by
      push_cast; rw [ofAdd_sub, map_div]; field_simp
    have hu : g.vE ((((b / b' : L.E) : L.E) : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd (a - a'))) ≤ 1 := by
      rw [e, map_mul, h1, mul_one] at hb; exact hb
    exact ⟨b / b', hu, by rw [e, residueOrZero_mul hu hb', mul_div_cancel_right₀ _ hne]⟩
  M := characterSubmonoid (cuttingCharacters t τ c d)
  bdd := mem_characterSubmonoid_of_forall_nsmul_mem_add _

theorem range_modelReduction (h1 : ∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1) : (modelReduction L t τ c d h1).range = (modelGradedData L t τ c d).toSubring := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · rw [modelReduction_coeff]
      exact ⟨_, valuation_coeff_embedAlgHom_mul_twistCharacter_le_one L t τ h1 x.1 x.2 a, rfl⟩
    · rw [Finsupp.mem_support_iff, modelReduction_coeff] at ha
      have hle := valuation_coeff_embedAlgHom_mul_twistCharacter_le_one L t τ h1 x.1 x.2 a
      have hn1 : g.vE ((((embedAlgHom (k := L.E) (c := c) (d := d) ⊤ (x : AddMonoidAlgebra L.E _)).coeff a : L.E) : g.Eb) *
          twistCharacter c d τ (Multiplicative.ofAdd a)) = 1 := le_antisymm hle (not_lt.1 fun h => ha ((residueOrZero_eq_zero_iff hle).2 h))
      have h0 : (embedAlgHom (k := L.E) (c := c) (d := d) ⊤ (x : AddMonoidAlgebra L.E _)).coeff a ≠ 0 := by
        intro h0; rw [h0] at hn1; simp at hn1
      obtain ⟨p, rfl⟩ := exists_embedExponents_eq_of_coeff_embedAlgHom_ne_zero _ a h0
      rintro (s | i)
      · rw [cuttingCharacters_inl t τ s _ _ hn1, embedAlgHom_coeff_embedExponents]
        exact coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra L t x.1 x.2 p s
      · rw [cuttingCharacters_inr_le_one_iff]
        exact Int.natCast_nonneg _
  · intro y hy
    rw [← sum_coeff_single y]
    refine Subring.sum_mem _ fun a ha => ?_
    obtain ⟨b, hb, hyb⟩ := hy.1 a
    have haM := hy.2 a ha
    obtain ⟨p, rfl⟩ := AddMonoidHom.mem_mrange.1
      ((mem_productImage_iff (c := c) (d := d) (⊤ : AddSubmonoid (Fin r → ℤ)) a).2 ⟨trivial, fun i => (cuttingCharacters_inr_le_one_iff t τ i a).1 (haM (Sum.inr i))⟩)
    have hn1 : g.vE ((b : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd (embedExponents ⊤ p))) = 1 := by
      refine le_antisymm hb (not_lt.1 fun h => ?_)
      rw [Finsupp.mem_support_iff, hyb] at ha
      exact ha ((residueOrZero_eq_zero_iff hb).2 h)
    have hmem : (b, (p.1 : Fin r → ℤ)) ∈ polytopeMonoid L t := by
      intro s
      have := haM (Sum.inl s)
      rw [cuttingCharacters_inl t τ s _ _ hn1] at this
      exact this
    refine ⟨⟨single p b, single_mem_levelMonoidAlgebra L t p b hmem⟩, ?_⟩
    rw [modelReduction_of_eq_single L t τ h1 _ p b rfl, hyb]

def modelFaceComplementIdeal (c d : ℕ) (F' : Set (L.E × (Fin r → ℤ))) : Ideal (levelMonoidAlgebra L c d t) :=
  Ideal.span {x | ∃ q ∈ polytopeMonoidNonzero L t \ F', (x : AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) =
    single ((⟨q.2, trivial⟩ : (⊤ : AddSubmonoid (Fin r → ℤ))), (0 : (Fin c ⊕ Fin d) →₀ ℕ)) q.1}

theorem ker_modelReduction (h1 : ∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1) (F' : Set (L.E × (Fin r → ℤ)))
    (h2 : ∀ q ∈ polytopeMonoidNonzero L t, (q ∈ F' ↔ twistedNorm L τ q = 1)) : RingHom.ker (modelReduction L t τ c d h1) = modelFaceComplementIdeal L t c d F' := by
  classical
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hlt : ∀ p, twistedNorm L τ (x.1.coeff p, (p.1 : Fin r → ℤ)) < 1 := by
      intro p
      have h := congrArg (fun w => w.coeff (embedExponents ⊤ p)) hx
      simp only [modelReduction_coeff, embedAlgHom_coeff_embedExponents] at h
      exact (residueOrZero_eq_zero_iff (h1 _ (coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra L t x.1 x.2 p))).1 h
    have hsum : x = ∑ p ∈ x.1.coeff.support,
        (⟨single p (x.1.coeff p), single_mem_levelMonoidAlgebra L t p _ (coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra L t x.1 x.2 p)⟩ : levelMonoidAlgebra L c d t) := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (sum_coeff_single x.1).symm
    rw [hsum]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hq : (x.1.coeff p, (p.1 : Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := ⟨coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra L t x.1 x.2 p, Finsupp.mem_support_iff.1 hp⟩
    have h11 : ((1 : L.E), (0 : Fin r → ℤ)) ∈ polytopeMonoid L t := by
      change ((((1 : L.E) : L.E) : g.Eb), (0 : Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
      exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
    have hfac : (⟨single p (x.1.coeff p), single_mem_levelMonoidAlgebra L t p _ (coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra L t x.1 x.2 p)⟩ : levelMonoidAlgebra L c d t) =
        (⟨single (p.1, 0) (x.1.coeff p), single_mem_levelMonoidAlgebra L t (p.1, 0) _ hq.1⟩ : levelMonoidAlgebra L c d t) *
          (⟨single (0, p.2) 1, single_mem_levelMonoidAlgebra L t (0, p.2) _ h11⟩ : levelMonoidAlgebra L c d t) := by
      refine Subtype.ext ?_
      change single p (x.1.coeff p) = single (p.1, 0) (x.1.coeff p) * single (0, p.2) 1
      rw [single_mul_single, mul_one]
      congr 1
      exact Prod.ext (by simp) (by simp)
    rw [hfac]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(x.1.coeff p, (p.1 : Fin r → ℤ)), ⟨hq, fun hF => ?_⟩, rfl⟩)
    exact (hlt p).ne ((h2 _ hq).1 hF)
  · refine Ideal.span_le.2 ?_
    rintro x ⟨q, ⟨hq, hqF⟩, hx⟩
    change x ∈ RingHom.ker _
    rw [RingHom.mem_ker, modelReduction_of_eq_single L t τ h1 x _ _ hx]
    have hlt : twistedNorm L τ q < 1 := lt_of_le_of_ne (h1 q hq.1) fun h => hqF ((h2 q hq).2 h)
    have : residueOrZero g ((q.1 : g.Eb) * twistCharacter c d τ (Multiplicative.ofAdd (embedExponents ⊤ ((⟨q.2, trivial⟩ : (⊤ : AddSubmonoid (Fin r → ℤ))), (0 : (Fin c ⊕ Fin d) →₀ ℕ))))) = 0 :=
      (residueOrZero_eq_zero_iff (h1 q hq.1)).2 hlt
    rw [this, single_zero]

theorem isDomain_and_isIntegrallyClosed_quotient_modelFaceIdeal (h1 : ∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1) (F' : Set (L.E × (Fin r → ℤ)))
    (h2 : ∀ q ∈ polytopeMonoidNonzero L t, (q ∈ F' ↔ twistedNorm L τ q = 1)) :
    IsDomain (levelMonoidAlgebra L c d t ⧸ modelFaceComplementIdeal L t c d F') ∧ IsIntegrallyClosed (levelMonoidAlgebra L c d t ⧸ modelFaceComplementIdeal L t c d F') := by
  rw [← ker_modelReduction L t τ h1 F' h2]
  let eG := (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin (CoordIndex r c d)).symm).toAddEquiv
  obtain ⟨hD, hI⟩ := GradedSubring.isDomain_and_isIntegrallyClosed_toSubring (modelGradedData L t τ c d) (Fintype.card (CoordIndex r c d)) eG
  let eq' := (RingHom.quotientKerEquivRange (modelReduction L t τ c d h1)).trans (RingEquiv.subringCongr (range_modelReduction L t τ h1))
  exact ⟨eq'.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv eq'.symm⟩
end

end Desingularization.SemistableReduction.LevelIdeals
