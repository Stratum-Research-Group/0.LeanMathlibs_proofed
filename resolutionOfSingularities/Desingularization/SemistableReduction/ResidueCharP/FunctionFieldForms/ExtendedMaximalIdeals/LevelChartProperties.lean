import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationNonunits
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedMaximalIdeal
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k' : Type u} [Field k'] {vk : Valuation k' ℝ≥0} {F' : Type u} [Field F'] [Algebra k' F']

private theorem nonunitsIn_add_mem_of_valuation (O : Subalgebra vk.integer F') (hO : ∀ x : F', x ∈ O ∨ x⁻¹ ∈ O) :
    ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O := by
  intro a ha b hb
  by_cases hb0 : b = 0
  · rw [hb0, add_zero]; exact ha
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]; exact hb
  rcases hO (a / b) with h | h
  · have e : (a / b + 1) * b = a + b := by rw [add_mul, div_mul_cancel₀ a hb0, one_mul]
    rw [← e]; exact mul_mem_nonunitsIn_left O (O.add_mem h O.one_mem) hb
  · rw [inv_div] at h
    have e : (1 + b / a) * a = a + b := by rw [add_mul, one_mul, div_mul_cancel₀ b ha0]
    rw [← e]; exact mul_mem_nonunitsIn_left O (O.add_mem O.one_mem h) ha

private def centerIdeal (O : Subalgebra vk.integer F') (hO : ∀ x : F', x ∈ O ∨ x⁻¹ ∈ O) (D : Subalgebra vk.integer F') (hDO : D ≤ O) :
    Ideal D where
  carrier := {d | (d : F') ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O}
  add_mem' := fun {a b} ha hb => nonunitsIn_add_mem_of_valuation O hO _ ha _ hb
  zero_mem' := zero_mem_nonunitsIn_of_integer O
  smul_mem' := fun c x hx => by
    show (c : F') * (x : F') ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O
    exact mul_mem_nonunitsIn_left O (hDO c.2) hx

private theorem mem_centerPrime_iff {O : Subalgebra vk.integer F'} {hO : ∀ x : F', x ∈ O ∨ x⁻¹ ∈ O} {D : Subalgebra vk.integer F'} {hDO : D ≤ O}
    (d : D) : d ∈ centerIdeal O hO D hDO ↔ (d : F') ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O := Iff.rfl

private theorem centerPrime_isPrime (O : Subalgebra vk.integer F') (hO : ∀ x : F', x ∈ O ∨ x⁻¹ ∈ O) (D : Subalgebra vk.integer F') (hDO : D ≤ O) :
    (centerIdeal O hO D hDO).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_centerPrime_iff]; exact one_notMem_nonunitsIn O
  · intro a b hab
    rw [mem_centerPrime_iff, mem_centerPrime_iff]
    rw [mem_centerPrime_iff] at hab
    by_contra hn
    push_neg at hn
    obtain ⟨ha0, hai⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn O (hDO a.2) hn.1
    obtain ⟨hb0, hbi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn O (hDO b.2) hn.2
    refine hab.2 ⟨hab.1, ?_, ?_⟩
    · show (a : F') * (b : F') ≠ 0
      exact mul_ne_zero ha0 hb0
    · show ((a : F') * (b : F'))⁻¹ ∈ O
      rw [mul_inv]; exact O.mul_mem hai hbi

private theorem isLocalRing_of_nonunitsIn_add_mem (S : Subalgebra vk.integer F')
    (hadd : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : IsLocalRing S := by
  have hnu : ∀ a : S, ¬ IsUnit a → (a : F') ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := fun a ha =>
    ⟨a.2, fun ⟨_, h0, hi⟩ => ha (IsUnit.of_mul_eq_one (⟨_, hi⟩ : S) (Subtype.ext (by simp [h0])))⟩
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  have hab := hadd _ (hnu a ha) _ (hnu b hb)
  intro hu
  obtain ⟨w, hw⟩ := hu
  have h1 : ((a : F') + b) * ((↑w⁻¹ : S) : F') = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  refine hab.2 ⟨hab.1, fun h0 => ?_, ?_⟩
  · rw [h0, zero_mul] at h1; exact zero_ne_one h1
  · rw [inv_eq_of_mul_eq_one_right h1]; exact (↑w⁻¹ : S).2

private theorem exists_valuationSubalgebra_dominates (O : Subalgebra vk.integer F') [IsLocalRing O] :
    ∃ V : Subalgebra vk.integer F', (∀ z : F', z ∈ V ∨ z⁻¹ ∈ V) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates V O := by
  let L : LocalSubring F' := @LocalSubring.mk F' _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : F', z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra vk.integer F' := { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : F') = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

private theorem localizationAt_dominates_localizationAt_comap {A D : Subalgebra vk.integer F'} (h : A ≤ D) {Q : Ideal D} (hQ : Q.IsPrime) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt D Q) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A (Q.comap (Subalgebra.inclusion h))) := by
  have hp : (Q.comap (Subalgebra.inclusion h)).IsPrime := Ideal.comap_isPrime _ _
  have hle : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A (Q.comap (Subalgebra.inclusion h)) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt D Q := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact mem_localizationAt_of_mem _ (h hx)
    · exact inv_mem_localizationAt (b := Subalgebra.inclusion h b) hb
  refine ⟨hle, fun x hx => ?_⟩
  obtain ⟨a, b, hb, ha, hab⟩ := exists_mul_mem_of_mem_nonunitsIn_localizationAt hp hx
  exact mem_nonunitsIn_localizationAt_of_mul_mem hQ (hle hx.1) (a := Subalgebra.inclusion h a) (b := Subalgebra.inclusion h b) hb ha hab

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

structure LevelChartProperties (L : FunctionFieldFormOver g B K) : Prop where
  l1 : ∀ s : Finset L.FormField, IsChartDefinedOverForm L (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField))) ∧
    L.restrictSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField))) = Algebra.adjoin L.valuation.integer ((s : Set L.FormField))
  restrictSubalgebraIntClosed : ∀ A : Subalgebra g.vE.integer K, IsChartDefinedOverForm L A → (∀ x : K, IsIntegral A x → x ∈ A) →
    ∀ y : L.FormField, IsIntegral (L.restrictSubalgebra A) y → y ∈ L.restrictSubalgebra A
  restrictLocalizationAtEq : ∀ (A : Subalgebra g.vE.integer K) (p : Ideal A), p.IsPrime → IsChartDefinedOverForm L A →
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))
  lie : ∀ A : Subalgebra g.vE.integer K, IsChartDefinedOverForm L A → ∀ q : Ideal (L.restrictSubalgebra A), q.IsPrime →
    ∃ p : Ideal A, p.IsPrime ∧ p.comap (L.restrictSubalgebraHom A) = q

private theorem exists_finset_mem_adjoin_image (L : FunctionFieldFormOver g B K) (T : Set L.FormField) {x : K}
    (hx : x ∈ Algebra.adjoin g.vE.integer (L.incl '' T)) :
    ∃ s : Finset L.FormField, (s : Set L.FormField) ⊆ T ∧ x ∈ Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨{y}, by simpa using hy, Algebra.subset_adjoin ⟨y, by simp, rfl⟩⟩
  | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨s', hs', hys⟩ := hy
    refine ⟨s ∪ s', by rw [Finset.coe_union]; exact Set.union_subset hs hs', add_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_left)) hxs
    · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_right)) hys
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨s', hs', hys⟩ := hy
    refine ⟨s ∪ s', by rw [Finset.coe_union]; exact Set.union_subset hs hs', mul_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_left)) hxs
    · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_right)) hys

theorem exists_finset_eq_adjoin_of_isChartDefinedOverForm (L : FunctionFieldFormOver g B K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : IsChartDefinedOverForm L A) :
    ∃ s : Finset L.FormField, A = Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by
  classical
  obtain ⟨t, ht⟩ := hA
  have h1 : ∀ x ∈ t, ∃ s : Finset L.FormField, (s : Set L.FormField) ⊆ (L.restrictSubalgebra A : Set L.FormField) ∧
      x ∈ Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by
    intro x hx
    have hxA : x ∈ A := ht ▸ Algebra.subset_adjoin hx
    have hxA' : x ∈ L.baseChangeSubalgebra (L.restrictSubalgebra A) := (le_of_eq hch) hxA
    exact exists_finset_mem_adjoin_image L (L.restrictSubalgebra A : Set L.FormField) hxA'
  choose! S hS1 hS2 using h1
  refine ⟨t.biUnion S, le_antisymm ?_ ?_⟩
  · rw [← ht]
    refine Algebra.adjoin_le fun x hx => ?_
    exact Algebra.adjoin_mono (Set.image_mono (fun y hy => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_coe.1 hy⟩)))
      (hS2 x hx)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    exact hS1 x hx hyx

private theorem isAffineChart_restrictSubalgebra_of_isChartDefinedOverForm (L : FunctionFieldFormOver g B K) (hF : LevelChartProperties L) (A : Subalgebra g.vE.integer K)
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : IsChartDefinedOverForm L A) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A) := by
  classical
  refine ⟨?_, ?_, hF.restrictSubalgebraIntClosed A hch hA.2.2⟩
  · obtain ⟨s, hs⟩ := exists_finset_eq_adjoin_of_isChartDefinedOverForm L A hA.1 hch
    refine ⟨s, ?_⟩
    rw [hs, (hF.l1 s).2]
  · intro y
    have hbot : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
    have hy : L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A ⊥ := by
      obtain ⟨a, ha, b, hb, hb0, hab⟩ := hA.2.1 (L.incl y)
      have hb' : (⟨b, hb⟩ : A) ∉ (⊥ : Ideal A) := fun h => hb0 (congrArg Subtype.val (Ideal.mem_bot.1 h))
      rw [hab, div_eq_mul_inv]
      exact mul_mem (mem_localizationAt_of_mem _ ha) (inv_mem_localizationAt hb')
    have hy' : y ∈ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A ⊥) := hy
    rw [hF.restrictLocalizationAtEq A ⊥ hbot hch] at hy'
    obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_mem_localizationAt (Ideal.comap_isPrime _ _) hy'
    have hb0 : (b : L.FormField) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact Ideal.zero_mem _)
    exact ⟨a, a.2, b, b.2, hb0, by rw [← hab, mul_div_cancel_right₀ _ hb0]⟩

private theorem spec_restrictSubalgebra_subset_formSpace (L : FunctionFieldFormOver g B K) (hF : LevelChartProperties L) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K)
    (A : Subalgebra g.vE.integer K) (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X) (hch : IsChartDefinedOverForm L A) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) ⊆ L.formSpace X := by
  rintro S ⟨q, hq, rfl⟩
  obtain ⟨p, hp, hpq⟩ := hF.lie A hch q hq
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, hAX ⟨p, hp, rfl⟩, ?_⟩
  rw [hF.restrictLocalizationAtEq A p hp hch, hpq]

private theorem restrictSubalgebra_mem_spec_of_mem_spec (L : FunctionFieldFormOver g B K) (hF : LevelChartProperties L) (A : Subalgebra g.vE.integer K) (hch : IsChartDefinedOverForm L A)
    {R : Subalgebra g.vE.integer K} (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) := by
  obtain ⟨p, hp, rfl⟩ := hR
  exact ⟨_, Ideal.comap_isPrime _ _, hF.restrictLocalizationAtEq A p hp hch⟩

private theorem restrictSubalgebra_localizationAt_eq_of_comap_eq_center (L : FunctionFieldFormOver g B K) (hF : LevelChartProperties L) {D : Subalgebra g.vE.integer K}
    (O : Subalgebra L.valuation.integer L.FormField) (hO : ∀ x : L.FormField, x ∈ O ∨ x⁻¹ ∈ O) (hDO : L.restrictSubalgebra D ≤ O) {Q : Ideal D} (hQ : Q.IsPrime)
    (hQQ : Q.comap (L.restrictSubalgebraHom D) = centerIdeal O hO (L.restrictSubalgebra D) hDO)
    {A₁ : Subalgebra g.vE.integer K} (hA₁L : IsChartDefinedOverForm L A₁) (hA₁D : A₁ ≤ D) {p₁ : Ideal A₁} (hp₁ : p₁.IsPrime)
    (hd₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₁ p₁))) :
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₁ p₁) = L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₁ (Q.comap (Subalgebra.inclusion hA₁D))) := by
  have hq : (p₁.comap (L.restrictSubalgebraHom A₁)).IsPrime := Ideal.comap_isPrime _ _
  rw [hF.restrictLocalizationAtEq A₁ p₁ hp₁ hA₁L] at hd₁
  rw [hF.restrictLocalizationAtEq A₁ p₁ hp₁ hA₁L, hF.restrictLocalizationAtEq A₁ _ (Ideal.comap_isPrime _ _) hA₁L]
  congr 1
  ext a
  have haD : (a : L.FormField) ∈ L.restrictSubalgebra D := hA₁D a.2
  have hQa : a ∈ (Q.comap (Subalgebra.inclusion hA₁D)).comap (L.restrictSubalgebraHom A₁) ↔ (a : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O := by
    have e : Subalgebra.inclusion hA₁D (L.restrictSubalgebraHom A₁ a) = L.restrictSubalgebraHom D ⟨a, haD⟩ := Subtype.ext rfl
    rw [Ideal.mem_comap, Ideal.mem_comap, e, ← Ideal.mem_comap, hQQ]
    exact Iff.rfl
  rw [hQa]
  constructor
  · intro ha
    have h1 : (1 : L.restrictSubalgebra A₁) ∉ p₁.comap (L.restrictSubalgebraHom A₁) := (Ideal.ne_top_iff_one _).1 hq.ne_top
    exact hd₁.2 (mem_nonunitsIn_localizationAt_of_mul_mem hq (mem_localizationAt_of_mem _ a.2) (a := a) (b := 1) h1 ha (by simp))
  · intro ha
    by_contra hn
    have ha0 : (a : L.FormField) ≠ 0 := fun h => hn (by rw [show a = 0 from Subtype.ext h]; exact Ideal.zero_mem _)
    exact ha.2 ⟨ha.1, ha0, hd₁.1 (inv_mem_localizationAt hn)⟩

private theorem restrictSubalgebra_localizationAt_eq_of_dominates (L : FunctionFieldFormOver g B K) (hF : LevelChartProperties L) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K}
    (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) {A A' : Subalgebra g.vE.integer K} (hA : A.FG) (hAL : IsChartDefinedOverForm L A)
    (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X) (hA' : A'.FG) (hA'L : IsChartDefinedOverForm L A') (hA'X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ X)
    {p : Ideal A} (hp : p.IsPrime) {p' : Ideal A'} (hp' : p'.IsPrime)
    (O : Subalgebra L.valuation.integer L.FormField) (hO : ∀ x : L.FormField, x ∈ O ∨ x⁻¹ ∈ O)
    (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)))
    (hd' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p'))) :
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') := by
  classical
  obtain ⟨sA, hsA⟩ := exists_finset_eq_adjoin_of_isChartDefinedOverForm L A hA hAL
  obtain ⟨sB, hsB⟩ := exists_finset_eq_adjoin_of_isChartDefinedOverForm L A' hA' hA'L
  obtain ⟨hDL, hDs⟩ := hF.l1 (sA ∪ sB)
  have hAD : A ≤ Algebra.adjoin g.vE.integer (L.incl '' ((sA ∪ sB : Finset L.FormField) : Set L.FormField)) := by
    rw [hsA]; exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_left))
  have hA'D : A' ≤ Algebra.adjoin g.vE.integer (L.incl '' ((sA ∪ sB : Finset L.FormField) : Set L.FormField)) := by
    rw [hsB]; exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.2 Finset.subset_union_right))
  generalize Algebra.adjoin g.vE.integer (L.incl '' ((sA ∪ sB : Finset L.FormField) : Set L.FormField)) = D at hDL hDs hAD hA'D
  have hDO : L.restrictSubalgebra D ≤ O := by
    rw [hDs]
    refine Algebra.adjoin_le ?_
    intro y hy
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
    · have hyA : L.incl y ∈ A := by rw [hsA]; exact Algebra.subset_adjoin ⟨y, Finset.mem_coe.2 hy, rfl⟩
      exact hd.1 (show L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p from mem_localizationAt_of_mem p hyA)
    · have hyA : L.incl y ∈ A' := by rw [hsB]; exact Algebra.subset_adjoin ⟨y, Finset.mem_coe.2 hy, rfl⟩
      exact hd'.1 (show L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p' from mem_localizationAt_of_mem p' hyA)
  obtain ⟨Q, hQ, hQQ⟩ := hF.lie D hDL (centerIdeal O hO (L.restrictSubalgebra D) hDO) (centerPrime_isPrime O hO (L.restrictSubalgebra D) hDO)
  haveI : IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt D Q) := isLocalRing_of_nonunitsIn_add_mem _ (add_mem_nonunitsIn_localizationAt hQ)
  obtain ⟨W, hW, hWd⟩ := exists_valuationSubalgebra_dominates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt D Q)
  have h1 := localizationAt_dominates_localizationAt_comap hAD hQ
  have h2 := localizationAt_dominates_localizationAt_comap hA'D hQ
  have heq := hX.2 _ (hAX ⟨_, Ideal.comap_isPrime _ _, rfl⟩) _ (hA'X ⟨_, Ideal.comap_isPrime _ _, rfl⟩) W hW
    ⟨h1.1.trans hWd.1, h1.2.trans hWd.2⟩ ⟨h2.1.trans hWd.1, h2.2.trans hWd.2⟩
  rw [restrictSubalgebra_localizationAt_eq_of_comap_eq_center L hF O hO hDO hQ hQQ hAL hAD hp hd, restrictSubalgebra_localizationAt_eq_of_comap_eq_center L hF O hO hDO hQ hQQ hA'L hA'D hp' hd', heq]

theorem nonempty_formModel_of_levelChartProperties (L : FunctionFieldFormOver g B K) (hF : LevelChartProperties L) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K)
    (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hL : IsCoveredByFormCharts L X) : Nonempty (FormModel L X) := by
  classical
  obtain ⟨s, hsf, hsA, hXs⟩ := hL
  have hAX : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := fun A hA R hR => by
    rw [hXs]; exact Set.mem_iUnion₂.2 ⟨A, hA, hR⟩
  have hmem : ∀ R ∈ X, ∃ A ∈ s, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := fun R hR => by
    rw [hXs] at hR
    obtain ⟨A, hA, hR⟩ := Set.mem_iUnion₂.1 hR
    exact ⟨A, hA, hR⟩
  have hsub : ∀ R ∈ X, L.restrictSubalgebra R ∈ L.formSpace X := fun R hR => ⟨R, hR, rfl⟩
  have hloc : ∀ S ∈ L.formSpace X, ∃ R ∈ X, S = L.restrictSubalgebra R := by
    rintro S ⟨R, hR, rfl⟩
    exact ⟨R, hR, rfl⟩
  have hchart : ∀ A : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X → IsChartDefinedOverForm L A →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) ⊆ L.formSpace X :=
    fun A hA hAX' hch => ⟨isAffineChart_restrictSubalgebra_of_isChartDefinedOverForm L hF A hA hch, spec_restrictSubalgebra_subset_formSpace L hF X A hAX' hch⟩
  have hcov : IsCoveredByFormCharts L X := ⟨s, hsf, hsA, hXs⟩
  suffices hvar : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (L.formSpace X) from ⟨⟨L.formSpace X, hvar, hsub, hcov, hloc, hchart⟩⟩
  refine ⟨⟨L.restrictSubalgebra '' s, hsf.image _, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨s0, -, hs0, -, hX0⟩ := hX.1
    obtain ⟨affineChart, hA0⟩ := hs0
    obtain ⟨M, hM⟩ := Ideal.exists_maximal affineChart
    have hR0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt affineChart M ∈ X := by
      rw [hX0]; exact Set.mem_iUnion₂.2 ⟨affineChart, hA0, M, hM.isPrime, rfl⟩
    obtain ⟨A, hA, -⟩ := hmem _ hR0
    exact ⟨_, A, hA, rfl⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact isAffineChart_restrictSubalgebra_of_isChartDefinedOverForm L hF A (hsA A hA).1 (hsA A hA).2
  · apply Set.Subset.antisymm
    · rintro _ ⟨R, hR, rfl⟩
      obtain ⟨A, hA, hRA⟩ := hmem R hR
      exact Set.mem_iUnion₂.2 ⟨L.restrictSubalgebra A, ⟨A, hA, rfl⟩, restrictSubalgebra_mem_spec_of_mem_spec L hF A (hsA A hA).2 hRA⟩
    · intro S hS
      obtain ⟨_, ⟨A, hA, rfl⟩, hS⟩ := Set.mem_iUnion₂.1 hS
      exact spec_restrictSubalgebra_subset_formSpace L hF X A (hAX A hA) (hsA A hA).2 hS
  · rintro _ ⟨R, hR, rfl⟩ _ ⟨R', hR', rfl⟩ O hO hd hd'
    obtain ⟨A, hA, p, hp, rfl⟩ := hmem R hR
    obtain ⟨A', hA', p', hp', rfl⟩ := hmem R' hR'
    exact restrictSubalgebra_localizationAt_eq_of_dominates L hF hX (hsA A hA).1.1 (hsA A hA).2 (hAX A hA) (hsA A' hA').1.1 (hsA A' hA').2 (hAX A' hA') hp hp' O hO hd hd'

theorem levelChartProperties_of (h1 : AdjoinHasFormOverSubfield.{u}) (h2 : FormNormalOfNormalChartOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (hl : ExistsPrimeLyingOverOverSubfield.{u}) (L : FunctionFieldFormOver g B K) :
    LevelChartProperties L :=
  ⟨h1 kk g B K L, fun A hA hn => (h2 kk g B K L A hA hn).1, fun A p hp hA => h4 kk g B K L A p hp hA, hl kk g B K L⟩

end

theorem existsFormModelOfDefinedOverForm_of (h1 : AdjoinHasFormOverSubfield.{u}) (h2 : FormNormalOfNormalChartOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (hl : ExistsPrimeLyingOverOverSubfield.{u}) : ExistsFormModelOfDefinedOverForm.{u} :=
  fun _ _ _ _ _ _ _ X L hX hL => nonempty_formModel_of_levelChartProperties L (levelChartProperties_of h1 h2 h4 hl L) X hX hL

end Desingularization.SemistableReduction.LevelIdeals
