import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

private theorem coe_ne_zero_of_not_mem_prime {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {A : Subalgebra vk.integer K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 := fun h =>
  hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)

private theorem exists_eq_div_of_mem_localizationAt {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : x ∈ localizationAt A p) :
    ∃ a b : A, b ∉ p ∧ x = (a : K) / b := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  unfold localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap c => exact ⟨algebraMap vk.integer A c, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem_prime hb) (coe_ne_zero_of_not_mem_prime hb')]
    push_cast; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    rw [div_mul_div_comm]; push_cast; rfl

private theorem exists_finset_mem_adjoin_image_of_mem {R X Y : Type u} [CommSemiring R] [CommRing Y] [Algebra R Y] (f : X → Y) (S : Set X) {x : Y}
    (hx : x ∈ Algebra.adjoin R (f '' S)) :
    ∃ s : Finset X, (s : Set X) ⊆ S ∧ x ∈ Algebra.adjoin R (f '' (s : Set X)) := by
  classical
  have hl : ∀ s t : Finset X, Algebra.adjoin R (f '' (s : Set X)) ≤ Algebra.adjoin R (f '' ((s ∪ t : Finset X) : Set X)) :=
    fun s t => Algebra.adjoin_mono (Set.image_mono (by rw [Finset.coe_union]; exact Set.subset_union_left))
  have hr : ∀ s t : Finset X, Algebra.adjoin R (f '' (t : Set X)) ≤ Algebra.adjoin R (f '' ((s ∪ t : Finset X) : Set X)) :=
    fun s t => Algebra.adjoin_mono (Set.image_mono (by rw [Finset.coe_union]; exact Set.subset_union_right))
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨{a}, by simpa using ha, Algebra.subset_adjoin ⟨a, by simp, rfl⟩⟩
  | algebraMap c => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hyt⟩ := hy
    exact ⟨s ∪ t, by rw [Finset.coe_union]; exact Set.union_subset hs ht,
      Subalgebra.add_mem _ (hl s t hxs) (hr s t hyt)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hyt⟩ := hy
    exact ⟨s ∪ t, by rw [Finset.coe_union]; exact Set.union_subset hs ht,
      Subalgebra.mul_mem _ (hl s t hxs) (hr s t hyt)⟩

private theorem exists_finset_forall_mem_adjoin_image {R X Y : Type u} [CommSemiring R] [CommRing Y] [Algebra R Y] (f : X → Y) (S : Set X) (t : Finset Y)
    (ht : ∀ x ∈ t, x ∈ Algebra.adjoin R (f '' S)) :
    ∃ s : Finset X, (s : Set X) ⊆ S ∧ ∀ x ∈ t, x ∈ Algebra.adjoin R (f '' (s : Set X)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a t _ ih =>
    obtain ⟨s, hs, h⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    obtain ⟨s', hs', h'⟩ := exists_finset_mem_adjoin_image_of_mem f S (ht a (Finset.mem_insert_self a t))
    refine ⟨s ∪ s', by rw [Finset.coe_union]; exact Set.union_subset hs hs', fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Algebra.adjoin_mono (Set.image_mono (by rw [Finset.coe_union]; exact Set.subset_union_right)) h'
    · exact Algebra.adjoin_mono (Set.image_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)) (h x hx)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem restrictSubalgebra_fg (h1 : AdjoinHasFormOverSubfield.{u}) (M : FunctionFieldFormOver g B K) (A : Subalgebra g.vE.integer K) (hfg : A.FG)
    (hA : IsChartDefinedOverForm M A) : (M.restrictSubalgebra A).FG := by
  obtain ⟨t, ht⟩ := hfg
  have hA' : A = Algebra.adjoin g.vE.integer (M.incl '' (M.restrictSubalgebra A : Set M.FormField)) := hA
  obtain ⟨s, hs, hst⟩ := exists_finset_forall_mem_adjoin_image (R := g.vE.integer) M.incl (M.restrictSubalgebra A : Set M.FormField) t
    (fun x hx => hA'.le (ht.le (Algebra.subset_adjoin hx)))
  have hAs : A = Algebra.adjoin g.vE.integer (M.incl '' (s : Set M.FormField)) := by
    apply le_antisymm
    · exact ht.symm.le.trans (Algebra.adjoin_le fun x hx => hst x hx)
    · apply Algebra.adjoin_le
      rintro _ ⟨a, ha, rfl⟩
      exact hs ha
  have h2 := (h1 kk g B K M s).2
  rw [← hAs] at h2
  exact ⟨s, h2.symm⟩

private theorem exists_eq_div_restrictSubalgebra (h4 : FormOfLocalizationEqOverSubfield.{u}) (M : FunctionFieldFormOver g B K) (A : Subalgebra g.vE.integer K)
    (hf : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hA : IsChartDefinedOverForm M A) :
    ∀ x : M.FormField, ∃ a ∈ M.restrictSubalgebra A, ∃ b ∈ M.restrictSubalgebra A, b ≠ 0 ∧ x = a / b := by
  intro x
  have hb : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have hq : ((⊥ : Ideal A).comap (M.restrictSubalgebraHom A)).IsPrime := Ideal.comap_isPrime _ _
  have hx : x ∈ M.restrictSubalgebra (localizationAt A ⊥) := by
    show M.incl x ∈ localizationAt A ⊥
    obtain ⟨a, ha, b, hb', hb0, e⟩ := hf (M.incl x)
    rw [e, div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr ⟨⟨b, hb'⟩, ?_, rfl⟩))
    intro h
    exact hb0 (congrArg Subtype.val ((Ideal.mem_bot).1 h))
  rw [h4 kk g B K M A ⊥ hb hA] at hx
  obtain ⟨a, b, hbq, e⟩ := exists_eq_div_of_mem_localizationAt hq hx
  exact ⟨a, a.2, b, b.2, coe_ne_zero_of_not_mem_prime hbq, e⟩

private theorem mem_restrictSubalgebra_of_isIntegral (M : FunctionFieldFormOver g B K) (A : Subalgebra g.vE.integer K) (hn : ∀ x : K, IsIntegral A x → x ∈ A) :
    ∀ y : M.FormField, IsIntegral (M.restrictSubalgebra A) y → y ∈ M.restrictSubalgebra A := by
  rintro y ⟨P, hP, h0⟩
  show M.incl y ∈ A
  refine hn _ ⟨P.map (M.restrictSubalgebraHom A), hP.map _, ?_⟩
  have hc : (algebraMap A K).comp (M.restrictSubalgebraHom A) = M.incl.comp (algebraMap (M.restrictSubalgebra A) M.FormField) := by
    ext a; rfl
  rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, h0, map_zero]

end

theorem chartSpecDescends_of_adjoin_of_localization (h1 : AdjoinHasFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) : ChartSpecDescends.{u} := by
  intro kk _ g B K _ _ M A hc hA
  refine ⟨⟨restrictSubalgebra_fg h1 M A hc.1 hA, exists_eq_div_restrictSubalgebra h4 M A hc.2.1 hA, mem_restrictSubalgebra_of_isIntegral M A hc.2.2⟩, ?_⟩
  ext S
  constructor
  · rintro ⟨R, ⟨p, hp, rfl⟩, rfl⟩
    have := hp
    exact ⟨p.comap (M.restrictSubalgebraHom A), Ideal.comap_isPrime _ _, h4 kk g B K M A p hp hA⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := h5 kk g B K M A hA q hq
    exact ⟨localizationAt A p, ⟨p, hp, rfl⟩, h4 kk g B K M A p hp hA⟩

end Desingularization.SemistableReduction.LevelIdeals
