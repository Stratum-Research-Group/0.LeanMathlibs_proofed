import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field Ks] [Algebra k Ks]

theorem le_localizationAt (A : Subalgebra vk.integer Ks) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem isUnitInSubalgebra_of_isUnit {S : Subalgebra vk.integer Ks} {x : Ks} (hx : x ∈ S)
    (h : IsUnit (⟨x, hx⟩ : S.toSubring)) : IsUnitIn S x := by
  obtain ⟨⟨a, b, hab, hba⟩, e⟩ := h
  have ea : (a : Ks) = x := congrArg Subtype.val e
  have hab' : (a : Ks) * b = 1 := congrArg Subtype.val hab
  have hx0 : x ≠ 0 := by rintro rfl; rw [ea, zero_mul] at hab'; exact zero_ne_one hab'
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = b := by rw [← ea] at hx0 ⊢; exact (eq_inv_of_mul_eq_one_right hab').symm
  rw [this]; exact b.2

theorem exists_isValuationSubalgebra_dominates {S : Subalgebra vk.integer Ks} (hS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S) :
    ∃ V : Subalgebra vk.integer Ks, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra V ∧ Dominates V S := by
  haveI : IsLocalRing S.toSubring := isLocalSubalgebra_iff_isLocalRing.1 hS
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk S.toSubring).exists_le_valuationSubring
  let V : Subalgebra vk.integer Ks :=
    { B.toSubring with algebraMap_mem' := fun c => hle (S.algebraMap_mem c) }
  refine ⟨V, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxS, hnu⟩
  refine ⟨hle hxS, fun hu => hnu ?_⟩
  apply isUnitInSubalgebra_of_isUnit hxS
  apply hloc.map_nonunit
  exact IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))

theorem localizationAt_iSup_mem_spec {W : ModelSpace vk Ks}
    (hsep : ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra vk.integer Ks, (∀ x : Ks, x ∈ O ∨ x⁻¹ ∈ O) →
      Dominates O R → Dominates O R' → R = R')
    {T : Finset (Subalgebra vk.integer Ks)} (hT : ∀ A ∈ T, spec A ⊆ W)
    {q : Ideal (⨆ A ∈ T, A : Subalgebra vk.integer Ks)} (hq : q.IsPrime)
    {A : Subalgebra vk.integer Ks} (hA : A ∈ T) : localizationAt (⨆ A ∈ T, A) q ∈ spec A := by
  have hS := isLocalSubalgebra_localizationAt hq
  have hCS := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts.le_localizationAt (⨆ A ∈ T, A) q
  have hBC : ∀ B ∈ T, B ≤ (⨆ A ∈ T, A : Subalgebra vk.integer Ks) := fun B hB => le_iSup₂ (f := fun B (_ : B ∈ T) => B) B hB
  obtain ⟨V, hV, hVS⟩ := exists_isValuationSubalgebra_dominates hS
  choose R hR hRd using fun B (hB : B ∈ T) => (existsUnique_mem_spec_dominates hS ((hBC B hB).trans hCS)).exists
  have heq : ∀ B (hB : B ∈ T), R B hB = R A hA := fun B hB =>
    hsep _ (hT B hB (hR B hB)) _ (hT A hA (hR A hA)) V hV
      (_root_.Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hVS (hRd B hB)) (_root_.Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hVS (hRd A hA))
  have hCR : (⨆ A ∈ T, A : Subalgebra vk.integer Ks) ≤ R A hA := iSup₂_le fun B hB => heq B hB ▸ _root_.Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec (hR B hB)
  have hSR : localizationAt (⨆ A ∈ T, A) q ≤ R A hA := by
    rw [localizationAt, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hCR hx
    · have hbR : (b : Ks) ∈ R A hA := hCR b.2
      by_contra hnot
      have hnu : ¬ IsUnitIn (R A hA) b := fun h => hnot h.2.2
      exact ((hRd A hA).2 ⟨hbR, hnu⟩).2 (isUnitIn_localizationAt hb)
  have : localizationAt (⨆ A ∈ T, A) q = R A hA := le_antisymm hSR (hRd A hA).1
  rw [this]; exact hR A hA

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field Ks] [Algebra k Ks]

theorem eq_of_localizationAt_eq {C : Subalgebra vk.integer Ks} {q q' : Ideal C} (hq : q.IsPrime) (hq' : q'.IsPrime)
    (h : localizationAt C q = localizationAt C q') : q = q' :=
  Ideal.ext fun a => by rw [mem_iff_not_isUnitIn_localizationAt hq, mem_iff_not_isUnitIn_localizationAt hq', h]

theorem localizationAt_comap_le {A C : Subalgebra vk.integer Ks} (h : A ≤ C) {q : Ideal C} :
    localizationAt A (q.comap (Subalgebra.inclusion h)) ≤ localizationAt C q := by
  rw [localizationAt, Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts.le_localizationAt C q (h hx)
  · exact (isUnitIn_localizationAt (p := q) (b := Subalgebra.inclusion h b) hb).2.2

theorem localizationAt_comap_eq_of_mem_spec {A C : Subalgebra vk.integer Ks} (h : A ≤ C) {q : Ideal C} (hq : q.IsPrime)
    (hs : localizationAt C q ∈ spec A) : localizationAt A (q.comap (Subalgebra.inclusion h)) = localizationAt C q := by
  refine eq_of_mem_spec_of_isUnitIn_iff ⟨_, Ideal.comap_isPrime _ _, rfl⟩ hs fun a => ?_
  rw [← not_iff_not, ← mem_iff_not_isUnitIn_localizationAt (Ideal.comap_isPrime (Subalgebra.inclusion h) q), Ideal.mem_comap, mem_iff_not_isUnitIn_localizationAt hq]
  rfl

def away (B : Subalgebra vk.integer Ks) (s : Ks) (hs : s ∈ B) : Subalgebra vk.integer Ks where
  carrier := {z | ∃ n : ℕ, z * s ^ n ∈ B}
  mul_mem' := by
    rintro z z' ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, show z * z' * (s ^ n * s ^ m) = (z * s ^ n) * (z' * s ^ m) by ring]
    exact mul_mem hn hm
  add_mem' := by
    rintro z z' ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, show (z + z') * (s ^ n * s ^ m) = (z * s ^ n) * s ^ m + (z' * s ^ m) * s ^ n by ring]
    exact add_mem (mul_mem hn (pow_mem hs m)) (mul_mem hm (pow_mem hs n))
  algebraMap_mem' c := ⟨0, by rw [pow_zero, mul_one]; exact B.algebraMap_mem c⟩

theorem le_away {B : Subalgebra vk.integer Ks} {s : Ks} (hs : s ∈ B) : B ≤ away B s hs :=
  fun z hz => ⟨0, by rw [pow_zero, mul_one]; exact hz⟩

theorem inv_mem_away {B : Subalgebra vk.integer Ks} {s : Ks} (hs : s ∈ B) (hs0 : s ≠ 0) : s⁻¹ ∈ away B s hs :=
  ⟨1, by rw [pow_one, inv_mul_cancel₀ hs0]; exact B.one_mem⟩

theorem isLocalization_away_of_le {B D : Subalgebra vk.integer Ks} (hBD : B ≤ D) {s : Ks} (hs : s ∈ B) (hs0 : s ≠ 0)
    (hinv : s⁻¹ ∈ D) (hD : ∀ z ∈ D, ∃ n : ℕ, z * s ^ n ∈ B) :
    @IsLocalization.Away B _ (⟨s, hs⟩ : B) D _ (Subalgebra.inclusion hBD).toRingHom.toAlgebra := by
  letI : Algebra B D := (Subalgebra.inclusion hBD).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · obtain ⟨n, hn⟩ := y.2
    rw [← hn]
    refine IsUnit.of_mul_eq_one (⟨s⁻¹ ^ n, pow_mem hinv n⟩ : D) (Subtype.ext ?_)
    show ((⟨s, hs⟩ : B) : Ks) ^ n * s⁻¹ ^ n = 1
    rw [← mul_pow, mul_inv_cancel₀ hs0, one_pow]
  · obtain ⟨n, hn⟩ := hD z z.2
    refine ⟨(⟨_, hn⟩, ⟨⟨s, hs⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show (z : Ks) * ((⟨s, hs⟩ : B) : Ks) ^ n = _
    rfl
  · have : a = b := Subtype.ext (congrArg (fun x : D => (x : Ks)) e :)
    rw [this]

theorem isLocalization_away {B : Subalgebra vk.integer Ks} {s : Ks} (hs : s ∈ B) (hs0 : s ≠ 0) :
    @IsLocalization.Away B _ (⟨s, hs⟩ : B) (away B s hs) _
      (Subalgebra.inclusion (le_away hs)).toRingHom.toAlgebra :=
  isLocalization_away_of_le (le_away hs) hs hs0 (inv_mem_away hs hs0) fun _ hz => hz

theorem exists_mul_mem_of_forall_mem_localizationAt {A : Subalgebra vk.integer Ks} {p : Ideal A} (hp : p.IsPrime) (G : Finset Ks)
    (hG : ∀ g ∈ G, g ∈ localizationAt A p) : ∃ s : A, s ∉ p ∧ ∀ g ∈ G, g * s ∈ A := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | insert g G hg ih =>
    obtain ⟨s, hs, hsG⟩ := ih fun x hx => hG x (Finset.mem_insert_of_mem hx)
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 (hG g (Finset.mem_insert_self g G))
    refine ⟨s * b, fun h => (hp.mem_or_mem h).elim hs hb, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [e]
      have hb0 := coe_ne_zero_of_not_mem hb
      have : (a : Ks) / b * ((s * b : A) : Ks) = ((a * s : A) : Ks) := by
        push_cast; field_simp
      rw [this]; exact (a * s).2
    · have : x * ((s * b : A) : Ks) = x * s * b := by push_cast; ring
      rw [this]; exact mul_mem (hsG x hx) b.2

theorem exists_le_away_of_fg {A C : Subalgebra vk.integer Ks} {p : Ideal A} (hp : p.IsPrime) (hC : C.FG)
    (hCl : C ≤ localizationAt A p) : ∃ s : A, s ∉ p ∧ C ≤ away A s s.2 := by
  obtain ⟨G, rfl⟩ := hC
  obtain ⟨s, hs, hsG⟩ := exists_mul_mem_of_forall_mem_localizationAt hp G fun g hg => hCl (Algebra.subset_adjoin hg)
  exact ⟨s, hs, Algebra.adjoin_le fun g hg => ⟨1, by rw [pow_one]; exact hsG g hg⟩⟩

theorem away_eq_of_le_of_le_away {A C : Subalgebra vk.integer Ks} (h : A ≤ C) {s : Ks} (hs : s ∈ A) (hC : C ≤ away A s hs) :
    away C s (h hs) = away A s hs := by
  ext z; constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := hC hn
    exact ⟨n + m, by rw [pow_add, ← mul_assoc]; exact hm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, h hn⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
