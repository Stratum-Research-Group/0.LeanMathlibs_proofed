import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AdjoinedChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtPoint
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupDomination
import Mathlib.RingTheory.Valuation.LocalSubring
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {K : Type u} [Field K] [Algebra k K]

theorem isLocalRing_of_add_mem_nonunitsIn (S : Subalgebra vk.integer K)
    (hadd : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : IsLocalRing S := by
  have : Nontrivial S := inferInstance
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have hnu : ∀ a : S, a ∈ nonunits S → (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := fun a ha =>
    ⟨a.2, fun hu => ha ((Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ a).mpr ⟨hu.2.1, hu.2.2⟩)⟩
  have hab := hadd _ (hnu a ha) _ (hnu b hb)
  intro hu
  have := (Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ (a + b)).mp hu
  exact hab.2 ⟨hab.1, this.1, this.2⟩

theorem add_mem_nonunitsIn_of_isLocalRing (S : Subalgebra vk.integer K) [IsLocalRing S] {a b : K} (ha : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
  have h1 : (⟨a, ha.1⟩ : S) ∈ nonunits S := fun hu => ha.2 ⟨ha.1, ((Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ _).mp hu).1, ((Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ _).mp hu).2⟩
  have h2 : (⟨b, hb.1⟩ : S) ∈ nonunits S := fun hu => hb.2 ⟨hb.1, ((Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ _).mp hu).1, ((Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ _).mp hu).2⟩
  have h3 := IsLocalRing.nonunits_add h1 h2
  exact ⟨S.add_mem ha.1 hb.1, fun hu => h3 ((Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ _).mpr ⟨hu.2.1, hu.2.2⟩)⟩

theorem exists_valuationRing_dominates (O : Subalgebra vk.integer K) [IsLocalRing O] :
    ∃ V : Subalgebra vk.integer K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates V O := by
  let L : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra vk.integer K := { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

theorem dominates_trans_of_dominates {R₁ R₂ R₃ : Subalgebra vk.integer K} (h₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₁ R₂) (h₂ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₂ R₃) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₁ R₃ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isUnitIn_of_dominates {R T : Subalgebra vk.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R T) {x : K} (hx : x ∈ T) (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T x := by
  by_contra hn
  exact (h.2 ⟨hx, hn⟩).2 hu

theorem exists_mem_spec_dominates_of_le {A R : Subalgebra vk.integer K} [IsLocalRing R] (hle : A ≤ R) :
    ∃ R0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R0 := by
  let p : Ideal A := (IsLocalRing.maximalIdeal R).comap (Subalgebra.inclusion hle)
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hmem : ∀ b : A, b ∉ p ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (b : K) := by
    intro b
    have : b ∈ p ↔ ¬ IsUnit (Subalgebra.inclusion hle b) := by
      show Subalgebra.inclusion hle b ∈ IsLocalRing.maximalIdeal R ↔ _
      rw [IsLocalRing.mem_maximalIdeal]; rfl
    rw [this, not_not, Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem]
    exact ⟨fun hh => ⟨hle b.2, hh.1, hh.2⟩, fun hh => ⟨hh.2.1, hh.2.2⟩⟩
  set T := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p with hT
  have hTR : T ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hle hz
    · exact ((hmem b).1 hb).2.2
  refine ⟨T, ⟨p, hp, rfl⟩, hTR, fun f hf => ⟨hTR hf.1, fun hu => hf.2 ⟨hf.1, hu.2.1, ?_⟩⟩⟩
  obtain ⟨a', b', hb', hab⟩ := RestrictedLocalization.exists_mul_eq_of_mem_localizationAt hp hf.1
  have hb'U := (hmem b').1 hb'
  have ha'U : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a' : K) := by
    rw [← hab]
    exact ⟨R.mul_mem hu.1 hb'U.1, mul_ne_zero hu.2.1 hb'U.2.1, by rw [mul_inv]; exact R.mul_mem hu.2.2 hb'U.2.2⟩
  have : f⁻¹ = (b' : K) * (a' : K)⁻¹ := by
    rw [← hab, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb'U.2.1, one_mul]
  rw [this]
  exact T.mul_mem (RestrictedLocalization.mem_localizationAt_of_mem _ b'.2) (RestrictedLocalization.inv_mem_localizationAt ((hmem a').2 ha'U))

theorem localizationAt_le_of_dominates {A R T : Subalgebra vk.integer K} {p : Ideal A} (hAT : A ≤ T) (hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p ≤ R) (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R T) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p ≤ T := by
  refine Algebra.adjoin_le ?_
  rintro z (hz | ⟨b, hb, rfl⟩)
  · exact hAT hz
  · by_cases hb0 : (b : K) = 0
    · rw [hb0, inv_zero]; exact T.zero_mem
    · exact (isUnitIn_of_dominates hd (hAT b.2) ⟨hR (RestrictedLocalization.mem_localizationAt_of_mem _ b.2), hb0, hR (RestrictedLocalization.inv_mem_localizationAt hb)⟩).2.2
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_restrictSubalgebra_formField_iff (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (f : L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) f ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero L.incl).2 h2, by rw [← map_inv₀]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero L.incl).1 h2, by show L.incl f⁻¹ ∈ R; rw [map_inv₀]; exact h3⟩

theorem mem_nonunitsIn_formField_restrictSubalgebra_iff (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (f : L.FormField) : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) ↔ L.incl f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  and_congr Iff.rfl (not_congr (isUnitIn_restrictSubalgebra_formField_iff L R f))

theorem restrictSubalgebra_dominates_of_dominates (L : FunctionFieldFormOver g B K) {R R0 : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R0) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R) (L.restrictSubalgebra R0) :=
  ⟨fun _ hx => h.1 hx, fun f hf => (mem_nonunitsIn_formField_restrictSubalgebra_iff L R f).2 (h.2 ((mem_nonunitsIn_formField_restrictSubalgebra_iff L R0 f).1 hf))⟩

theorem isLocalRing_restrictSubalgebra (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) [IsLocalRing R] : IsLocalRing (L.restrictSubalgebra R) :=
  isLocalRing_of_add_mem_nonunitsIn _ fun a ha b hb => (mem_nonunitsIn_formField_restrictSubalgebra_iff L R _).2 (by
    rw [map_add]; exact add_mem_nonunitsIn_of_isLocalRing R ((mem_nonunitsIn_formField_restrictSubalgebra_iff L R a).1 ha) ((mem_nonunitsIn_formField_restrictSubalgebra_iff L R b).1 hb))

theorem exists_pow_valuation_eq_of_isAlgebraic (E : Subfield g.Eb) (c : g.Eb) (hc : c ≠ 0) (halg : IsAlgebraic E c) :
    ∃ N : ℕ, 0 < N ∧ ∃ d ∈ E, d ≠ 0 ∧ g.vE (c ^ N) = g.vE d := by
  classical
  obtain ⟨p, hp0, hp⟩ := halg
  let f : ℕ → g.Eb := fun i => ((p.coeff i : E) : g.Eb) * c ^ i
  have hsum : ∑ i ∈ p.support, f i = 0 := by
    rw [← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]; rfl
  have hf0 : ∀ i ∈ p.support, f i ≠ 0 := fun i hi =>
    mul_ne_zero (fun h => (Polynomial.mem_support_iff.1 hi) (Subtype.ext h)) (pow_ne_zero _ hc)
  have hne : p.support.Nonempty := Polynomial.nonempty_support_iff.2 hp0
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image p.support (fun i => g.vE (f i)) hne
  have key : ∀ (a b : E) (i j : ℕ), a ≠ 0 → b ≠ 0 → i < j → g.vE ((a : g.Eb) * c ^ i) = g.vE ((b : g.Eb) * c ^ j) →
      ∃ N : ℕ, 0 < N ∧ ∃ d ∈ E, d ≠ 0 ∧ g.vE (c ^ N) = g.vE d := by
    intro a b i j ha hb hij h
    have ha' : (a : g.Eb) ≠ 0 := fun h => ha (Subtype.ext h)
    have hb' : (b : g.Eb) ≠ 0 := fun h => hb (Subtype.ext h)
    refine ⟨j - i, Nat.sub_pos_of_lt hij, (a : g.Eb) / b, E.div_mem a.2 b.2, div_ne_zero ha' hb', ?_⟩
    have hj : c ^ j = c ^ (j - i) * c ^ i := by rw [← pow_add, Nat.sub_add_cancel hij.le]
    rw [hj, ← mul_assoc, map_mul, map_mul _ _ (c ^ i)] at h
    have h2 := mul_right_cancel₀ ((g.vE.ne_zero_iff).2 (pow_ne_zero i hc)) h
    rw [map_div₀, h2, map_mul, mul_div_cancel_left₀ _ ((g.vE.ne_zero_iff).2 hb')]
  obtain ⟨i1, hi1, hne1, heq⟩ : ∃ i1 ∈ p.support, i1 ≠ i0 ∧ g.vE (f i1) = g.vE (f i0) := by
    by_contra hcon
    push_neg at hcon
    have hlt : g.vE (∑ i ∈ p.support.erase i0, f i) < g.vE (f i0) :=
      Valuation.map_sum_lt g.vE ((g.vE.ne_zero_iff).2 (hf0 i0 hi0)) fun i hi =>
        lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) (hcon i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
    rw [← Finset.add_sum_erase _ _ hi0] at hsum
    rw [← neg_eq_of_add_eq_zero_right hsum, Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  rcases lt_or_gt_of_ne hne1 with h | h
  · exact key _ _ i1 i0 (Polynomial.mem_support_iff.1 hi1) (Polynomial.mem_support_iff.1 hi0) h heq
  · exact key _ _ i0 i1 (Polynomial.mem_support_iff.1 hi0) (Polynomial.mem_support_iff.1 hi1) h heq.symm

theorem exists_pow_monomialTerm_mem_of_polytopeMonoid (L : FunctionFieldFormOver g B K) (halg : ∀ c : g.Eb, IsAlgebraic L.E c) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ)
    (T : Subalgebra g.vE.integer K) (hT : ∀ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) ∈ T)
    (q : g.Eb × (Fin r → ℤ)) (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) : ∃ N : ℕ, 0 < N ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) q ^ N ∈ T := by
  obtain ⟨c, a⟩ := q
  by_cases hc : c = 0
  · refine ⟨1, one_pos, ?_⟩
    have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) (c, a) = 0 := by
      show algebraMap g.Eb K c * _ = 0
      rw [hc, map_zero, zero_mul]
    rw [this, pow_one]; exact T.zero_mem
  obtain ⟨N, hN, d, hdE, hd0, hv⟩ := exists_pow_valuation_eq_of_isAlgebraic L.E c hc (halg c)
  refine ⟨N, hN, ?_⟩
  have hpw : ∀ s, ((∏ i, t s i ^ (N • a) i : g.Ebˣ) : g.Eb) = ((∏ i, t s i ^ a i : g.Ebˣ) : g.Eb) ^ N := by
    intro s
    rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
  have hmem : ((⟨d, hdE⟩ : L.E), N • a) ∈ polytopeMonoid L.toDiscreteSubfieldOver t := by
    intro s
    show g.vE (d * ((∏ i, t s i ^ (N • a) i : g.Ebˣ) : g.Eb)) ≤ 1
    rw [hpw, map_mul, ← hv, ← map_mul, ← mul_pow, map_pow]
    exact pow_le_one₀ zero_le (hq s)
  have hu : g.vE (c ^ N / d) ≤ 1 := by
    rw [map_div₀, hv, div_self ((g.vE.ne_zero_iff).2 hd0)]
  have h1 := T.mul_mem (T.algebraMap_mem (⟨c ^ N / d, hu⟩ : g.vE.integer)) (hT _ hmem)
  convert h1 using 1
  have h2 : L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e ((⟨d, hdE⟩ : L.E), N • a)) = algebraMap g.Eb K d * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (inclUnits L e) a ^ N := by
    show L.incl (algebraMap L.E L.FormField _ * ((∏ i, e i ^ (N • a) i : L.FormFieldˣ) : L.FormField)) = _
    rw [map_mul, L.compat]
    congr 1
    unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial
    have : (∏ i, inclUnits L e i ^ a i : Kˣ) ^ N = Units.map (L.incl : L.FormField →* K) (∏ i, e i ^ (N • a) i) := by
      rw [map_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow, Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]; rfl
    rw [← Units.val_pow_eq_pow_val, this]; rfl
  rw [h2]
  show (algebraMap g.Eb K c * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (inclUnits L e) a) ^ N = algebraMap g.Eb K (c ^ N / d) * _
  rw [mul_pow, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hd0, map_pow]
end
end Desingularization.SemistableReduction.LevelIdeals
